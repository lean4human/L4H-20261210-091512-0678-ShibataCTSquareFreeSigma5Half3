-- trureturing-ref: ed7705139e2027b78d8804afbffca46c0d5c41bc
import Target
import D5.S1.Words.Cartesian.TernarySquareFreeCode

open D5.S1.Words.Cartesian.TernarySquareFreeCode

private def ctFuel : Nat → List (Fin 5) → ShibataCTSquareFreeSigma5Half3_Shape
  | 0, _ => .empty
  | Nat.succ _, [] => .empty
  | Nat.succ fuel, first :: rest =>
      let word := first :: rest
      let root := word.idxOf (rest.foldl min first)
      .node (ctFuel fuel (word.take root))
        (ctFuel fuel (word.drop (root + 1)))

private def ctPos (x : Word) (i : Nat) : Nat → Nat
  | 0 => 0
  | last + 1 =>
    let r := ctPos x i last
    if (x (i + (last + 1))).val < (x (i + r)).val then last + 1 else r


private theorem ctFuel_eq (w : List (Fin 5)) :
    ShibataCTSquareFreeSigma5Half3_shape w = ctFuel w.length w := by
  unfold ShibataCTSquareFreeSigma5Half3_shape
  generalize w.length = n
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a l =>
      rw [ctFuel]
      exact congrArg₂ ShibataCTSquareFreeSigma5Half3_Shape.node (ih _) (ih _)

private theorem ctStep (x : Word) (i n : ℕ) :
    cartesian x i (n+1) = .node (cartesian x i (ctPos x i n))
      (cartesian x (i + ctPos x i n + 1) (n - ctPos x i n)) := by
  rw [cartesian.eq_2]
  refine congrArg (fun r => Shape.node (cartesian x i r)
    (cartesian x (i + r + 1) (n-r))) ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ctPos]
    exact congrArg (fun r => if (x (i + (n+1))).val < (x (i+r)).val then n+1 else r) ih

private def ctLift (x : Word) (j : ℕ) : Fin 5 := ⟨(x j).val, by have := (x j).isLt; omega⟩

private abbrev ctBlock (x : Word) (i n : ℕ) :=
  ShibataCTSquareFreeSigma5Half3_factor (ctLift x) i n

private theorem ctBounds (x : Word) (i n : ℕ) :
    ctPos x i n ≤ n ∧ ∀ k ≤ n, ctLift x (i + ctPos x i n) ≤ ctLift x (i+k) ∧
      (k < ctPos x i n → ctLift x (i + ctPos x i n) < ctLift x (i+k)) := by
  induction n with
  | zero => simp [ctPos]
  | succ n ih =>
    rw [ctPos]
    split
    · next h =>
        have hl : ctLift x (i+(n+1)) < ctLift x (i+ctPos x i n) := h
        refine ⟨le_rfl, fun k hk => ?_⟩
        by_cases e : k = n+1
        · subst k; simp
        have t := hl.trans_le (ih.2 k (by omega)).1
        exact ⟨t.le, fun _ => t⟩
    · next h =>
        refine ⟨Nat.le.step ih.1, fun k hk => ?_⟩
        by_cases e : k = n+1
        · subst k
          exact ⟨show (x (i + ctPos x i n)).val ≤ (x (i+(n+1))).val from le_of_not_gt h,
            fun h' => False.elim (by have := ih.1; omega)⟩
        exact ih.2 k (by omega)

private theorem ctMin (l : List (Fin 5)) (a v : Fin 5) (mem : v ∈ a :: l)
    (small : ∀ b ∈ a :: l, v ≤ b) : l.foldl min a = v := by
  induction l generalizing a with
  | nil => simpa using (List.mem_singleton.mp mem).symm
  | cons b l ih =>
    have ha := small a (by simp)
    have hb := small b (by simp)
    rw [List.foldl_cons]
    apply ih
    · simp only [List.mem_cons] at mem ⊢
      rcases mem with e|e|e
      · exact .inl (e.trans (min_eq_left (e ▸ hb : a ≤ b)).symm)
      · exact .inl (e.trans (min_eq_right (e ▸ ha : b ≤ a)).symm)
      · exact .inr e
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_min ha hb
      exact small z (by simp [hz])

private theorem ctIndex (l : List (Fin 5)) (r : ℕ) (hr : r < l.length)
    (lt : ∀ k (hk : k < r), l[r] < l[k]'(by omega)) : l.idxOf l[r] = r := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a l ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hh : r < l.length := by simpa using hr
      have ha : l[r] < a := lt 0 (by omega)
      have e := ih r hh (fun k hk => lt (k+1) (by omega))
      simp [ha.ne', e]

private theorem ctRoot (x : Word) (i n : ℕ) (b : Fin 5) (l : List (Fin 5))
    (eq : ctBlock x i (n+1) = b :: l) :
    (b :: l).idxOf (l.foldl min b) = ctPos x i n := by
  have len : (b :: l).length = n+1 := by
    rw [← eq]; simp [ctBlock, ShibataCTSquareFreeSigma5Half3_factor]
  have get (k : ℕ) (hk : k < (b :: l).length) :
      (b :: l)[k] = ctLift x (i+k) := by
    generalize b :: l = w at *
    subst w
    simp only [ctBlock, ShibataCTSquareFreeSigma5Half3_factor, List.getElem_ofFn]
  obtain ⟨hr, hs⟩ := ctBounds x i n
  have ht : ctPos x i n < (b :: l).length := by omega
  have hmin : l.foldl min b = (b :: l)[ctPos x i n] := by
    apply ctMin _ _ _ (List.getElem_mem ht)
    intro z hz
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hz
    rw [get _ ht, get _ hk]
    exact (hs k (by omega)).1
  rw [hmin]
  apply ctIndex
  intro k hk
  rw [get, get]
  exact (hs k (by omega)).2 hk

private theorem ctSlices (x : Word) (i n r : ℕ) (hr : r ≤ n) :
    (ctBlock x i (n+1)).take r = ctBlock x i r ∧
    (ctBlock x i (n+1)).drop (r+1) = ctBlock x (i+r+1) (n-r) := by
  constructor
  · apply List.ext_getElem
    · simp [ctBlock, ShibataCTSquareFreeSigma5Half3_factor, Nat.min_eq_left (show r ≤ n+1 by omega)]
    · intros; simp only [List.getElem_take, ctBlock, ShibataCTSquareFreeSigma5Half3_factor, List.getElem_ofFn]
  · apply List.ext_getElem
    · simp [ctBlock, ShibataCTSquareFreeSigma5Half3_factor]
    · intros; simp only [List.getElem_drop, ctBlock, ShibataCTSquareFreeSigma5Half3_factor, List.getElem_ofFn, Nat.add_assoc]

private def ctRead : ShibataCTSquareFreeSigma5Half3_Shape → Shape
  | .empty => .empty
  | .node a b => .node (ctRead a) (ctRead b)

private theorem ctBridge (x : Word) (fuel i n : ℕ) (hn : n ≤ fuel) :
    ctRead (ctFuel fuel (ctBlock x i n)) = cartesian x i n := by
  induction fuel generalizing i n with
  | zero =>
    have : n = 0 := by omega
    subst n; rw [cartesian.eq_1]; rfl
  | succ f ih =>
    cases n with
    | zero => rw [cartesian.eq_1]; rfl
    | succ n =>
      have hr := (ctBounds x i n).1
      obtain ⟨left,right⟩ := ctSlices x i n (ctPos x i n) hr
      cases e : ctBlock x i (n+1) with
      | nil =>
        have := congrArg List.length e
        simp [ctBlock, ShibataCTSquareFreeSigma5Half3_factor] at this
      | cons b l =>
        rw [ctFuel, ctRead, ctRoot x i n b l e, ← e, left, right, ctStep]
        rw [ih _ _ (by omega), ih _ _ (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨x,hx⟩ := shibata_ternary_witness
  refine ⟨ctLift x, fun i h hh e => hx i h hh ?_⟩
  rw [ctFuel_eq, ctFuel_eq] at e
  have len (j : ℕ) : (ctBlock x j h).length = h := by
    simp [ctBlock, ShibataCTSquareFreeSigma5Half3_factor]
  rw [len i, len (i+h)] at e
  exact (ctBridge x h i h le_rfl).symm.trans
    ((congrArg ctRead e).trans (ctBridge x h (i+h) h le_rfl))

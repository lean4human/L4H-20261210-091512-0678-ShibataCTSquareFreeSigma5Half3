import Mathlib

/-- A rooted ordered binary tree with no letter labels.
不带字母标签的有根有序二叉树。 -/
inductive ShibataCTSquareFreeSigma5Half3_Shape where
  | empty
  | node (left right : ShibataCTSquareFreeSigma5Half3_Shape)

private def ShibataCTSquareFreeSigma5Half3_shapeAux : Nat → List (Fin 5) → ShibataCTSquareFreeSigma5Half3_Shape
  | 0, _ => .empty
  | Nat.succ _, [] => .empty
  | Nat.succ fuel, first :: rest =>
      let word := first :: rest
      let root := word.idxOf (rest.foldl min first)
      .node (ShibataCTSquareFreeSigma5Half3_shapeAux fuel (word.take root))
        (ShibataCTSquareFreeSigma5Half3_shapeAux fuel (word.drop (root + 1)))

/-- The first occurrence of the minimum is the root. Each recursive call
uses one unit of fuel, and both sublists are strictly shorter.
取最左的最小值为根。每次递归消耗一单位计数，且两个子列表都严格变短。 -/
def ShibataCTSquareFreeSigma5Half3_shape (word : List (Fin 5)) : ShibataCTSquareFreeSigma5Half3_Shape :=
  ShibataCTSquareFreeSigma5Half3_shapeAux word.length word

def ShibataCTSquareFreeSigma5Half3_factor (w : Nat → Fin 5) (i h : Nat) : List (Fin 5) :=
  List.ofFn (fun j : Fin h => w (i + j.val))

/-- The author-marked open case for five letters and all half-lengths at least three.
原表标为开放的五元情形，量化所有至少为三的半长。 -/
def ShibataCTSquareFreeSigma5Half3_target : Prop :=
  ∃ w : Nat → Fin 5,
    ∀ i h : Nat, 3 ≤ h →
      ShibataCTSquareFreeSigma5Half3_shape (ShibataCTSquareFreeSigma5Half3_factor w i h) ≠ ShibataCTSquareFreeSigma5Half3_shape (ShibataCTSquareFreeSigma5Half3_factor w (i + h) h)

def wishpool_target_prop : Prop :=
  ShibataCTSquareFreeSigma5Half3_target

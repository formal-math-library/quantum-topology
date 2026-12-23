/-
Planar surfaces in a single colour.
-/
import Canon.Lemmas.CircleCore.Geometry.Colours

/-!
# Surfaces in a single colour

## Main definitions

* `AdditionalLemmas.CircleCore.Stack.colouring`: a surface in one colour.
-/

open Set

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- **A surface in one colour**, which lies in `P`. -/
def Stack.colouring {b : ℕ} (Z : Stack b) {P : Set (ℝ × ℝ)} (hZ : Z.IsInside P)
    (hP : IsCompact P) (hP' : P ⊆ plate) : Colouring Z 1 where
  stack _ := Z
  part _ := P
  c_eq _ := rfl
  agree _ := agree_self (Z.contDiff.differentiable (by simp))
  isInside _ := hZ
  disjoint _ _ h := absurd (Subsingleton.elim _ _) h
  isCompact _ := hP
  subset _ := hP'
  isInside_iUnion := (iUnion_const (ι := Fin 1) P).symm ▸ hZ

end AdditionalLemmas.CircleCore

end

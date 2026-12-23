/-
Tensoring graded lines with a line preserves finite colimits.
-/
import Canon.Lemmas.CategoryTheory.Linear.GradedLine
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Tensoring graded lines

The line of degree `-a` is inverse to that of degree `a`, so tensoring with a line is an
equivalence and preserves finite colimits.
-/

universe w

namespace CategoryTheory.Linear.GradedLine

open Limits MonoidalCategory

variable {k : Type w} [CommRing k] {q : kˣ}

/-- Tensoring with a line preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft (X : GradedLine q) :
    PreservesFiniteColimits (tensorLeft X) := by
  let Y : GradedLine q := ⟨-X.deg⟩
  let e (P Q : GradedLine q) (h : P.deg + Q.deg = 0) : tensorLeft Q ⋙ tensorLeft P ≅ 𝟭 _ :=
    (tensorLeftTensor P Q).symm ≪≫ (curriedTensor _).mapIso (isoOfUnit 1 h) ≪≫
      leftUnitorNatIso _
  have : (tensorLeft X).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
      (e Y X (neg_add_cancel X.deg)).symm (e X Y (add_neg_cancel X.deg))).isEquivalence_functor
  infer_instance

end CategoryTheory.Linear.GradedLine

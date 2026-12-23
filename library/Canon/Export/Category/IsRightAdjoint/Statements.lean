/-
Statement: compact-preserving cocontinuous functors between ind-semisimple categories have left
adjoints.
-/
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Left adjoints of compact-preserving functors

Between ind-completions of finite semisimple categories, a linear functor that preserves small
colimits and compact objects has a left adjoint.
-/

open CategoryTheory Limits

namespace Export

universe u

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]

/-- Let `I` and `J` exhibit `M` and `N` as ind-completions of finite semisimple categories `C`
and `D`.  The compact objects of `M` are the objects of `C`, which are the finite direct sums of
simple objects, likewise for `N`, and every linear functor from `M` to `N` that preserves small
colimits and compact objects has a left adjoint.

Catalogue: qt-thm-w-export-isrightadjoint -/
theorem isRightAdjoint_of_preservesCompactObjects
    (hC : TensorCat.IsFiniteAbelian k C) (hCs : TensorCat.IsSemisimple C)
    (hD : TensorCat.IsFiniteAbelian k D) (hDs : TensorCat.IsSemisimple D)
    (I : C ⥤ M) [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I)
    (J : D ⥤ N) [J.Additive] [J.Linear k] (hJ : PrTensor.IsIndCompletion J) :
    (∀ X : M, (IsFinitelyPresentable.{u} X ↔ ∃ A : C, Nonempty (I.obj A ≅ X)) ∧
        (IsFinitelyPresentable.{u} X ↔ TensorCat.IsSemisimpleObject X)) ∧
      (∀ Y : N, (IsFinitelyPresentable.{u} Y ↔ ∃ B : D, Nonempty (J.obj B ≅ Y)) ∧
        (IsFinitelyPresentable.{u} Y ↔ TensorCat.IsSemisimpleObject Y)) ∧
      ∀ F : M ⥤ N, F.Additive → F.Linear k → PreservesColimitsOfSize.{u, u} F →
        PrTensor.PreservesCompactObjects F → F.IsRightAdjoint :=
  sorry

end Export

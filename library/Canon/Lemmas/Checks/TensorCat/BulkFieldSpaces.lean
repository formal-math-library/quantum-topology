/-
The spaces of bimodule morphisms from induced bimodules are finite-dimensional.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The spaces of bulk fields

The multiplicity `TensorCat.inductionMultiplicity` is the dimension of a space of bimodule
morphisms. In a locally finite category, so in every fusion category, this space is
finite-dimensional: the multiplicity is zero only when there is no morphism but zero.

## Main statements

* `Checks.BulkFieldSpaces.finite_homSubmodule`: the spaces are finite-dimensional.
* `Checks.BulkFieldSpaces.inductionMultiplicity_eq_zero_iff`: the multiplicity zero.
-/

open CategoryTheory TensorCat

universe w v u

namespace Checks.BulkFieldSpaces

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- The bimodule morphisms between two bimodules of a locally finite category form a
finite-dimensional space. -/
theorem finite_homSubmodule {A B M N : C} [MonObj A] [MonObj B] (P : BimoduleStructure A B M)
    (Q : BimoduleStructure A B N) : FiniteDimensional k (P.homSubmodule k Q) :=
  have := IsLocallyFinite.finite_hom (k := k) M N
  inferInstance

/-- In a locally finite category the multiplicity is zero exactly when the induced bimodule has no
morphism to the algebra but zero. -/
theorem inductionMultiplicity_eq_zero_iff [BraidedCategory C] (s t : Bool) (A : C) [MonObj A]
    (U V : C) : inductionMultiplicity k s t A U V = 0 ↔
      ((BimoduleStructure.self A).induce s t U V).homSubmodule k (BimoduleStructure.self A) = ⊥ :=
  have := finite_homSubmodule k ((BimoduleStructure.self A).induce s t U V)
    (BimoduleStructure.self A)
  Submodule.finrank_eq_zero

end Checks.BulkFieldSpaces

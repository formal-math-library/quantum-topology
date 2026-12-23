/-
The finite-dimensional comodules over a Hopf algebra with bijective antipode form a tensor
category.
-/
import Canon.TensorCat.Basic
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.Comodule.Dual

/-!
# The tensor category of comodules

* `FDComod.bijective_algebraMap_end_unit`: over a bialgebra, the endomorphisms of the unit
  comodule are the scalars.
* `FDComod.isMultitensor_of_isCoopAntipode`, `FDComod.isTensor_of_isCoopAntipode`: over a Hopf
  algebra with an antipode of the co-opposite bialgebra (for instance the inverse of a bijective
  antipode), the finite-dimensional comodules form a tensor category: a locally finite abelian
  rigid monoidal category with bilinear tensor product and scalar endomorphisms of the unit.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The endomorphisms of the unit comodule of a bialgebra are the scalars. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (FDComod k A)))) := by
  refine ⟨fun a b hab => ?_, fun f => ⟨Hom.toLinearMap f (1 : k), ?_⟩⟩
  · have h : a • 𝟙 (𝟙_ (FDComod k A)) = b • 𝟙 (𝟙_ (FDComod k A)) := hab
    have h2 := LinearMap.congr_fun (congrArg Hom.toLinearMap h) (1 : k)
    change a • (1 : k) = b • (1 : k) at h2
    simpa using h2
  · apply hom_ext
    apply LinearMap.ext_ring
    change Hom.toLinearMap f (1 : k) • (1 : k) = Hom.toLinearMap f (1 : k)
    rw [smul_eq_mul, mul_one]

end Bialgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A]

/-- The finite-dimensional comodules over a Hopf algebra with an antipode of the co-opposite
bialgebra form a multitensor category. -/
theorem isMultitensor_of_isCoopAntipode {σ : A →ₗ[k] A} (hσ : IsCoopAntipode σ) :
    TensorCat.IsMultitensor k (FDComod k A) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom M N := inferInstanceAs (Module.Finite k (homSubmodule M N))
  hasFiniteLength := hasFiniteLength
  rigid := nonempty_rigidCategory hσ
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance

/-- The finite-dimensional comodules over a Hopf algebra with an antipode of the co-opposite
bialgebra form a tensor category. -/
theorem isTensor_of_isCoopAntipode {σ : A →ₗ[k] A} (hσ : IsCoopAntipode σ) :
    TensorCat.IsTensor k (FDComod k A) :=
  { isMultitensor_of_isCoopAntipode hσ with
    unit_end := bijective_algebraMap_end_unit }

end Hopf

end FDComod

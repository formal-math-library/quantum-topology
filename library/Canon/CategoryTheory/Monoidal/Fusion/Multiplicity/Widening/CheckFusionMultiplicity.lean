import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace FusionMultiplicityChecks

open CategoryTheory CategoryTheory.MonoidalCategory

universe w v u

section Multiplicity

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- Off the source's regime: when the multiplicity space `⟨V₁, …, Vₙ⟩` is not finite-dimensional,
`fusionMultiplicity` is `0`, the value of `finrank` there; the source's `dim` has no such branch.
Catalogue: qt-not-fusion-multiplicity. -/
theorem fusionMultiplicity_eq_zero_of_not_finite (l : List C)
    (h : ¬ Module.Finite k (MultiplicitySpace l)) : fusionMultiplicity k l = 0 :=
  Module.finrank_of_not_finite h

end Multiplicity

section Vec

end Vec

section Scalars

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The carrier of the pairing as printed in the source:
when `End(𝟙) = k` (`c ↦ c • 𝟙` bijective), there is exactly one `k`-bilinear pairing
`Hom(A, B) × Hom(A*, B*) → k` whose values, times `1`, are the values of `homPairing`.
Catalogue: qt-def-non-degenerate-pairing-on-hom-spaces. -/
theorem homPairing_existsUnique_scalar (hk : Function.Bijective (fun c : k => c • 𝟙 (𝟙_ C)))
    {A B : C} [HasLeftDual A] [HasLeftDual B] [HasLeftDual (ᘁA : C)]
    (p : A ≅ (ᘁ(ᘁA : C) : C)) :
    ∃! P : (A ⟶ B) →ₗ[k] ((ᘁA : C) ⟶ (ᘁB : C)) →ₗ[k] k,
      ∀ φ φ', P φ φ' • 𝟙 (𝟙_ C) = homPairing k p φ φ' := by
  let e : k ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C))) hk
  refine ⟨(homPairing k p).compr₂ e.symm.toLinearMap, fun φ φ' => ?_, fun P hP => ?_⟩
  · exact e.apply_symm_apply (homPairing k p φ φ')
  · ext φ φ'
    exact hk.1 ((hP φ φ').trans (e.apply_symm_apply _).symm)

variable [LeftRigidCategory C]

end Scalars

end FusionMultiplicityChecks

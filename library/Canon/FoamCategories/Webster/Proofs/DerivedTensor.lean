/-
The derived tensor product with a bimodule is computed by projective resolutions.
-/
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.FoamCategories.Webster.Proofs.LeftDerived

/-!
# Derived tensor products and projective resolutions

In finite type the derived tensor product with a bimodule `P` takes a complex `R` of projective
modules to `R ⊗ P`, naturally, and this determines it.

## Main statements

* `FoamCat.Webster.isDerivedTensor_iff`: a functor with values `R ⊗ P` at the complexes `R` of
  projectives, naturally, is the derived tensor product with `P`, and conversely.
-/

noncomputable section

universe u v

open CategoryTheory

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- **Derived tensor products are computed by projective resolutions.**  A functor `K` of derived
categories is the derived tensor product with the finite-dimensional bimodule `P` exactly if there
are morphisms `K(R) ⟶ R ⊗ P`, natural in the complex `R` of `C↑`, that are invertible when the
terms of `R` are projective. -/
theorem isDerivedTensor_iff (hC : C.IsFiniteType)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'} :
    IsDerivedTensor P K ↔ ∃ α : (scaledQuasiIso C Q D ls ν).Q ⋙ K ⟶
      termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
        (scaledQuasiIso C Q D ls' ν').Q,
      ∀ R : Cplx C Q D ls ν, (∀ i, Projective (R.obj.X i)) → IsIso (α.app R) :=
  ⟨fun ⟨_, h⟩ => (isLeftDerived_iff hC).1 h,
    fun h => ⟨inferInstance, (isLeftDerived_iff hC).2 h⟩⟩

end FoamCat.Webster

end

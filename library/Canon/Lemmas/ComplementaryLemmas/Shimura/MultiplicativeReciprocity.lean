/-
The reciprocity law for the Shimura variety of the multiplicative group.
-/
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.ComplementaryLemmas.ClassField.NaturalNorm
import Canon.Lemmas.ComplementaryLemmas.ClassField.NormReciprocity
import Canon.Lemmas.ComplementaryLemmas.Shimura.MultiplicativeGroup
import Canon.Lemmas.ComplementaryLemmas.Shimura.TorusComponent

/-!
# The norm of ideles and the action on the roots of unity

The homomorphism from the ideles of a number field `E` to the finite ideles of `ℚ` that belongs to
the cocharacter `z ↦ z` is the norm. By class field theory an automorphism of the complex numbers
that acts on the abelian extensions of `E` through an idele acts on the roots of unity through the
norm of this idele.

* `ComplementaryLemmas.MultiplicativeShimura.isNaturalNorm`: the homomorphism is the norm.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct ShimuraDatum NumberField
open LinearMap.GeneralLinearGroup ComplementaryLemmas.EquivariantFunctions
open ComplementaryLemmas.TorusTower ComplementaryLemmas.LineUnits ComplementaryLemmas.CyclotomicIdele
open ComplementaryLemmas.NaturalNorm ComplementaryLemmas.NormReciprocity
open LinearMap (GeneralLinearGroup)
open scoped IsDedekindDomain.FiniteAdeleRing IsMulCommutative

namespace ComplementaryLemmas.MultiplicativeShimura

/-- Every embedding of a subfield of the complex numbers that is a number field extends to an
automorphism of the complex numbers. -/
theorem exists_algEquiv_eq {E : Subfield ℂ} [NumberField E] (σ : E →ₐ[ℚ] ℂ) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : E, τ x = σ x := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  have h1 : minpoly ℚ (b.gen : ℂ) = minpoly ℚ b.gen :=
    minpoly.algebraMap_eq (algebraMap E ℂ).injective b.gen
  obtain ⟨f, hf⟩ := Complex.exists_ringEquiv_apply_eq_of_aeval_minpoly_eq_zero (z := (b.gen : ℂ))
    (w := σ b.gen) ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b.gen).algebraMap) (by
      rw [h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
  have h2 : ((f : ℂ →+* ℂ).comp E.subtype).toRatAlgHom = σ := b.algHom_ext hf
  exact ⟨.ofRingEquiv (f := f) fun q => map_ratCast f q, DFunLike.congr_fun h2⟩

variable {E : Subfield ℂ} [NumberField E] {μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] ℚ)}
  (hμ : ∀ z x, (μ z : Module.End ℂ (ℂ ⊗[ℚ] ℚ)) x = (z : ℂ) • x)
  {r : ∀ (A : Type) [CommRing A] [Algebra ℚ A],
    (E ⊗[ℚ] A)ˣ →* GeneralLinearGroup A (A ⊗[ℚ] ℚ)}
  (hr : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (y : (E ⊗[ℚ] A)ˣ), glMap f (r A y) =
      r B (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) f : E ⊗[ℚ] A →* E ⊗[ℚ] B) y))
  (hr' : ∀ τ : (E →ₐ[ℚ] ℂ) → ℂ ≃ₐ[ℚ] ℂ, (∀ σ (x : E), τ σ x = σ x) →
    ∀ y : (E ⊗[ℚ] ℂ)ˣ, r ℂ y = ((Finset.univ : Finset (E →ₐ[ℚ] ℂ)).toList.map fun σ =>
      glMap ((τ σ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₐ[ℚ] ℂ) (μ (Units.map ((τ σ).symm : ℂ →* ℂ)
        (Units.map (Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) y)))).prod)

include hμ hr hr' in
/-- The homomorphism attached to the multiplicative group is the norm. -/
theorem isNaturalNorm : IsNaturalNorm E fun A _ _ => (det A).comp (r A) where
  natural A B _ _ _ _ f y := by
    refine (congrArg Units.val (det_glMap f (r A y))).symm.trans ?_
    rw [hr]
    rfl
  complex y := by
    choose τ hτ using exists_algEquiv_eq (E := E)
    have h1 (z : ℂˣ) : det ℂ (μ z) = z := det_eq (hμ z)
    have h2 : det ℂ (r ℂ y) = ∏ σ : E →ₐ[ℚ] ℂ,
        Units.map (Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) y := by
      rw [hr' τ hτ, map_list_prod, List.map_map, ← Finset.prod_map_toList]
      refine congrArg List.prod (List.map_congr_left fun σ _ => ?_)
      refine (det_glMap _ _).trans (Units.ext ?_)
      rw [h1]
      exact (τ σ).apply_symm_apply _
    refine (congrArg Units.val h2).trans ?_
    rw [Units.coe_prod]
    rfl

/-- An automorphism of the complex numbers that acts on the maximal abelian extension of `E` through
an idele acts on the roots of unity through its norm, modulo `ℚ` and an open subgroup. -/
theorem inv_mul_finiteNorm_mem {N : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (E ⊗[ℚ] A)ˣ →* Aˣ}
    (hN : IsNaturalNorm E N) (rec : ArtinReciprocityMap E)
    (β : E ⊗[ℚ] AdeleRing ℤ ℚ ≃ₐ[E] AdeleRing (𝓞 E) E) {σ : ℂ ≃+* ℂ} {α : (AdeleRing (𝓞 E) E)ˣ}
    {ι : AlgebraicClosure E →ₐ[E] ℂ}
    (hσ : ∀ y : maximalAbelianExtension E (AlgebraicClosure E), σ (ι y) = ι (rec.art α y))
    {U : Subgroup 𝔸ᶠ[ℤ, ℚ]ˣ} (hU : IsOpen (U : Set 𝔸ᶠ[ℤ, ℚ]ˣ))
    (hQ : ∀ x : ℚˣ, IsDedekindDomain.FiniteAdeleRing.unitEmbedding ℤ ℚ x ∈ U) :
    (cyclotomicIdele ℂ σ)⁻¹ * finiteNorm N β α ∈ U := by
  have h1 : cyclotomicIdele ℂ σ = cyclotomicReciprocity rec α⁻¹ := cyclotomicIdele_eq_of_comp
    ((ι : AlgebraicClosure E →+* ℂ).comp
      (algebraMap (maximalAbelianExtension E (AlgebraicClosure E)) (AlgebraicClosure E))) hσ
  have h2 : (cyclotomicIdele ℂ σ)⁻¹ = cyclotomicReciprocity rec α := by
    rw [h1, map_inv, inv_inv]
  rw [h2, mul_comm]
  exact mul_cyclotomicReciprocity_mem (hN.isLocalNorm β) rec hU hQ α

end ComplementaryLemmas.MultiplicativeShimura

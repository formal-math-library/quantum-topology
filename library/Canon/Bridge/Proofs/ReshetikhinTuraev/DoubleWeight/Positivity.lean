/-
Positivity of the numbers of doubles from the positivity of colouring sums over doubled links.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Basic
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleWeight.Phase
import Canon.Bridge.Proofs.TQFT.Reconstruction.Dagger
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.Surgery

/-!
# Positivity of the numbers of doubles of presented fillings

Fillings of one surface whose doubles are presented by doubled links, with weights a difference
plus the signature of the linking matrix: the numbers `c ^ weight` times the surgery values, with
`c = D / Δ`, are then products of one scalar for each filling, the conjugate of one for the other
and the colouring sum of the doubled link, up to one positive factor.  So positive colouring sums
give reflection positivity.

## Main results

* `Canon.re_sum_double_nonneg_of_doubledLink`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff ComplexConjugate

universe v u

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Finite (SimpleClass C)]

/-- Positive colouring sums over doubled links give positive numbers of the doubles that they
present, if the weights of these are differences plus signatures. -/
theorem re_sum_double_nonneg_of_doubledLink {D : ℝ} (hD0 : 0 < D)
    (hD : (D : ℂ) ^ 2 = sphericalDim ℂ C) {c : ℂ} (hc : c = (D : ℂ) / gaussSumInv ℂ C)
    (hcc : c * conj c = 1) {τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ}
    (hτ : ∀ (W : Bordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface) (n : ℤ)
      (M : ClosedOrientedManifold 3) (κ : M.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier),
      IsOrientationPreserving M.orientation W.orientation κ → ∀ x,
        IsMultiplicativeReshetikhinTuraevValue ℂ C (D : ℂ) M x →
          τ ((⟨W, n⟩ : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty).homMk) =
            c ^ n * x)
    {g : ℕ} {U : CutAxis g} {ι : Type*} {S : ExtendedSurface}
    (X : ι → WeightedBordism ExtendedSurface.empty S) (a : ι → ℤ)
    (L : ι → SpatialFramedLink) (hL : ∀ p, (L p).IsHalfLink U)
    (hpres : ∀ p q, ∃ (M : ClosedOrientedManifold 3) (κ : M.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯
        ((X p).comp (X q).reverse).bordism.carrier),
      IsOrientationPreserving M.orientation ((X p).comp (X q).reverse).bordism.orientation κ ∧
        (doubledLink (hL p) (hL q)).IsSurgeryPresentation M.orientation)
    (hweight : ∀ p q, ((X p).comp (X q).reverse).weight =
      a p - a q + IntegralForm.signature (doubledLink (hL p) (hL q)).linkingMatrix)
    (s : Finset ι)
    (hpos : ∀ (z : ι → ℂ) (m : ι → ι → ℕ)
      (d : ∀ p q, SlicedTangle (Fin (m p q)) (SlicedTangle.NoCoupon (Fin (m p q))) [] [])
      (hd : ∀ p q, (d p q).IsComponentLabelled),
      (∀ p q, (d p q).linkDiagram.RepresentsFramed (doubledLink (hL p) (hL q))) →
        0 ≤ (∑ p ∈ s, ∑ q ∈ s, z p * conj (z q) * colouringSum ℂ C (d p q) (hd p q)).re)
    (z : ι → ℂ) :
    0 ≤ (∑ p ∈ s, ∑ q ∈ s,
      z p * conj (z q) * τ ((X p).homMk ≫ ExtendedSurface.dag (X q).homMk)).re := by
  choose d hd using fun p q => (doubledLink (hL p) (hL q)).exists_isNumberedDiagram
  set z' : ι → ℂ := fun p => z p * c ^ a p / (D : ℂ) ^ (L p).numComponents with hz'
  have hD0' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD0.ne'
  have key : ∀ p q, z p * conj (z q) * τ ((X p).homMk ≫ ExtendedSurface.dag (X q).homMk) =
      (((D ^ (g + 1))⁻¹ : ℝ) : ℂ) *
        (z' p * conj (z' q) * colouringSum ℂ C (d p q) (hd p q).isComponentLabelled) := by
    intro p q
    obtain ⟨M, κ, hκ, hP⟩ := hpres p q
    have hval : τ ((X p).homMk ≫ ExtendedSurface.dag (X q).homMk) =
        c ^ ((X p).comp (X q).reverse).weight * reshetikhinTuraevFormula ℂ C (D : ℂ)
          (doubledLink (hL p) (hL q)) (d p q) (hd p q).isComponentLabelled :=
      hτ ((X p).comp (X q).reverse).bordism _ M κ hκ _
        (IsMultiplicativeReshetikhinTuraevValue.of_isValue
          ⟨hD, _, _, d p q, (hd p q).isComponentLabelled, hP, (hd p q).representsFramed, rfl⟩)
    have hphase := zpow_weight_mul_phase (hc ▸ hcc) (a p) (a q)
      (IntegralForm.signature (doubledLink (hL p) (hL q)).linkingMatrix)
    rw [← hc] at hphase
    have hm : (D : ℂ) ^ ((doubledLink (hL p) (hL q)).numComponents + 1) =
        (D : ℂ) ^ (g + 1) * ((D : ℂ) ^ (L p).numComponents * (D : ℂ) ^ (L q).numComponents) := by
      show (D : ℂ) ^ (g + ((L p).numComponents + (L q).numComponents) + 1) = _
      ring
    rw [hval, hweight p q, reshetikhinTuraevFormula,
      show ((doubledLink (hL p) (hL q)).sigmaPos : ℤ) - (doubledLink (hL p) (hL q)).sigmaNeg =
        IntegralForm.signature (doubledLink (hL p) (hL q)).linkingMatrix from rfl, hm, hz']
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.ofReal_inv,
      Complex.ofReal_pow, div_eq_mul_inv, mul_inv] at hphase ⊢
    linear_combination (z p * conj (z q) * ((D : ℂ) ^ (g + 1))⁻¹ *
      ((D : ℂ) ^ (L p).numComponents)⁻¹ * ((D : ℂ) ^ (L q).numComponents)⁻¹ *
      colouringSum ℂ C (d p q) (hd p q).isComponentLabelled) * hphase
  simp_rw [key, ← Finset.mul_sum, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity)
    (hpos z' _ d (fun p q => (hd p q).isComponentLabelled) fun p q => (hd p q).representsFramed)

end Canon

end

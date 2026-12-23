/-
Products of the bimodules of crossed red strands as products of strips.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue
import Canon.FoamCategories.Webster.Proofs.OrderStrips.Products
import Canon.Lemmas.FloerLinks.Webster.Moves.ReducedProduct
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransport

/-!
# Products of crossed red strands as products of strips

When `B_σ` and `B_τ` are the strips of their orders in the block, their tensor product over the
algebra between them is that of the strips over the corner of the middle order. If the strips
multiply bijectively without higher `Tor`, so do the bimodules, a diagram over a diagram being
read as its product.

## Main results

* `FloerLinks.Webster.RedStrip.bijective_braidingStrip_comp_composeBraidingTensor`: the
  product.
* `FloerLinks.Webster.RedStrip.isTorAcyclic_braidingBimodule`: the higher `Tor`.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open KLR KLR.StendhalTriple RedKLR MulOpposite BalancedTensorProduct
open KLR.WStendhalDiagram (inversions)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) {π σ τ π₂ π₃ : Equiv.Perm (Fin l)}
  {h : lam' = lam ∘ ⇑π⁻¹} {hπ : π₂ = σ * π} {h₂ : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π₂⁻¹}
  {hπ₃ : π₃ = τ * π₂}
  (hσ : Function.Bijective (braidingStrip hQ lam hν π σ h hπ))
  (hτ : Function.Bijective (braidingStrip hQ lam hν π₂ τ h₂ hπ₃))

/-- The tensor product of the bimodules as that of the strips. -/
def stripTensor :
    BalancedTensorProduct (TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) ν)
      (BraidingBimodule Q lam' σ ν) (BraidingBimodule Q (lam' ∘ ⇑σ⁻¹) τ ν) →+
    BalancedTensorProduct (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π₂).Corner
      (Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π)
        (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π₂))
      (Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π₂)
        (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π₃)) :=
  tensorTransport (algebraValue hQ lam hν π₂ h₂)
    (AddEquiv.ofBijective _ hσ) (braidingStrip_op_smul hQ lam hν π σ h hπ h₂)
    (AddEquiv.ofBijective _ hτ) (braidingStrip_smul hQ lam hν π₂ τ h₂ hπ₃)

/-- It is bijective. -/
theorem stripTensor_bijective : Function.Bijective (stripTensor hQ lam hν hσ hτ) := by
  refine ⟨tensorTransport_injective .., fun z => ?_⟩
  induction z using tmul_induction with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y =>
    obtain ⟨x, rfl⟩ := hσ.2 x
    obtain ⟨y, rfl⟩ := hτ.2 y
    exact ⟨tmulHom _ _ _ x y, rfl⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩

include hσ hτ

/-- **The product, followed by the map to the strip, is bijective** when that of the strips is. -/
theorem bijective_braidingStrip_comp_composeBraidingTensor
    (hlen : inversions (τ * σ) = inversions σ + inversions τ) (hπ' : π₃ = τ * σ * π)
    (hex : HasExactProduct (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π)
      (isIdempotentElem_blockUnit π₂) (isIdempotentElem_blockUnit π₃)) :
    Function.Bijective (fun z => braidingStrip hQ lam hν π (τ * σ) h hπ'
      (composeBraidingTensor Q hlen z)) := by
  have key : ∀ z, braidingStrip hQ lam hν π (τ * σ) h hπ' (composeBraidingTensor Q hlen z) =
      Strip.mulHom (stripTensor hQ lam hν hσ hτ z) := fun z =>
    DFunLike.congr_fun (addHom_ext
      (φ := (braidingStrip hQ lam hν π (τ * σ) h hπ').comp (composeBraidingTensor Q hlen))
      (ψ := Strip.mulHom.comp (stripTensor hQ lam hν hσ hτ)) fun x y => Strip.ext
        (val_braidingStrip_composeBraiding hQ lam hν π σ h hπ h₂ hπ₃ hπ' hlen x y)) z
  rw [funext key]
  exact hex.2.comp (stripTensor_bijective hQ lam hν hσ hτ)

/-- **Without higher `Tor`** over the algebra between them, when the strips have none. -/
theorem isTorAcyclic_braidingBimodule
    (hex : HasExactProduct (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π)
      (isIdempotentElem_blockUnit π₂) (isIdempotentElem_blockUnit π₃)) :
    IsTorAcyclic (TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) ν) (BraidingBimodule Q lam' σ ν)
      (BraidingBimodule Q (lam' ∘ ⇑σ⁻¹) τ ν) :=
  IsTorAcyclic.of_ringEquiv (algebraValue hQ lam hν π₂ h₂)
    (AddEquiv.ofBijective _ hσ) (braidingStrip_op_smul hQ lam hν π σ h hπ h₂)
    (AddEquiv.ofBijective _ hτ) (braidingStrip_smul hQ lam hν π₂ τ h₂ hπ₃) hex.1

end FloerLinks.Webster.RedStrip

end

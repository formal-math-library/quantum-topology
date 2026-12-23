/-
Reduced products of the bimodules of crossed red strands.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockProduct
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBijective
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidTensor

/-!
# Reduced products of crossed red strands

The bimodules of crossed red strands are the strips between orders of the red colours in the
block of the extended KLR algebra, where reduced products are exact. So the product
`B_σ ⊗ B_τ → B_(τσ)` is bijective and has no higher `Tor` when the inversions add up.

## Main results

* `FloerLinks.Webster.hasReducedProducts`: `HasReducedProducts` holds.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster

universe u v

open KLR RedKLR RedStrip
open KLR.WStendhalDiagram (inversions)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- **Reduced products of crossed red strands are exact.** -/
theorem hasReducedProducts (hQ : IsParameterPolynomials C Q) : HasReducedProducts k Q := by
  intro l lam ν σ τ hlen
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  have h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹ := rfl
  have hπ : σ = σ * 1 := (mul_one σ).symm
  have hπ' : τ * σ = τ * σ * 1 := (mul_one _).symm
  have hσ := braidingStrip_bijective hQ lam hν 1 σ h hπ
  have hτ := braidingStrip_bijective hQ lam hν σ τ (π' := τ * σ) (rfl : lam ∘ ⇑σ⁻¹ = _) rfl
  have hex : ∀ π₂ π₃, π₂ = σ * 1 → π₃ = τ * σ * 1 →
      HasExactProduct (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam)
        (μ := Multiset.toFinsupp ν) 1) (isIdempotentElem_blockUnit π₂)
        (isIdempotentElem_blockUnit π₃) := fun π₂ π₃ e e' => by
    subst e e'
    exact hasExactProduct_blockUnit 1 σ τ hlen
  refine ⟨isTorAcyclic_braidingBimodule hQ lam hν hσ hτ (hex _ _ hπ hπ'), ?_⟩
  have hinj := (braidingStrip_bijective hQ lam hν 1 (τ * σ) h hπ').1
  have hc := bijective_braidingStrip_comp_composeBraidingTensor hQ lam hν hσ hτ hlen hπ'
    (hex _ _ hπ hπ')
  exact ⟨fun a b e => hc.1 (congrArg _ e), fun y => (hc.2 _).imp fun z hz => hinj hz⟩

end FloerLinks.Webster

end

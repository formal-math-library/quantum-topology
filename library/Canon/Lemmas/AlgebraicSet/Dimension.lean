/-
The dimension of a closed subset of an affine algebraic set is the Krull dimension of its
coordinate ring.
-/
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Dimension and the coordinate ring

Let `V` be a set with a finitely generated algebra `A` of regular functions with values in an
algebraically closed field `k`, such that every homomorphism of `k`-algebras `A → k` is the
evaluation at a point of `V`. For a Zariski closed subset `Z` of `V`, the irreducible closed
subsets of `Z` correspond, with inclusions reversed, to the prime ideals of `A` that contain the
vanishing ideal of `Z`. Hence the dimension `AlgebraicSet.dim A Z`, a supremum of lengths of
chains of irreducible closed subsets, is the Krull dimension of the coordinate ring
`A ⧸ I(Z)`, a supremum of lengths of chains of prime ideals.

## Main statement

* `AlgebraicSet.dim_eq_ringKrullDim_quotient`: `dim A Z = ringKrullDim (A ⧸ I(Z))` for closed `Z`.
-/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k))

/-- In an affine algebraic set over an algebraically closed field, the dimension of a Zariski
closed subset `Z`, defined by chains of irreducible closed subsets, is the Krull dimension of its
coordinate ring `A ⧸ I(Z)`. -/
theorem dim_eq_ringKrullDim_quotient [IsAlgClosed k] [Algebra.FiniteType k A]
    (hsurj : ∀ φ : A →ₐ[k] k, ∃ x : V, ∀ f : A, φ f = (f : V → k) x) {Z : Set V}
    (hZ : IsClosed[zariskiTopology A] Z) :
    dim A Z = ringKrullDim (A ⧸ vanishingIdeal A Z) := by
  let _ := zariskiTopology A
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso
    (vanishingIdeal A Z).primeSpectrumQuotientOrderIsoZeroLocus]
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥Z) = _
  have hemb := hZ.isClosedEmbedding_subtypeVal
  have hcl : ∀ W : TopologicalSpace.IrreducibleCloseds ↥Z,
      zeroLocus A (vanishingIdeal A (Subtype.val '' (W : Set ↥Z)) : Set A) =
        Subtype.val '' (W : Set ↥Z) := fun W =>
    zeroLocus_vanishingIdeal_of_isClosed A (hemb.isClosedMap _ W.isClosed')
  have hsub : ∀ p : ↥(PrimeSpectrum.zeroLocus (vanishingIdeal A Z : Set A)),
      zeroLocus A (p.1.asIdeal : Set A) ⊆ Z := fun p =>
    (zeroLocus_anti A p.2).trans (zeroLocus_vanishingIdeal_of_isClosed A hZ).subset
  apply le_antisymm
  · rw [← Order.krullDim_orderDual
      (α := ↥(PrimeSpectrum.zeroLocus (vanishingIdeal A Z : Set A)))]
    refine Order.krullDim_le_of_strictMono (fun W => OrderDual.toDual
      ⟨⟨vanishingIdeal A (Subtype.val '' (W : Set ↥Z)),
        vanishingIdeal_isPrime A _ (W.isIrreducible'.image _ continuous_subtype_val.continuousOn)⟩,
        ?_⟩) ?_
    · intro f hf
      rintro _ ⟨x, -, rfl⟩
      exact hf x.1 x.2
    · intro W₁ W₂ h
      rw [OrderDual.toDual_lt_toDual]
      refine lt_of_le_of_ne ?_ ?_
      · change vanishingIdeal A _ ≤ vanishingIdeal A _
        exact vanishingIdeal_anti A (Set.image_mono h.le)
      · intro heq
        have h1 : vanishingIdeal A (Subtype.val '' (W₂ : Set ↥Z)) =
            vanishingIdeal A (Subtype.val '' (W₁ : Set ↥Z)) :=
          congrArg (fun q : ↥(PrimeSpectrum.zeroLocus (vanishingIdeal A Z : Set A)) =>
            q.1.asIdeal) heq
        have h2 : Subtype.val '' (W₂ : Set ↥Z) = Subtype.val '' (W₁ : Set ↥Z) := by
          rw [← hcl W₂, ← hcl W₁, h1]
        have h3 : (W₂ : Set ↥Z) = (W₁ : Set ↥Z) :=
          Subtype.val_injective.image_injective h2
        exact h.ne (SetLike.coe_injective h3.symm)
  · rw [← Order.krullDim_orderDual (α := TopologicalSpace.IrreducibleCloseds ↥Z)]
    refine Order.krullDim_le_of_strictMono (fun p => OrderDual.toDual
      ⟨Subtype.val ⁻¹' zeroLocus A (p.1.asIdeal : Set A), ⟨?_, ?_⟩,
        (isClosed_zeroLocus A _).preimage continuous_subtype_val⟩) ?_
    · have hp := p.1.isPrime
      obtain ⟨x, hx⟩ := (isIrreducible_zeroLocus_of_isPrime A hsurj p.1.asIdeal).1
      exact ⟨⟨x, hsub p hx⟩, hx⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro D₁ D₂ h₁ h₂ hD
      have hp := p.1.isPrime
      have hirr := (isIrreducible_zeroLocus_of_isPrime A hsurj p.1.asIdeal).2
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      rcases hirr _ _ (hemb.isClosedMap _ h₁) (hemb.isClosedMap _ h₂) (fun x hx => by
        rcases hD (show (⟨x, hsub p hx⟩ : ↥Z) ∈ _ from hx) with h | h
        · exact Or.inl ⟨_, h, rfl⟩
        · exact Or.inr ⟨_, h, rfl⟩) with h | h
      · left
        intro x hx
        obtain ⟨y, hy, hyx⟩ := h hx
        rwa [← Subtype.ext hyx]
      · right
        intro x hx
        obtain ⟨y, hy, hyx⟩ := h hx
        rwa [← Subtype.ext hyx]
    · intro p q h
      rw [OrderDual.toDual_lt_toDual]
      have hpq : p.1.asIdeal ≤ q.1.asIdeal := h.le
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        exact zeroLocus_anti A hpq hx
      · intro heq
        have h1 : (Subtype.val ⁻¹' zeroLocus A (q.1.asIdeal : Set A) : Set ↥Z) =
            Subtype.val ⁻¹' zeroLocus A (p.1.asIdeal : Set A) :=
          congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥Z => (W : Set ↥Z)) heq
        have h2 : zeroLocus A (q.1.asIdeal : Set A) = zeroLocus A (p.1.asIdeal : Set A) := by
          ext x
          constructor
          · intro hx
            have : (⟨x, hsub q hx⟩ : ↥Z) ∈
                (Subtype.val ⁻¹' zeroLocus A (q.1.asIdeal : Set A) : Set ↥Z) := hx
            rw [h1] at this
            exact this
          · intro hx
            have : (⟨x, hsub p hx⟩ : ↥Z) ∈
                (Subtype.val ⁻¹' zeroLocus A (p.1.asIdeal : Set A) : Set ↥Z) := hx
            rw [← h1] at this
            exact this
        have h3 : q.1.asIdeal = p.1.asIdeal := by
          have hq := q.1.isPrime
          have hp := p.1.isPrime
          rw [← vanishingIdeal_zeroLocus_of_isRadical A hsurj hq.isRadical,
            ← vanishingIdeal_zeroLocus_of_isRadical A hsurj hp.isRadical, h2]
        exact h.ne (Subtype.ext (PrimeSpectrum.ext h3.symm))

end AlgebraicSet

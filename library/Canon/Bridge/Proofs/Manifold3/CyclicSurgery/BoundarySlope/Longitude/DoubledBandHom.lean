/-
The band homomorphism in the setting of a doubled split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledCrossing
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledMinimal
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Pairing
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Periods
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups

/-!
# The band homomorphism of a doubled split

In the setting of a doubled split the first piece is injective in the manifold.  When small
separating surfaces are boundary parallel, the crossings of the torus with the copies show that
the split along the tubed surface of any strand has the band homomorphism, with the pairs the
strands.

## Main results

* `CyclicSurgery.Split.IsDoubled.isPi1Injective_pieceOne`: the first piece is injective.
* `CyclicSurgery.Split.IsDoubled.exists_bandHom`: the homomorphism.
-/

open Set Function Topology Real FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Manifold3 (slopeDistance)

noncomputable section

namespace CyclicSurgery.Split.IsDoubled

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {τ : C(Circle × Circle, M)} {r : ℤ × ℤ}
  {φ : FundamentalGroup M (τ (1, 1)) →* Multiplicative ℤ} {E : Canon.TwoSidedCut M}
  {f : C(M, Circle)} {R : C(M, M)} {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}

omit [ConnectedSpace M] [CompactSpace M] in
/-- **The first piece is injective.** -/
theorem isPi1Injective_pieceOne (h : P.IsDoubled τ r φ E f R Ψ) :
    Manifold3.IsPi1Injective P.pieceOne := by
  rw [h.pieceOne_eq]
  refine h.isPi1Injective_preimage _ fun x => ?_
  obtain ⟨H, -, h1, hfix⟩ := exists_push_compl_collarBand E
  have hsub : (collarBand E (Ioo (-1) 1))ᶜ ⊆ E.surfaceᶜ := compl_subset_compl.2 (by
    rw [surface_eq_collarBand]
    exact collarBand_mono E (by norm_num))
  let incl : C(((collarBand E (Ioo (-1) 1))ᶜ : Set M), (E.surfaceᶜ : Set M)) :=
    ⟨Set.inclusion hsub, continuous_inclusion _⟩
  let push : C((E.surfaceᶜ : Set M), ((collarBand E (Ioo (-1) 1))ᶜ : Set M)) :=
    ⟨fun z => ⟨H (1, z), h1 z⟩, (by fun_prop : Continuous fun z => (H (1, z) : M)).subtype_mk _⟩
  have hid : push.comp incl = ContinuousMap.id _ := ContinuousMap.ext fun z => by
    refine Subtype.ext ?_
    exact congrArg (fun w : (E.surfaceᶜ : Set M) => (w : M)) (hfix 1 (incl z) z.2)
  have hS := E.isPi1Injective_compl Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
    h.isPi1Injective (incl x)
  intro u v huv
  refine FundamentalGroup.map_injective_of_comp_eq_id incl push hid x (hS ?_)
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  exact huv

/-- **The band homomorphism of a doubled split.** When small separating surfaces are boundary
parallel, the split along the tubed surface of any strand has the homomorphism of the capped
surface and one letter for each strand of its first piece, different strands different letters. -/
theorem exists_bandHom (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
    (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
    {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    (hrank : ∀ x y : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      x ^ m * y ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
    {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
    {E : Canon.TwoSidedCut M} {f : C(M, Circle)} {R : C(M, M)}
    {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}
    (h : P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r φ E f R Ψ)
    (hsmall : HasNoSmallSeparating (T.torus 0) r P.num) {l : ℕ} (hl : Odd l) (hn : 2 ≤ P.num)
    [PathConnectedSpace (P.tubeSplit hl hn).surface] (x₀ : (P.tubeSplit hl hn).surface) :
    let S := P.tubeSplit hl hn
    let K := S.circleKernel x₀ univ
    ∃ (U : Type) (_ : Finite U) (idx : ↥(univ : Set ℕ) → U)
      (g : Monoid.Coprod (FundamentalGroup S.surface x₀ ⧸ K) (FreeGroup U) →*
        FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)),
      Surjective idx ∧
      (∀ k k' : (univ : Set ℕ), (k : ℕ) ≡ k' [MOD 2 * S.num] → idx k = idx k') ∧
      (∀ k, ∃ k', idx k' = idx k ∧ ¬ (k' : ℕ) ≡ k [MOD 2 * S.num]) ∧
      (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → (k' : ℕ) ≡ k + 1 [MOD 2 * S.num] →
        idx k' = idx k) ∧
      (∀ k k' : (univ : Set ℕ), Odd (k : ℕ) → Odd (k' : ℕ) → idx k = idx k' →
        (k : ℕ) ≡ k' [MOD 2 * S.num]) ∧
      (∀ z, ∃ k ∈ K, g (.inl (QuotientGroup.mk z)) = S.surfaceHomOne x₀ (z * k)) ∧
      (∀ u, g (.inr (FreeGroup.of u)) ∈ K.map (S.surfaceHomOne x₀)) ∧
      g.range = (S.surfaceHomOne x₀).range ∧ (∀ j, S.strandOne x₀ j ∈ g.range) ∧
      ∀ (k : (univ : Set ℕ)) (c : C(Circle, S.surface)), (∀ u, (c u : M) = S.circle k u) →
        ∀ y, RepresentsLoop y c → ∃ d ∈ (S.surfaceHomOne x₀).range,
          S.surfaceHomOne x₀ y = d * g (.inr (.of (idx k))) * d⁻¹ ∨
            S.surfaceHomOne x₀ y = d * (g (.inr (.of (idx k))))⁻¹ * d⁻¹ := by
  intro S K
  obtain ⟨Ψ', hΨ', -⟩ := P.exists_tubeSplit_torus hl hn
  obtain ⟨hper, hmal⟩ := S.periodHom_malnormal x₀ hM T C hvol (Ψ'.trans Ψ) fun q =>
    (hΨ' q).trans (h.torus_eq _)
  have hmal1 := hmal (.ofAdd (1, 0)) fun h' => by
    simpa using congrArg (fun v => (Multiplicative.toAdd v).1) h'
  have htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1 := fun h' => by
    simpa using congrArg (fun v => (Multiplicative.toAdd v).1) (hper (h'.trans (map_one _).symm))
  have hess : ¬ (P.circle 0).Nullhomotopic := fun h0 => by
    refine S.not_nullhomotopic_circle_zero x₀ htwo ((S.nullhomotopic_circle_iff 1).1 ?_)
    rw [P.tubeSplit_circle hl hn le_rfl (by omega)]
    exact (P.nullhomotopic_circle_iff _).2 h0
  obtain ⟨θ, g, c, hg, hlift, hc, hne, hcross⟩ := h.exists_crossing
  exact P.exists_tubeSplit_bandHom (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM)
    h.range_torus h.flat (T.isEmbedding 0) h.torus_eq h.coordinates
    (h.isBoundaryParallel_of_compressed hM T hr hrank hφ hsmall) hess h.isPi1Injective_pieceOne
    θ hg hlift hc hne hcross hl hn
    (h.isPathConnected_tubedAt l) x₀ hmal1

end CyclicSurgery.Split.IsDoubled

end

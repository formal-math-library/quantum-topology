/-
The strands of a doubled split filled one after another.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledBandHom
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalvesExist
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StageInduction
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeCompressible
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeTransfer

/-!
# The stages of a doubled split

When small separating surfaces are boundary parallel, the halves of a doubled split are injective
in the first piece and a surface tubed along one strand is not while there is room.  So, given the
step of handle addition, the induction over the strands gives for the split along a tube what
makes its band homomorphism injective: for planar halves along every strand, with a handle along
one, unless the capped halves are injective with all strands filled.

## Main results

* `CyclicSurgery.Split.IsDoubled.not_isFilledInjective_tubedAt`: no room, no injective tube.
* `CyclicSurgery.Split.IsDoubled.isAspherical_stages_of_planar`: planar halves.
* `CyclicSurgery.Split.IsDoubled.exists_stages`: halves with a handle.
-/

open Set Function Topology FundamentalGroup
open Manifold3.CyclicSurgery.Tower
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.Split.IsDoubled

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
  (C : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior M)) (hvol : C.volume < ⊤)
  {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
  (hrank : ∀ x y : FundamentalGroup M (T.torus 0 (1, 1)), ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
    x ^ m * y ^ n ∈ commutator (FundamentalGroup M (T.torus 0 (1, 1))))
  {φ : FundamentalGroup M (T.torus 0 (1, 1)) →* Multiplicative ℤ} (hφ : Surjective φ)
  {E : Canon.TwoSidedCut M} {f : C(M, Circle)} {R : C(M, M)}
  {Ψ : Circle × Circle ≃ₜ Circle × Circle} {P : Split M}
  (h : P.IsDoubled ⟨T.torus 0, (T.isEmbedding 0).continuous⟩ r φ E f R Ψ)
  (hsmall : HasNoSmallSeparating (T.torus 0) r P.num)
  (H : P.DoubledHalves) (hH : ∀ b, ∃ s : ℝ, H.half b = R ⁻¹' collarBand E {s})
  (hstep : ∀ L ⊆ Finset.range P.num, ∀ i < P.num, i ∉ L →
    (H.genus ≠ 0 ∨ H.HasRoom (insert i L)) → H.InjectiveAt L →
    ¬ P.IsFilledInjective (P.tubedAt_subset_pieceOne i) L →
    H.InjectiveAt (insert i L) ∧ H.IsAsphericalAt L i)

include h hH in
omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [CompactSpace M] in
/-- **With no strand filled the halves are injective.** -/
theorem injectiveAt_empty : H.InjectiveAt ∅ := by
  refine DoubledHalves.injectiveAt_empty H fun b => ?_
  obtain ⟨s, hs⟩ := hH b
  show Manifold3.IsPi1Injective (H.half b)
  rw [hs]
  exact h.isPi1Injective_preimage _
    (isPi1Injective_collarBand E (fun x => h.isPi1Injective x) _)

include hM C hvol hr hrank hφ h hsmall in
/-- **A tubed surface is not injective while there is room.** -/
theorem not_isFilledInjective_tubedAt {L : Finset ℕ} (hL : L ⊆ Finset.range P.num) {i : ℕ}
    (hi : i < P.num) (hroom : H.HasRoom (insert i L)) :
    ¬ P.IsFilledInjective (P.tubedAt_subset_pieceOne i) L := by
  obtain ⟨j, hj, hjL, -⟩ := id hroom
  have hn : 2 ≤ P.num := by
    have : j ≠ i := fun e => hjL (e ▸ Finset.mem_insert_self i L)
    omega
  have key : ∀ {l : ℕ} (hl : Odd l) (hn : 2 ≤ P.num) [PathConnectedSpace (P.tubeSplit hl hn).surface]
      (x₀ : (P.tubeSplit hl hn).surface),
      (P.tubeSplit hl hn).periodHom x₀ (.ofAdd (2, 0)) ≠ 1 ∧
      ∀ g, g * (P.tubeSplit hl hn).periodHom x₀ (.ofAdd (1, 0)) * g⁻¹ ∈
          ((P.tubeSplit hl hn).periodHom x₀).range →
        g ∈ ((P.tubeSplit hl hn).periodHom x₀).range := fun {l} hl hn _ x₀ => by
    obtain ⟨Ψ', hΨ', -⟩ := P.exists_tubeSplit_torus hl hn
    obtain ⟨hper, hmal⟩ := (P.tubeSplit hl hn).periodHom_malnormal x₀ hM T C hvol (Ψ'.trans Ψ)
      fun q => (hΨ' q).trans (h.torus_eq _)
    exact ⟨fun h' => by
      simpa using congrArg (fun v => (Multiplicative.toAdd v).1) (hper (h'.trans (map_one _).symm)),
      hmal (.ofAdd (1, 0)) fun h' => by
        simpa using congrArg (fun v => (Multiplicative.toAdd v).1) h'⟩
  have hpc := P.isPathConnected_tubeSplit_surface (odd_two_mul_add_one i) hn
    (H.isPathConnected_tubedAt i)
  have : PathConnectedSpace (P.tubeSplit (odd_two_mul_add_one i) hn).surface :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (P.tubeSplit (odd_two_mul_add_one i) hn).surface)
  have hess : ¬ (P.circle 0).Nullhomotopic := fun h0 => by
    refine (P.tubeSplit (odd_two_mul_add_one i) hn).not_nullhomotopic_circle_zero x₀
      (key _ hn x₀).1 (((P.tubeSplit (odd_two_mul_add_one i) hn).nullhomotopic_circle_iff 1).1 ?_)
    rw [P.tubeSplit_circle _ hn le_rfl (by omega)]
    exact (P.nullhomotopic_circle_iff _).2 h0
  obtain ⟨θ, g, c, hg, hlift, hc, hne, hcross⟩ := h.exists_crossing
  exact H.not_isFilledInjective_of_pairing
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM) h.range_torus h.flat
    (T.isEmbedding 0) h.torus_eq h.coordinates
    (h.isBoundaryParallel_of_compressed hM T hr hrank hφ hsmall) hess h.isPi1Injective_pieceOne
    θ hg hlift hc hne hcross (fun hl hn _ x₀ => (key hl hn x₀).2) hL hi hroom

include hM C hvol hr hrank hφ h hsmall hH hstep in
/-- **Planar halves.** In the split along any tube the circle of any strand has infinite order
with the others filled, and the circles of the others are aspherical. -/
theorem isAspherical_stages_of_planar {i : ℕ} (hi : i < P.num) (hn : 2 ≤ P.num)
    [PathConnectedSpace (P.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (P.tubeSplit (odd_two_mul_add_one i) hn).surface) {j : ℕ} (hj : j < P.num - 1) :
    (∀ L ⊆ (Finset.range (P.num - 1)).erase j, ∀ m ∈ (Finset.range (P.num - 1)).erase j, m ∉ L →
      IsAsphericalRelator (QuotientGroup.mk' ((P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
        (Set.inclusion inter_subset_left x) (filledCircles L))
          ((P.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x m))) ∧
      ¬ IsOfFinOrder (QuotientGroup.mk' ((P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
        (Set.inclusion inter_subset_left x) (filledCircles ((Finset.range (P.num - 1)).erase j)))
          ((P.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x j)) := by
  have hempty := h.injectiveAt_empty T H hH
  have hleft : ∀ L ⊆ Finset.range P.num, ∀ i < P.num, i ∉ L → H.HasRoom (insert i L) →
      ¬ P.IsFilledInjective (P.tubedAt_subset_pieceOne i) L := fun L hL i hi _ hroom =>
    h.not_isFilledInjective_tubedAt hM T C hvol hr hrank hφ hsmall H hL hi hroom
  refine ⟨fun L hL m hm hmL => H.isAsphericalRelator_pieceLoop_of_ne
    (fun L hL k hk hkL hroom => H.isAsphericalAt_of_hasRoom hempty hstep hleft hL hk hkL hroom)
    hi hn x hj hL hm hmL,
    H.not_isOfFinOrder_pieceLoop hi hn x hj
      (H.injectiveAt_of_hasRoom hempty hstep hleft
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        ⟨i, hi, fun hm => Finset.notMem_erase i _ (Finset.mem_of_mem_erase hm),
          .inr ⟨P.otherStrand i j, P.otherStrand_lt i j, Finset.notMem_erase _ _,
            P.otherStrand_ne hi hj⟩⟩)⟩

include hM C hvol hr hrank hφ h hsmall hH hstep in
/-- **Halves with a handle.** The capped surface of the split along some tube is injective in the
capped piece, which has sections along the strands, or both capped halves are injective. -/
theorem exists_stages (hg : H.genus ≠ 0) (hn : 2 ≤ P.num) :
    (∃ i < P.num, ∀ [PathConnectedSpace (P.tubeSplit (odd_two_mul_add_one i) hn).surface]
      (x : (P.tubeSplit (odd_two_mul_add_one i) hn).surface),
      ((P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
          (Set.inclusion (inter_subset_left :
            (P.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) x) univ).comap
          ((P.tubeSplit (odd_two_mul_add_one i) hn).surfaceHomOne x) ≤
        (P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel x univ ∧
      HasSections (QuotientGroup.mk' ((P.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
          (Set.inclusion (inter_subset_left :
            (P.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) x) univ))
        fun j : Fin (P.tubeSplit (odd_two_mul_add_one i) hn).num =>
          (P.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x j) ∨
    H.InjectiveAt (Finset.range P.num) := by
  have hempty := h.injectiveAt_empty T H hH
  have hleft : ∀ L ⊆ Finset.range P.num, ∀ i < P.num, i ∉ L → H.HasRoom (insert i L) →
      ¬ P.IsFilledInjective (P.tubedAt_subset_pieceOne i) L := fun L hL i hi _ hroom =>
    h.not_isFilledInjective_tubedAt hM T C hvol hr hrank hφ hsmall H hL hi hroom
  refine (H.exists_tubeInjective_or_injectiveAt_range hempty hstep hleft hg).imp_left ?_
  rintro ⟨i, hi, hinj⟩
  refine ⟨i, hi, fun {_} x => ⟨P.comap_circleKernel_univ_le_of_isFilledInjective hi hn hinj x, ?_⟩⟩
  exact H.hasSections_tubeSplit
    (fun L hL k hk hkL hroom => H.isAsphericalAt_of_hasRoom hempty hstep hleft hL hk hkL hroom)
    hg hi hn x

end CyclicSurgery.Split.IsDoubled

end

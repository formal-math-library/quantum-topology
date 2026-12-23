/-
Heights with a regular zero level and the signs of a sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Depth
import Canon.Bridge.Proofs.Sutured.NotTaut.LevelSurface
import Canon.Lemmas.Bordism.CompactSurface

/-!
# Sided heights

A competitor of `R` is the zero level of a sided height: a smooth function, negative on `R₋` and
positive on `R₊`, whose zeros are regular, those on the boundary along the boundary.  A height is
straight in a collar if near the boundary it does not change along the collar lines.

## Main definitions

* `Sutured.NotTaut.IsRegularHeight G`: a height with regular zeros.
* `Sutured.NotTaut.IsSidedHeight γ G`: a sided height.
* `Sutured.NotTaut.IsStraight c G u`: `G` is `u` along the short collar lines.
* `Sutured.NotTaut.IsCoordinate γ T`: a coordinate across the annuli.

## Main results

* `Sutured.NotTaut.IsRegularHeight.exists_hasChiMinus`: the zero level has a complexity.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- A smooth height with regular zeros, along the boundary at boundary zeros. -/
structure IsRegularHeight (G : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G
  regular : ∀ x, G x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
    (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v ≠ (0 : ℝ)

/-- A regular height that is negative on `R₋` and positive on `R₊`. -/
structure IsSidedHeight (γ : SuturedManifold o) (G : M → ℝ) : Prop extends IsRegularHeight G where
  neg_of_mem : ∀ x ∈ γ.rMinus, G x < 0
  pos_of_mem : ∀ x ∈ γ.rPlus, 0 < G x

/-- For small depths the height is constant along the collar lines, equal to `u`. -/
def IsStraight (c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M) (G : M → ℝ)
    (u : (𝓡∂ 3).boundary M → ℝ) : Prop :=
  ∃ δ > 0, ∀ q, Manifold.halfLineCoord q.1 < δ → G (c q) = u q.2

/-- A smooth function on the boundary that is the saturated coordinate in the collars of the
annuli and lies beyond `±1` on the rest of `R±`. -/
structure IsCoordinate (γ : SuturedManifold o) (T : (𝓡∂ 3).boundary M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ T
  apply_collar : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2
  one_lt : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus \ γ.annuli → 1 < T y
  lt_neg_one : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus \ γ.annuli → T y < -1

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A smooth function that equals a regular height near each of its own zeros is regular. -/
theorem IsRegularHeight.of_eventuallyEq {G G' : M → ℝ} (h : IsRegularHeight G)
    (hG' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G') (heq : ∀ x, G' x = 0 → G' =ᶠ[𝓝 x] G) :
    IsRegularHeight G' := by
  refine ⟨hG', fun x hx => ?_⟩
  obtain ⟨v, hv, hd⟩ := h.regular x ((heq x hx).eq_of_nhds ▸ hx)
  exact ⟨v, hv, by rwa [(heq x hx).mfderiv_eq]⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The negative of a regular height is regular. -/
theorem IsRegularHeight.neg {G : M → ℝ} (hG : IsRegularHeight G) :
    IsRegularHeight fun x => -G x := by
  refine ⟨contDiff_neg.contMDiff.comp hG.contMDiff, fun x hx => ?_⟩
  obtain ⟨v, hv, hd⟩ := hG.regular x (neg_eq_zero.1 hx)
  refine ⟨v, hv, fun h0 => hd ?_⟩
  rw [show (fun x => -G x) = -G from rfl, mfderiv_neg] at h0
  exact neg_eq_zero.1 h0

omit [CompactSpace M] [T2Space M] in
/-- The zero level is a smooth two-sided surface. -/
theorem IsRegularHeight.isSmoothTwoSidedSurface {G : M → ℝ} (h : IsRegularHeight G) :
    Canon.IsSmoothTwoSidedSurface (G ⁻¹' {0}) :=
  ⟨isClosed_singleton.preimage h.contMDiff.continuous, univ, G, isOpen_univ,
    h.contMDiff.contMDiffOn, by ext x; simp, fun x hx => h.regular x hx⟩

/-- The zero level of a regular height on an oriented manifold has a complexity. -/
theorem IsRegularHeight.exists_hasChiMinus {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {G : N → ℝ} (h : IsRegularHeight G) :
    ∃ c : ℕ, Surface.HasChiMinus ↥(G ⁻¹' {0}) c := by
  obtain ⟨_, _, ⟨R⟩⟩ := exists_orientation_level o h.contMDiff h.regular
  have : CompactSpace ↥(G ⁻¹' {0}) := isCompact_iff_compactSpace.1
    (isClosed_singleton.preimage h.contMDiff.continuous).isCompact
  exact BordismB.exists_hasChiMinus_of_compact R

end Sutured.NotTaut

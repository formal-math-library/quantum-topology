/-
The coordinates of the two-point space and the coordinates of nearby pairs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Basic

/-!
# Coordinates of nearby pairs on the two-point space

Over the diagonal the two-point space `C₂(M)` has the coordinates `(h, t, p, r, w)` of nearby pairs:
in each of its charts there they are polynomials.

## Main results

* `BVBFV.TwoPointSpace.exists_nearbyPair`: the coordinates of nearby pairs in a chart.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {x₀ : P.M}

/-- Coordinates of nearby pairs with both points in the chart. -/
theorem mem_nearbyPairDomain_iff {a : NearbyPair n} (ha : a ∈ nearbyScales n) :
    a ∈ nearbyPairDomain P x₀ ↔ ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).symm (nearbyPairMap a) ∈
      (chartAt (HalfSpacePair n) (x₀, x₀)).target := by
  have h1 : a ∈ nearbyPairDomain P x₀ ↔
      nearbyPairMap a ∈ (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target := by
    refine ⟨nearbyPairMap_mem_target, fun h => ?_⟩
    rw [extChartAt_prod] at h
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2, h.1, h.2⟩
  rw [h1, extChartAt_target]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [ModelWithCorners.range_prod]
  exact nearbyPairMap_mem_range ha

namespace TwoPointPiece

/-- The coordinates of the first blow-up are coordinates of nearby pairs. -/
theorem cornerPair_mem {k : Fin (n + 2)} {ε : ℤˣ} {c : ℝ} {x : TwoPointModel n}
    (hx : x ∈ (boundary x₀ k ε c : TwoPointPiece P.M n).domain) :
    cornerPair k ε c (twoPointModel n x) ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (cornerPair k ε c (twoPointModel n x)) =
        (boundary x₀ k ε c : TwoPointPiece P.M n).pair x :=
  ⟨(mem_nearbyPairDomain_iff (cornerPair_mem_nearbyScales hx)).2 hx.2.1, rfl⟩

/-- The coordinates of the second blow-up are coordinates of nearby pairs. -/
theorem diagonalPair_mem {l : Fin (n + 1)} {ε : ℤˣ} {c : ℝ} {x : TwoPointModel n}
    (hx : x ∈ (diagonal x₀ l ε c : TwoPointPiece P.M n).domain) :
    diagonalPair l ε c (twoPointModel n x) ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (diagonalPair l ε c (twoPointModel n x)) =
        (diagonal x₀ l ε c : TwoPointPiece P.M n).pair x :=
  ⟨(mem_nearbyPairDomain_iff (diagonalPair_mem_nearbyScales hx)).2 hx.2.1, rfl⟩

end TwoPointPiece

namespace TwoPointSpace

/-- **Coordinates of nearby pairs.** In the chart at a point over the diagonal the two points have
coordinates `(h, t, p, r, w)` that depend smoothly on the coordinates of the chart. -/
theorem exists_nearbyPair (c : TwoPointSpace n P.M)
    (hc : (blowDown n P.M c).1 = (blowDown n P.M c).2) :
    ∃ (x₀ : P.M) (σ : PairCoordinates n → NearbyPair n), ContDiff ℝ ∞ σ ∧
      ∀ z ∈ (extChartAt (twoPointModel n) c).target, σ z ∈ nearbyPairDomain P x₀ ∧
        nearbyPoints P x₀ (σ z) =
          blowDown n P.M ((extChartAt (twoPointModel n) c).symm z) := by
  have h1 := fun z => Manifold.GluingPieces.exists_extChartAt_symm_eq
    (P := twoPointPieces n P.M) (I := twoPointModel n) (x := c) (z := z)
  obtain ⟨w₀, hw₀⟩ := Manifold.GluingPieces.mem_range_pieceAt (P := twoPointPieces n P.M)
    (I := twoPointModel n) c
  revert h1 w₀
  generalize (twoPointPieces n P.M).pieceAt (twoPointModel n) c = i
  intro h1 w₀ hw₀
  cases i with
  | apart x₀ y₀ s =>
    rw [← hw₀] at hc
    exact absurd hc w₀.2.2.2
  | boundary x₀ k ε s =>
    refine ⟨x₀, cornerPair k ε s, contDiff_cornerPair k ε s, fun z hz => ?_⟩
    obtain ⟨w, rfl, hw⟩ := h1 z hz
    rw [hw]
    exact TwoPointPiece.cornerPair_mem w.2
  | diagonal x₀ l ε s =>
    refine ⟨x₀, diagonalPair l ε s, contDiff_diagonalPair l ε s, fun z hz => ?_⟩
    obtain ⟨w, rfl, hw⟩ := h1 z hz
    rw [hw]
    exact TwoPointPiece.diagonalPair_mem w.2

end TwoPointSpace

end BVBFV

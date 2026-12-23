/-
The bound of the grid invariant τ by the genus of a slice surface.
-/
import Canon.Knot.FourBallGenus
import Canon.Knot.SliceKnot
import Canon.KnotFloer.GridTau
import Canon.KnotFloer.Tau.Proofs.ConcordanceInvariance
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.PlaneMovieReverse
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.GridConcordance.Hat.UnknotTwoPresents
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SliceMovie

/-!
# The bound of `τ` by the four-ball genus

A slice surface of genus `g` of a knot gives a connected movie of Euler characteristic `-2 g`
from a curve without crossings to a diagram of the knot.  Followed in both directions, it gives
`|τ| ≤ g` on every grid diagram of the knot.

## Main results

* `GridConcordance.abs_le_of_isHatTau_of_isSliceSurface`: `|τ| ≤ g` for a slice surface.
* `GridConcordance.abs_le_fourBallGenus_of_isHatTau`,
  `GridConcordance.abs_le_fourBallGenus_of_isGridTau`: `|τ| ≤ g₄`.
* `GridConcordance.eq_zero_of_isHatTau_of_isSlice`, `GridConcordance.isGridTau_zero_of_isSlice`:
  slice knots have vanishing `τ`.
-/

open scoped Manifold

namespace GridConcordance

/-- **`|τ| ≤ g` for a slice surface of genus `g`**, on every grid diagram of the knot. -/
theorem abs_le_of_isHatTau_of_isSliceSurface
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (hS : Knot.IsSliceSurface K S g)
    {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K) {t : ℤ} (ht : G.IsHatTau t) :
    |t| ≤ g := by
  obtain ⟨k, M, D₀, D₁, hK, hD₁, hD₀, h0, hN, he, hc⟩ := hS.exists_planeMovie
  obtain ⟨M', h0', hN', he', hc'⟩ := M.exists_reverse
  have hM : M.IsConnected :=
    M.isConnected_of_forall_eq hc (Fin.cast (congrArg Sigma.fst h0).symm 0)
  have hM' : M'.IsConnected :=
    M'.isConnected_of_forall_eq (hc' hc) (Fin.cast (congrArg Sigma.fst (h0'.trans hN)).symm 0)
  obtain ⟨k₀, hk₀⟩ := D₀.exists_isDiagramOf
  have hk : Knot.unknot.toSphere.IsotopicB k₀.toSphere :=
    (Knot.Link.isotopic_toSphere_iff.2 (hk₀.isotopic_unknot_of_crossingNumber_le_two
      (by rw [D₀.crossingNumber_eq_zero_iff.2 hD₀]; exact Nat.zero_le 2))).symm
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  rw [Grid.Diagram.isHatTau_iff_hasHatCycle] at ht
  obtain ⟨b, hb, hb'⟩ :=
    Grid.hasHatCycle_of_planeMovie M hM h0 hN hk₀ hk hD₁ hK presents_unknotTwo hG
    (Grid.Diagram.unknotTwo_hasHatCycle_zero 0) 0
  obtain ⟨c, hc₂, hc₃⟩ := Grid.hasHatCycle_of_planeMovie M' hM' (h0'.trans hN) (hN'.trans h0)
    hD₁ hK hk₀ hk hG presents_unknotTwo ht.1 0
  have h₁ : t ≤ b := by
    by_contra hlt
    exact ht.2 (hb'.mono (by omega))
  have h₂ := (Grid.Diagram.hasHatCycle_unknotTwo_iff 0 c).1 hc₃
  rw [he] at hb
  rw [he', he] at hc₂
  rw [abs_le]
  omega

/-- **`|τ| ≤ g₄`**, on every grid diagram of the knot. -/
theorem abs_le_fourBallGenus_of_isHatTau
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K) {t : ℤ} (ht : G.IsHatTau t) :
    |t| ≤ (Knot.fourBallGenus K : ℤ) := by
  obtain ⟨S, hS⟩ : ∃ S, Knot.IsSurfaceInBall K S (Knot.fourBallGenus K) :=
    Nat.sInf_mem (s := {g | ∃ S, Knot.IsSurfaceInBall K S g})
      (by obtain ⟨S, g, h⟩ := Knot.exists_isSliceSurface K; exact ⟨g, S, h⟩)
  exact abs_le_of_isHatTau_of_isSliceSurface hS hG ht

/-- The invariant `τ` of a slice knot is zero on every grid diagram of it. -/
theorem eq_zero_of_isHatTau_of_isSlice
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hs : Knot.IsSlice K) {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K) {t : ℤ}
    (ht : G.IsHatTau t) : t = 0 := by
  have h0 : Knot.fourBallGenus K = 0 := hs
  have h := abs_le_fourBallGenus_of_isHatTau hG ht
  rw [h0, Nat.cast_zero] at h
  exact abs_nonpos_iff.1 h

/-- The invariant `τ` of a knot is bounded by its four-ball genus. -/
theorem abs_le_fourBallGenus_of_isGridTau
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ}
    (ht : KnotFloer.IsGridTau K t) : |t| ≤ (Knot.fourBallGenus K : ℤ) := by
  obtain ⟨⟨n, G, hG⟩, h⟩ := ht
  exact abs_le_fourBallGenus_of_isHatTau hG (h n G hG)

/-- **A slice knot has invariant `τ` zero.** -/
theorem isGridTau_zero_of_isSlice
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hs : Knot.IsSlice K) : KnotFloer.IsGridTau K 0 := by
  obtain ⟨τ, hτ⟩ := Grid.exists_tauFunction
  refine ⟨(hτ K).2, fun n G hG => ?_⟩
  have h := (hτ K).1 n G hG
  rwa [eq_zero_of_isHatTau_of_isSlice hs hG h] at h

end GridConcordance

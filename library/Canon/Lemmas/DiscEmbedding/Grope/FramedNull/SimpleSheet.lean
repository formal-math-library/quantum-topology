import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Chart
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.Meridian
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Strip
import Canon.Lemmas.Topology.DiscHomogeneous

/-!
# The sheet at the simple points of a plumbed disc

Near the simple points a thickened disc of a plumbed family is, in one chart, the sheet of the
complement of the family.  The simple points of a disc form a connected set, so a meridian disc
at one of them gives meridian discs at all of them.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_isSheetChart`: the chart.
* `DiscEmbedding.PlumbedDiscs.hasMeridianDiscs_of_isSimple`: meridian discs at all simple points.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {κ : Type*} (D : PlumbedDiscs J M κ) {O : Set M}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] in
/-- The simple points are the points of the open disc off the preimages of double points. -/
theorem isSimple_iff {i : κ} {x : ℂ} : D.IsSimple i x ↔ ‖x‖ < 1 ∧ x ∉ D.centres i := by
  simp [IsSimple, centres]

/-- A thickened disc, read near its simple points, is a chart in which the complement of the
family in `O` is the complement of the sheet `w = 0`. -/
theorem exists_isSheetChart (hO : IsOpen O) (i : κ) :
    ∃ U, IsSheetChart J (O \ D.support) (D.toFun i) U ∧
      ∀ x, D.IsSimple i x → D.toFun i (x, 0) ∈ O → (x, (0 : ℂ)) ∈ U := by
  refine ⟨D.strip i ∩ D.toFun i ⁻¹' O, ⟨((D.contMDiffOn i).continuousOn.mono
    (D.strip_subset i)).isOpen_inter_preimage (D.isOpen_strip i) hO,
    fun p hp => D.isLocalDiffeomorphAt_toFun i (D.strip_subset i hp.1),
    (D.injOn_strip i).mono inter_subset_left,
    fun p hp => D.mem_interior i p (D.strip_subset i hp.1), fun p hp => ?_⟩,
    fun x hx hxO => ⟨D.mk_zero_mem_strip hx.1 (D.isSimple_iff.1 hx).2, hxO⟩⟩
  have hiff : D.toFun i p ∈ D.support ↔ p.2 = 0 := by
    simp [PlumbedDiscs.support, D.strip_mem_disc_iff hp.1]
  exact ⟨fun h h0 => h.2 (hiff.2 h0), fun h0 => ⟨hp.2, fun h => h0 (hiff.1 h)⟩⟩

variable [T2Space M]

/-- Meridian discs at one simple point of a disc give meridian discs at all of them. -/
theorem hasMeridianDiscs_of_isSimple (hO : IsOpen O) {i : κ}
    (hin : ∀ x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ O) {x y : ℂ} (hx : D.IsSimple i x)
    (hy : D.IsSimple i y) (hmer : HasMeridianDiscs J (O \ D.support) (D.toFun i) x) :
    HasMeridianDiscs J (O \ D.support) (D.toFun i) y := by
  obtain ⟨U, hU, hUx⟩ := D.exists_isSheetChart hO i
  have hN : ∀ p, p ∈ ball (0 : ℂ) 1 \ D.centres i ↔ D.IsSimple i p := fun p => by
    rw [D.isSimple_iff]
    simp
  exact hmer.slide hU (isOpen_ball.sdiff (D.finite_centres i).isClosed)
    (DiscHomogeneous.isPreconnected_ball_diff (D.finite_centres i))
    (fun p hp => hUx p ((hN p).1 hp) (hin p (mem_ball_zero_iff.1 hp.1))) ((hN x).2 hx) ((hN y).2 hy)

end DiscEmbedding.PlumbedDiscs

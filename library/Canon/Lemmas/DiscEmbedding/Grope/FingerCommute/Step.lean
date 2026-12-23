/-
One finger move of plumbed discs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Group
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Push
import Canon.Lemmas.Manifold.ModelTopology

/-!
# One finger move

A finger move in a small chart in which plumbed discs are two planes moves the discs inside the
box of the chart and keeps their signed numbers of self pairs.  The fundamental group of the
complement maps onto the new one, keeping the free loops off the box, and the meridians of the two
sheets get commuting images.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_move`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (offBox box corner_mem meridianFst meridianSnd plane)
open FundamentalGroup (fromPath)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] {ι : Type*}
  [FiniteDimensional ℝ EM] [T2Space M] [Finite ι]
  {D : PlumbedDiscs J M ι} {W T : Set M}

/-- **One finger move.**  In a chart where the discs are two planes a finger move makes the two
meridians commute. -/
theorem exists_move [IsManifold J 1 M]
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M} (hD : D.PreservesOrientation ν o) (hW : IsOpen W)
    (hS : IsPathConnected (W \ D.support)) {e : ℂ × ℂ → M}
    (he : D.IsChartMissing W T e) (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane)
    (f : C(offBox, ↥(W \ D.support))) (hf : ∀ z, (f z : M) = e z) :
    ∃ D' : PlumbedDiscs J M ι, D.IsMovedIn D' (e '' box) ∧ D'.PreservesOrientation ν o ∧
      (∀ i, D'.selfCount i = D.selfCount i) ∧ IsPathConnected (W \ D'.support) ∧
      ∃ (y' : ↥(W \ D'.support))
        (φ : FundamentalGroup ↥(W \ D.support) (f ⟨_, corner_mem⟩) →*
          FundamentalGroup ↥(W \ D'.support) y'),
        Function.Surjective φ ∧ KeepsLoops (e '' box) φ ∧
        Commute (φ (FundamentalGroup.map f ⟨_, corner_mem⟩
            (fromPath (Path.Homotopic.Quotient.mk meridianFst))))
          (φ (FundamentalGroup.map f ⟨_, corner_mem⟩
            (fromPath (Path.Homotopic.Quotient.mk meridianSnd)))) := by
  obtain ⟨D', hmove, hor, hcount, hsupp'⟩ := exists_pushed hD he hsupp
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J M
  have hclosed : IsClosed D.support :=
    isClosed_iUnion_of_finite fun i => ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      ((D.contMDiffOn i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D.radius_pos⟩)).isClosed
  obtain ⟨hpc, y', φ, hφ⟩ := exists_hom_of_push hW hclosed he.isOpenEmbedding
    (he.range_subset.trans sdiff_subset) hS hsupp hsupp' hmove.support_diff f hf
  exact ⟨D', hmove, hor, hcount, hpc, y', φ, hφ⟩

end DiscEmbedding.PlumbedDiscs

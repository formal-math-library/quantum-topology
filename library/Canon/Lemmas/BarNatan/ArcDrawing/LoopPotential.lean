/-
The function on the field of a picture which tells the inside of a closed strand.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Regions
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.LoopWindow

/-!
# The inside of a closed strand

A closed strand of a picture of a planar arc diagram is a Jordan curve.  The function which tells
its inside from its outside is locally constant off the strands; it takes both values near each
point of the closed strand and only one value near each point of the other strands.

## Main result

* `RefinedNotions.ArcPicture.exists_loopPotential`
-/

open Set Metric BarNatan Underlying Jordan
open scoped Topology

noncomputable section

namespace RefinedNotions.ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-- **Across a closed strand** a locally constant function with two values jumps, which does not
jump across any other strand. -/
theorem exists_loopPotential (P : ArcPicture ks p) {K : Set ℂ}
    (hK : K ∈ connectedComponentIn P.strands '' P.strands) (hKx : ∀ x, P.point x ∉ K) :
    ∃ f : ℂ → Bool, ContinuousOn f P.field ∧ (∀ z ∈ K, valuesAt P.field f z = univ) ∧
      ∀ z ∈ P.strands \ K, ∃ c, valuesAt P.field f z = {c} := by
  classical
  obtain ⟨hJ, hK1⟩ := P.isJordanCurve_of_forall_point_notMem hK hKx
  have hsub := P.subset_of_forall_point_notMem hK hKx
  have hout {z : ℂ} (hz : z ∉ K) (h : z ∉ inside K) : z ∈ outside K :=
    ((inside_union_outside K).ge hz).resolve_left h
  have hloc {z : ℂ} (hz : z ∉ K) : ∀ᶠ y in 𝓝 z, decide (y ∈ inside K) = decide (z ∈ inside K) := by
    by_cases h : z ∈ inside K
    · filter_upwards [hJ.isOpen_inside.mem_nhds h] with y hy
      rw [decide_eq_true h, decide_eq_true hy]
    · filter_upwards [hJ.isOpen_outside.mem_nhds (hout hz h)] with y hy
      rw [decide_eq_false h, decide_eq_false (disjoint_right.1 (disjoint_inside_outside K) hy)]
  -- near the closed strand the points off it lie in the field
  have hO : IsOpen ((ball (0 : ℂ) 1 \ (P.strands \ K)) \
      ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖)) :=
    (isOpen_ball.sdiff (P.isClosed_strands_sdiff hK hKx)).sdiff
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall)
  have key {z : ℂ} (hz : z ∈ K) {V : Set ℂ} (hV : V ⊆ Kᶜ) (hzV : z ∈ closure V) :
      z ∈ closure (P.field ∩ V) := by
    refine mem_closure_iff.2 fun W hW hzW => ?_
    obtain ⟨y, ⟨hyW, ⟨hy1, hyS⟩, hyC⟩, hyV⟩ := mem_closure_iff.1 hzV _ (hW.inter hO)
      ⟨hzW, ⟨hK1 hz, fun h => h.2 hz⟩, (hsub hz).2⟩
    refine ⟨y, hyW, ⟨ball_subset_closedBall hy1, fun h => h.elim (fun h => hyS ⟨h, hV hyV⟩)
      fun h => hyC ?_⟩, hyV⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, (P.hole_mem_closedBall i).2 (mem_ball_zero_iff.1 hw).le⟩
  refine ⟨fun z => decide (z ∈ inside K), fun z hz => ?_, fun z hz => ?_, fun z hz =>
    ⟨decide (z ∈ inside K), ?_⟩⟩
  · exact ((continuousAt_const (y := decide (z ∈ inside K))).congr
      ((hloc fun h => hz.2 (Or.inl (hsub h).1)).mono fun _ => Eq.symm)).continuousWithinAt
  · refine eq_univ_of_forall fun c => ?_
    cases c
    · refine closure_mono (inter_subset_inter_right _ fun y hy => ?_)
        (key hz (fun y hy hyK => ?_) (frontier_subset_closure (hJ.frontier_outside.ge hz)))
      · exact decide_eq_false (disjoint_right.1 (disjoint_inside_outside K) hy)
      · exact (inside_union_outside K).le (Or.inr hy) hyK
    · refine closure_mono (inter_subset_inter_right _ fun y hy => ?_)
        (key hz (fun y hy hyK => ?_) (frontier_subset_closure (hJ.frontier_inside.ge hz)))
      · exact decide_eq_true hy
      · exact (inside_union_outside K).le (Or.inl hy) hyK
  · obtain ⟨V₁, V₂, hV⟩ := P.exists_areSides hz.1
    have h1 : z ∈ closure P.field :=
      closure_mono hV.subset_left (hV.mem_closure.self_of_nhds hz.1).1
    refine Subset.antisymm (fun c hc => ?_) (singleton_subset_iff.2 ?_)
    · obtain ⟨y, ⟨-, hyc⟩, hy⟩ :=
        ((mem_closure_iff_frequently.1 hc).and_eventually (hloc hz.2)).exists
      exact hyc.symm.trans hy
    · exact mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 h1).and_eventually
        (hloc hz.2)).mono fun y hy => hy)

end RefinedNotions.ArcPicture

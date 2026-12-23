/-
Frames along one map on a subset of the plane.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange

/-!
# Frames along one map

A representative with a smooth frame on a subset `S` of the plane has a frame that is smooth in
the chart at each point, and its change to a second smooth frame along the same map is smooth.
The subsets in mind are the domains of polygons, the strip without some points of an edge.

## Main results

* `FarFloer.Signs.contDiffWithinAt_frameInChart`: the frame in a chart.
* `FarFloer.Signs.contDiffOn_coframe_comp_frame`: the change of frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {S : Set (ℝ × ℝ)} {r r' : StripRep d X}

/-- The frame of the representative is smooth and invertible on `S`. -/
def IsFramedOn (r : StripRep d X) (S : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ S, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (S ×ˢ univ)

namespace IsFramedOn

/-- The frame after the inverse frame. -/
theorem frame_coframe (hr : IsFramedOn r S) {p : ℝ × ℝ} (hp : p ∈ S) (v : Fin d → ℂ) :
    r.frame p (r.coframe p v) = v :=
  DFunLike.congr_fun (hr.1 p hp).1 v

/-- The inverse frame after the frame. -/
theorem coframe_frame (hr : IsFramedOn r S) {p : ℝ × ℝ} (hp : p ∈ S) (v : Fin d → ℂ) :
    r.coframe p (r.frame p v) = v :=
  DFunLike.congr_fun (hr.1 p hp).2 v

/-- The map is continuous. -/
theorem continuousOn_map (hr : IsFramedOn r S) : ContinuousOn r.map S := by
  have h : ContinuousOn (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1) (S ×ˢ univ) :=
    (FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_continuousOn hr.2.continuousOn
  exact h.comp (f := fun q => (q, (0 : Fin d → ℂ)))
    (continuous_id.prodMk continuous_const).continuousOn fun q hq => ⟨hq, mem_univ _⟩

end IsFramedOn

/-- **The frame in a chart is smooth.** -/
theorem contDiffWithinAt_frameInChart (hr : IsFramedOn r S) {z : X} {p : ℝ × ℝ} (hp : p ∈ S)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (r.frameInChart z) S p ∧
      ∀ᶠ q in 𝓝[S] p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  have hev := (hr.continuousOn_map p hp).eventually_mem
    ((isOpen_extChartAt_source z).mem_nhds hz)
  refine ⟨?_, hev⟩
  obtain ⟨u, huo, hpu, hu⟩ := mem_nhdsWithin.1 hev
  refine ContDiffWithinAt.mono_of_mem_nhdsWithin
    ((contDiffOn_clm_apply.2 fun v q hq => ?_ : ContDiffOn ℝ ∞ (r.frameInChart z) (S ∩ u)) p
      ⟨hp, hpu⟩)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (huo.mem_nhds hpu)))
  have hsrc : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := hu ⟨hq.2, hq.1⟩
  have h1 := hr.2.mono (prod_mono inter_subset_left Subset.rfl) (q, v)
    (show (q, v) ∈ (S ∩ u) ×ˢ univ from ⟨hq, mem_univ _⟩)
  have h2 := ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
      z).contMDiffWithinAt_iff (IM := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (IB := 𝓘(ℝ, Fin d → ℂ)) (by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        rwa [extChartAt_source] at hsrc)).1 h1
  refine ((contMDiffWithinAt_iff_contDiffWithinAt.1 h2.2).comp (f := fun q' => (q', v)) q
    (contDiffWithinAt_id.prodMk contDiffWithinAt_const) fun q' hq' => ⟨hq', mem_univ _⟩).congr
    (fun q' hq' => ?_) ?_
  · exact (Orientation.trivializationAt_snd_eq (hu ⟨hq'.2, hq'.1⟩) _).symm
  · exact (Orientation.trivializationAt_snd_eq hsrc _).symm

/-- The inverse frame through the frame in a chart. -/
theorem coframe_eq_inverse (hr : IsFramedOn r S) {z : X} {p : ℝ × ℝ} (hp : p ∈ S)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (w : Fin d → ℂ) :
    r.coframe p w = Ring.inverse (r.frameInChart z p)
      ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
        (⟨r.map p, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2) := by
  have hU := Orientation.frameInChart_inverse (hr.1 p hp) hz
  have h : r.frameInChart z p (r.coframe p w) =
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
        (⟨r.map p, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2 := by
    rw [Orientation.trivializationAt_snd_eq hz]
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r.map p) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r.frame p (r.coframe p w)) = _
    rw [hr.frame_coframe hp]
  rw [← h]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hU) (r.coframe p w)).symm

/-- **The change between two smooth frames along one map is smooth.** -/
theorem contDiffOn_coframe_comp_frame (hr : IsFramedOn r S) (hr' : IsFramedOn r' S)
    (hm : ∀ p ∈ S, r'.map p = r.map p) :
    ContDiffOn ℝ ∞ (fun p => (r'.coframe p).comp (r.frame p)) S := by
  intro p hp
  set z := r'.map p with hz
  have hzs : r'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨h', hev'⟩ := contDiffWithinAt_frameInChart hr' hp hzs
  obtain ⟨h, -⟩ := contDiffWithinAt_frameInChart hr hp (hm p hp ▸ hzs)
  obtain ⟨u, hu⟩ := Orientation.frameInChart_inverse (hr'.1 p hp) hzs
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r'.frameInChart z q)) S p :=
    (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (r'.frameInChart z p))
      |>.comp_contDiffWithinAt p h'
  have key : ∀ q ∈ S, r'.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      (r'.coframe q).comp (r.frame q) =
        Ring.inverse (r'.frameInChart z q) * r.frameInChart z q := by
    intro q hq hqs
    ext1 v
    rw [ContinuousLinearMap.comp_apply, coframe_eq_inverse hr' hq hqs,
      Orientation.trivializationAt_snd_eq hqs, hm q hq]
    rfl
  refine (hi.clm_comp h).congr_of_eventuallyEq ?_ (key p hp hzs)
  filter_upwards [hev', self_mem_nhdsWithin] with q hq hqs
  exact key q hqs hq

end FarFloer.Signs

end

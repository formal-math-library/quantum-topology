/-
The linearised operators of two frames along one triangle correspond.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange

/-!
# Two frames along one triangle

The linearised operators of two frames along one map correspond under the change of frame at every
point inside the triangle.  As the linearised equation is local, it is read on sections with
compact support inside, so that no estimate at the corners is needed.

## Main results

* `FarFloer.ContactIndependence.triangleOperator_reframe`: the change of frame carries one
  linearised operator to the other.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis Complex

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- Along one map the change of frame carries the linearised operator of the one representative
to that of the other inside the triangle. -/
theorem triangleOperator_reframe (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ q ∈ triangleStrip, r'.map q = r.map q) (hl : IsTriangleLinearization r K)
    (hl' : IsTriangleLinearization r' K) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p := by
  have hS : triangleStrip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq => mem_triangleStrip_of_mem_interior hq
  have hps := mem_of_mem_nhds hS
  set z := r'.map p with hzdef
  have hz : r'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  have hz' : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := hm p hps ▸ hz
  have hframe : ∀ z : X, ∀ q ∈ triangleStrip, r'.frameInChart z q (r.reframe r' 0 ξ q) =
      r.frameInChart z q (ξ q) := fun z q hq => by
    have := DFunLike.congr_fun (hr'.2.1 q hq).1 (r.frame q (ξ q))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    simp only [StripRep.frameInChart, StripRep.reframe, sub_zero, Prod.mk.eta]
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r'.map q) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r'.frame q (r'.coframe q (r.frame q (ξ q)))) = _
    rw [this, hm q hq]
    rfl
  have hPξ : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ContDiffAt ℝ ∞ (r.reframe r' 0 ξ) q := by
    intro q hq
    have hqS : triangleStrip ∈ 𝓝 q := Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq) fun w hw => mem_triangleStrip_of_mem_interior hw
    have hqs := mem_of_mem_nhds hqS
    obtain ⟨h', hev⟩ := contDiffAt_frameInChart_triangle hr' hq
      (mem_extChartAt_source (r'.map q))
    obtain ⟨h, -⟩ := contDiffAt_frameInChart_triangle hr hq (z := r'.map q)
      (hm q hqs ▸ mem_extChartAt_source (r'.map q))
    obtain ⟨u, hu⟩ := Orientation.frameInChart_inverse (hr'.2.1 q hqs)
      (mem_extChartAt_source (r'.map q))
    refine (((hu ▸ u.contDiffAt_ringInverse :
      ContDiffAt ℝ ∞ Ring.inverse (r'.frameInChart (r'.map q) q)).comp q h').clm_apply
        (h.clm_apply (hξ.1.2.1.contDiffAt hqS))).congr_of_eventuallyEq ?_
    filter_upwards [hev, hqS] with w hw hws
    rw [Function.comp_apply, ← hframe _ w hws]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _
      (Orientation.frameInChart_inverse (hr'.2.1 w hws) hw)) _).symm
  set ρ := min p.1 (1 - p.1) / 2
  have hρ : 0 < ρ := half_pos (lt_min hp.1.1 (sub_pos.2 hp.1.2))
  have hρ' : ρ ≤ p.1 / 2 ∧ ρ ≤ (1 - p.1) / 2 :=
    ⟨div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le,
      div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le⟩
  let β : ContDiffBump p := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  set η : ℝ × ℝ → Fin d → ℂ := fun q => β q • r.reframe r' 0 ξ q with hη
  have hβ : ∀ q, ρ ≤ dist q p → η q = 0 := fun q hq => by
    simp [hη, β.zero_of_le_dist hq]
  have hηs : ContDiff ℝ ∞ η := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    rcases lt_or_ge (dist q p) (2 * ρ) with hq | hq
    · refine β.contDiffAt.smul (hPξ q ⟨?_, mem_univ _⟩)
      have h1 : |q.1 - p.1| < 2 * ρ := by
        refine lt_of_le_of_lt ?_ hq
        rw [Prod.dist_eq, ← Real.dist_eq]
        exact le_max_left _ _
      constructor <;> linarith [abs_lt.1 h1]
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (show ρ < dist q p by linarith)] with q' hq'
      exact hβ q' hq'.le
  have hηmem : η ∈ triangleSections d := by
    refine mem_triangleSections_of_eq_zero hηs (a := p.1 / 2) (b := (1 + p.1) / 2)
      (R := |p.2| + ρ) (half_pos hp.1.1) (by linarith [hp.1.2]) fun q hq => hβ q ?_
    rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq]
    rcases hq with hq | hq | hq
    · left
      rw [abs_of_nonpos] <;> linarith [hp.1.1]
    · left
      rw [abs_of_nonneg] <;> linarith [hp.1.2]
    · right
      linarith [abs_sub_abs_le_abs_sub q.2 p.2]
  have hev' : η =ᶠ[𝓝 p] r.reframe r' 0 ξ := by
    filter_upwards [β.eventuallyEq_one] with q hq
    simp [hη, hq]
  rw [← triangleOperator_congr r' K hev']
  have e := hl' η hηmem p hp
  have e' := hl ξ hξ p hp
  have hg : (fun q => r'.frameInChart (r'.map p) q (η q)) =ᶠ[𝓝 p]
      fun q => r.frameInChart (r.map p) q (ξ q) := by
    filter_upwards [hev', hS] with q hq hqs
    rw [hq, ← hm p hps]
    exact hframe _ q hqs
  have hu' : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q)) =ᶠ[𝓝 p]
      fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q) := by
    filter_upwards [hS] with q hq
    rw [hm p hps, hm q hq]
  have hfr : r'.frame p (η p) = r.frame p (ξ p) := by
    rw [hev'.self_of_nhds, StripRep.reframe, sub_zero]
    exact DFunLike.congr_fun (hr'.2.1 p hps).1 _
  rw [hg.fderiv_eq, hu'.fderiv_eq, hfr, hm p hps, ← e'] at e
  have h3 := DFunLike.congr_fun (hr'.2.1 p hps).2 (triangleOperator r' K η p)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
  rw [← h3, e, StripRep.reframe, sub_zero]

end FarFloer.ContactIndependence

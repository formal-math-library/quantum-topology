/-
The rim of a surface after surgery along a band at the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Band
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The rim after surgery along a band

In the core the new rim consists of two edges, over which the length runs from one end of the
band to the other, and outside it is the old rim. Counting how often the middle of the band is
crossed is a map of the new surface to the circle, one turn on each edge and none outside the
core.

## Main results

* `Canon.SurgeryBand.crossing`
* `Canon.SurgeryBand.exists_edges`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open BandModel

/-- From zero at the first end to one at the second, constant near both. -/
def crossStep (x : ℝ) : ℝ := max 0 (min 1 (2 * x - 1 / 2))

theorem continuous_crossStep : Continuous crossStep := by
  unfold crossStep; fun_prop

theorem crossStep_zero : crossStep 0 = 0 := by norm_num [crossStep]

theorem crossStep_one : crossStep 1 = 1 := by norm_num [crossStep]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

namespace SurgeryBand

variable (B : SurgeryBand S)

/-- The point of the chart on the boundary with a length and a width. -/
def flat (x y : ℝ) : EuclideanHalfSpace 3 := ⟨!₂[0, x, y], by simp⟩

/-- The point of the boundary with a length and a width along the band. -/
def bottom (v : ℝ × ℝ) : M := B.chart.symm (flat v.1 v.2)

theorem flat_mem_target {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ^ 2 < 1) :
    flat x y ∈ B.chart.target :=
  B.target_eq.ge ⟨by
    constructor <;> simp [flat] <;> linarith [hx.1, hx.2, B.margin_pos],
    by simpa [flat, radiusSq] using hy⟩

theorem coord_bottom {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ^ 2 < 1) :
    B.coord (B.bottom (x, y)) = !₂[0, x, y] :=
  congrArg Subtype.val (B.chart.right_inv (B.flat_mem_target hx hy))

theorem bottom_mem_source {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ^ 2 < 1) :
    B.bottom (x, y) ∈ B.chart.source :=
  B.chart.map_target (B.flat_mem_target hx hy)

theorem mem_boundary_iff_coord {z : M} (hz : z ∈ B.chart.source) :
    z ∈ manifoldBoundary 3 M ↔ B.coord z 0 = 0 := by
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff B.chart hz,
    mem_manifoldBoundary_halfSpace_iff]
  rfl

theorem bottom_mem_boundary {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ^ 2 < 1) :
    B.bottom (x, y) ∈ manifoldBoundary 3 M := by
  rw [B.mem_boundary_iff_coord (B.bottom_mem_source hx hy), B.coord_bottom hx hy]
  simp

theorem continuousOn_bottom : ContinuousOn B.bottom {v | v.1 ∈ Icc (0 : ℝ) 1 ∧ v.2 ^ 2 < 1} :=
  B.chart.continuousOn_symm.comp
    (Continuous.continuousOn (Continuous.subtype_mk (by fun_prop) _))
    fun _ hv => B.flat_mem_target hv.1 hv.2

/-- A point of the boundary in the chart is given by its length and width. -/
theorem eq_bottom {z : M} (hz : z ∈ B.chart.source) (hb : z ∈ manifoldBoundary 3 M) :
    z = B.bottom (B.coord z 1, B.coord z 2) := by
  conv_lhs => rw [← B.chart.left_inv hz]
  refine congrArg B.chart.symm (Subtype.ext (PiLp.ext fun i => ?_))
  have h0 := (B.mem_boundary_iff_coord hz).1 hb
  fin_cases i <;> simp [flat, coord] at h0 ⊢
  exact h0

/-- The endpoints of the band are on the old surface. -/
theorem bottom_mem {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y ^ 2 < 1) : B.bottom (x, y) ∈ S := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
  refine B.mem_of_end _ (B.bottom_mem_source hx' hy) ?_
  show B.coord _ 1 = 0 ∨ B.coord _ 1 = 1
  simpa [B.coord_bottom hx' hy] using hx

/-- One turn on each edge, none outside the core. -/
def crossing [T2Space M] : C(B.surface, Circle) where
  toFun z :=
    open scoped Classical in
    if (z : M) ∈ B.chart.source then Circle.exp (2 * π * crossStep (B.coord z 1)) else 1
  continuous_toFun := by
    classical
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hs : (z : M) ∈ B.chart.source
    · refine ContinuousAt.congr
        (f := fun w : B.surface => Circle.exp (2 * π * crossStep (B.coord w 1))) ?_ ?_
      · have h2 : ContinuousAt (fun w : B.surface => B.coord w 1) z :=
          ((show Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 by fun_prop).continuousAt.comp
            (continuous_subtype_val.continuousAt.comp (B.chart.continuousAt hs))).comp
              continuous_subtype_val.continuousAt
        exact (show Continuous fun r : ℝ => Circle.exp (2 * π * crossStep r) by
          have := continuous_crossStep; fun_prop).continuousAt.comp h2
      · filter_upwards [continuous_subtype_val.continuousAt.eventually
          (B.chart.open_source.mem_nhds hs)] with w hw
        exact (if_pos hw).symm
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (B.isClosed_core.isOpen_compl.mem_nhds fun h => hs (B.core_subset h))] with w hw
      split_ifs with hws
      · have h01 := (B.mem_iff_of_source hws).1
          ((B.mem_surface_iff_of_notMem_core hw).1 w.2)
        rcases h01 with h | h <;>
          simp [h, crossStep_zero, crossStep_one]
      · rfl

theorem crossing_apply_of_source [T2Space M] {z : B.surface} (hz : (z : M) ∈ B.chart.source) :
    B.crossing z = Circle.exp (2 * π * crossStep (B.coord z 1)) := if_pos hz

theorem crossing_of_mem [T2Space M] {z : B.surface} (hz : (z : M) ∈ S) : B.crossing z = 1 := by
  by_cases hs : (z : M) ∈ B.chart.source
  · rw [B.crossing_apply_of_source hs]
    rcases (B.mem_iff_of_source hs).1 hz with h | h <;> simp [h, crossStep_zero, crossStep_one]
  · exact if_neg hs

/-- The edges: a width over each length, half squared at the ends, covering the new rim in the
core. -/
theorem exists_edges : ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 1) ∧ w 0 = √(1 / 2) ∧ w 1 = √(1 / 2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < w t ∧ (w t) ^ 2 ≤ 1 / 2 ∧
      ∀ y, (y = w t ∨ y = -w t) → B.bottom (t, y) ∈ B.surface ∩ B.core) ∧
    ∀ z ∈ manifoldBoundary 3 M, z ∈ B.surface → z ∈ B.core →
      ∃ t ∈ Icc (0 : ℝ) 1, z = B.bottom (t, w t) ∨ z = B.bottom (t, -w t) := by
  obtain ⟨R, hRc, hR, -⟩ := exists_radius B.margin_pos B.margin_lt
  have hend : ∀ t : ℝ, t = 0 ∨ t = 1 → R t = 1 / 2 := fun t ht => by
    have htm : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    refine le_antisymm (hR t htm).1.2 (le_of_not_gt fun hlt => (profile_pos hlt).ne' ?_)
    rw [(hR t htm).2]
    rcases ht with rfl | rfl
    exacts [crossLevel_zero B.margin_pos B.margin_lt, crossLevel_one B.margin_pos B.margin_lt]
  refine ⟨fun t => √(R t), hRc.sqrt, by simp only [hend 0 (.inl rfl)],
    by simp only [hend 1 (.inr rfl)],
    fun t ht => ?_, fun z hb hzF hzc => ?_⟩
  · have hpos := (hR t ht).1.1
    refine ⟨Real.sqrt_pos.2 hpos, by rw [Real.sq_sqrt hpos.le]; exact (hR t ht).1.2, fun y hy => ?_⟩
    have hy2 : y ^ 2 = R t := by
      rcases hy with rfl | rfl <;> simp [Real.sq_sqrt hpos.le]
    have hy1 : y ^ 2 < 1 := by rw [hy2]; linarith [(hR t ht).1.2]
    have hs := B.bottom_mem_source ht hy1
    have hc := B.coord_bottom ht hy1
    refine ⟨⟨.inr hs, ?_⟩, B.mem_core_iff.2 ⟨hs, ?_⟩⟩
    · rw [B.fn_of_source hs, fn_of_mem B.margin_pos (by simpa [hc] using ht), hc]
      simp [radiusSq, hy2, (hR t ht).2]
    · simp only [hc, radiusSq]
      simp [hy2]
      exact ⟨⟨by linarith [ht.1, B.margin_pos], by linarith [ht.2, B.margin_pos]⟩,
        by simpa using (hR t ht).1.2⟩
  · obtain ⟨hs, -, hr⟩ := B.mem_core_iff.1 hzc
    have h0 := (B.fn_of_source hs).symm.trans hzF.2
    have hm := mem_Icc_of_fn_eq_zero B.margin_pos B.margin_lt h0
    have hRe : R (B.coord z 1) = radiusSq (B.coord z) := by
      refine (strictAntiOn_profile.injOn (hR _ hm).1.2 hr ?_)
      rw [(hR _ hm).2]
      rw [fn_of_mem B.margin_pos hm, sub_eq_zero] at h0
      exact h0
    have hz0 := (B.mem_boundary_iff_coord hs).1 hb
    refine ⟨_, hm, ?_⟩
    have hsq : √(R (B.coord z 1)) = |B.coord z 2| := by
      rw [hRe, radiusSq, hz0]
      simp [Real.sqrt_sq_eq_abs]
    show z = B.bottom (_, √(R (B.coord z 1))) ∨ z = B.bottom (_, -√(R (B.coord z 1)))
    rw [hsq]
    rcases abs_choice (B.coord z 2) with h | h <;> rw [h]
    · exact .inl (B.eq_bottom hs hb)
    · exact .inr (by rw [neg_neg]; exact B.eq_bottom hs hb)

end SurgeryBand

end Canon

end

/-
The model of a Dehn filling along long slopes carries a complete metric pinched near `-1`.
-/
import Canon.Hyperbolic.PinchedFilling.Proofs.TubeWarp
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelDepth
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelParamAtlas
import Canon.Lemmas.Riemannian.ParamAtlas.Complete
import Canon.Riemannian.Witnesses

/-!
# The pinched metric on the model of a filling

Let `chart i` be charts of all the cusps of a complete hyperbolic structure, pairwise disjoint
and with compact complement, and let `J` be a set of cusps. The model of the filling of the cusps
in `J` is the core at height `2` with a solid torus attached along each torus of height `2`.

* `Hyperbolic.CompleteStructure.CuspChart.le_seamRadius`: a cusp chart whose slope has length at
  least `2π e^{ρ + 1}` has its seam at radius at least `ρ + 1` in the tube.
* `Hyperbolic.CompleteStructure.exists_forall_admits_model`: for every `ε > 0` there is a length
  `L₀` such that the model carries a complete Riemannian metric with all sectional curvatures in
  `[-1 - ε, -1 + ε]` as soon as the slopes of the cusps in `J` have length at least `L₀`.

The metric is the one of the atlas `FillingData.paramAtlas`: hyperbolic on the thick part and
near the cores of the solid tori, and on the tube of each filled cusp the warped metric
`dr² + (c F(r))² dx² + (c H(r))² dy²` that joins a hyperbolic tube to the cusp. It is complete
because the sum of the depths of the cusps that stay open is a proper function whose differential
has norm at most `1`.
-/

open Metric Set Topology Riemannian

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

universe u

/-- A cusp chart whose slope has length at least `2π e^{ρ + 1}` has its seam at radius at least
`ρ + 1` in the tube. -/
theorem CuspChart.le_seamRadius {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (C : S.CuspChart) {ρ : ℝ} (h : 2 * Real.pi * Real.exp (ρ + 1) ≤ ‖C.w‖) :
    ρ + 1 ≤ C.seamRadius := by
  have hpi := Real.pi_pos
  have hw : 0 < ‖C.w‖ := C.norm_w_pos
  have h2 : Real.exp (ρ + 1) ≤ ‖C.w‖ / Real.pi / 2 := by
    rw [le_div_iff₀ two_pos, le_div_iff₀ hpi]
    linarith
  have h3 : ρ + 1 ≤ Real.log (‖C.w‖ / Real.pi / 2) :=
    (Real.le_log_iff_exp_le (by positivity)).2 h2
  have h4 : Real.log (‖C.w‖ / Real.pi / 2) = C.seamRadius := by
    rw [Real.log_div (by positivity) two_ne_zero]
    rfl
  linarith

/-- **The model of a filling along long slopes is pinched.** For every `ε > 0` there is a length
`L₀` such that, for pairwise disjoint charts of all the cusps of a complete hyperbolic structure
with compact complement, the model of the filling of any set `J` of cusps whose slopes have
length at least `L₀` carries a complete Riemannian metric with all sectional curvatures in
`[-1 - ε, -1 + ε]`. -/
theorem exists_forall_admits_model {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ {X : Type u} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
      (chart : Fin k → S.CuspChart)
      (hdisj : Pairwise (Function.onFun Disjoint fun i => range (chart i).E))
      (_ : ∀ t : ℝ, 1 ≤ t →
        IsCompact {x : X | ∀ i, x ∉ (chart i).E '' {q | t < (q.2.2 : ℝ)}})
      (J : Set (Fin k)) (_ : ∀ i ∈ J, L₀ ≤ ‖(chart i).w‖),
      AdmitsCompleteMetricWithCurvatureIn 3 (FillingData.ofCharts chart hdisj J).Model
        (Set.Icc (-1 - ε) (-1 + ε)) := by
  obtain ⟨ρ, hρ, hcurv⟩ := Riemannian.exists_sectionalCurvature_tube_mem hε
  refine ⟨2 * Real.pi * Real.exp (ρ + 1), fun {X} _ S k chart hdisj hcpt J hL => ?_⟩
  classical
  have hR : ∀ i : J, ρ + 1 ≤ ((FillingData.ofCharts chart hdisj J).chart i).seamRadius :=
    fun i => (chart i).le_seamRadius (hL i i.2)
  -- the cusps that stay open
  let C : {j : Fin k // j ∉ J} → S.CuspChart := fun j => chart j
  have hC : ∀ j ∈ (Finset.univ : Finset {j : Fin k // j ∉ J}), ∀ i : J,
      Disjoint (range (C j).E) (range ((FillingData.ofCharts chart hdisj J).chart i).E) :=
    fun j _ i => hdisj fun e => j.2 (e ▸ i.2)
  have hpair : ((Finset.univ : Finset {j : Fin k // j ∉ J}) :
      Set {j : Fin k // j ∉ J}).PairwiseDisjoint fun j => range (C j).E :=
    fun i _ j _ hij => hdisj fun e => hij (Subtype.ext e)
  have hcpt' : ∀ a : ℝ, 1 ≤ a → IsCompact {x : X |
      (∀ i : J, x ∉ ((FillingData.ofCharts chart hdisj J).chart i).E '' {q | a < (q.2.2 : ℝ)}) ∧
        ∀ j, x ∉ (C j).E '' {q | a < (q.2.2 : ℝ)}} := by
    intro a ha
    convert hcpt a ha using 1
    ext x
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ J
      · exact h1 ⟨i, hi⟩
      · exact h2 ⟨i, hi⟩
    · intro h
      exact ⟨fun i => h i, fun j => h j⟩
  have : T2Space (FillingData.ofCharts chart hdisj J).Model :=
    (FillingData.ofCharts chart hdisj J).t2Space_model
  have hcount : Countable ((FillingData.ofCharts chart hdisj J).paramAtlas hρ hR).ι :=
    (inferInstance : Countable (Unit ⊕ (J ⊕ J)))
  refine ((FillingData.ofCharts chart hdisj J).paramAtlas hρ hR).admits ?_
    ((FillingData.ofCharts chart hdisj J).modelDepth Finset.univ C hC)
    (fun a => FillingData.contDiffOn_modelDepth_atlasParam hC ρ a)
    (fun a y hy v => FillingData.abs_fderiv_modelDepth_atlasParam_le hC hpair ρ a hy v)
    (fun c => FillingData.isCompact_setOf_modelDepth_le_of_isCompact hC
      (fun j => Finset.mem_univ j) hcpt' c)
  rintro (u | i | i) y hy v w hvw
  · exact (Warped.sectionalCurvature_exp y hvw).symm ▸ ⟨by linarith, by linarith⟩
  · exact hcurv ρ le_rfl _ ((FillingData.ofCharts chart hdisj J).chart i).scale_pos.ne' y hy.1
      v w hvw
  · exact (Warped.sectionalCurvature_exp y hvw).symm ▸ ⟨by linarith, by linarith⟩

end CompleteStructure

end Hyperbolic

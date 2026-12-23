/-
Closed forms near a point of a normal crossings divisor.
-/
import Canon.Lemmas.DeligneWeight.Forms.Complex
import Canon.Lemmas.DeligneWeight.Log.Manifold
import Canon.Lemmas.DeligneWeight.Polydisc.Germ

/-!
# Forms near a point of a normal crossings divisor

In a crossing chart, a smooth form off the coordinate hyperplanes near a point of `ℂ^d` gives a form
on the complement of a normal crossings divisor.  So near each point a closed form on the complement
is the exterior derivative of a smooth one, up to a logarithmic form with constant coefficients.

## Main results

* `FurtherNotions.DeligneWeight.IsCrossingChart.exists_openForms`: extension of forms from a chart.
* `FurtherNotions.DeligneWeight.IsCrossingChart.exists_eq_constLogForm_add`: closed forms near a point.
-/

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {x : M}
  {e : OpenPartialHomeomorph M (Fin d → ℂ)} {T : Finset (Fin d)} (he : IsCrossingChart D e T)

include he

/-- The points off the coordinate hyperplanes do not belong to the divisor. -/
theorem IsCrossingChart.symm_notMem {z : Fin d → ℂ} (hz : z ∈ e.target) (h : ∀ i ∈ T, z i ≠ 0) :
    e.symm z ∉ D := fun hzD => by
  obtain ⟨i, hi, hi0⟩ := (he.mem_iff _ (e.map_target hz)).1 hzD
  exact h i hi (by rwa [e.right_inv hz] at hi0)

/-- A property of the points off the divisor near a point, in a crossing chart. -/
theorem IsCrossingChart.eventually_iff (hx : x ∈ e.source) {p : (Fin d → ℂ) → Prop} :
    (∀ᶠ y in 𝓝 x, y ∉ D → p (e y)) ↔ ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → p z := by
  refine Iff.trans (eventually_congr ?_) (e.eventually_nhds _ hx).symm
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  rw [he.mem_iff y hy]
  push Not
  rfl

/-- Forms that agree near a point off the divisor, in a crossing chart. -/
theorem IsCrossingChart.eventually_eq_ofChart_iff (hx : x ∈ e.source)
    {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ}
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ} :
    (∀ᶠ y in 𝓝 x, y ∉ D → η y = ofChart e f y) ↔
      ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → inChart e η z = f z := by
  rw [← he.eventually_iff hx]
  refine eventually_congr ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  refine imp_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← he.inChart_ofChart (e.map_source hy) f]
    have : η (e.symm (e y)) = ofChart e f (e.symm (e y)) := by rwa [e.left_inv hy]
    exact congrArg (fun η => ContinuousAlternatingMap.compContinuousLinearMap η _) this
  · rw [← he.ofChart_inChart hy η]
    exact congrArg (fun η => ContinuousAlternatingMap.compContinuousLinearMap η _) h

variable [IsManifold (𝓡 (2 * d)) ∞ M] [T2Space M] {hD : IsNormalCrossings d D}

/-- **Extension from a chart**: a form on `ℂ^d` that is smooth off the hyperplanes near the point
with the coordinates of `x` is, near `x`, a form on the complement of the divisor. -/
theorem IsCrossingChart.exists_openForms (hD : IsNormalCrossings d D) (hx : x ∈ e.source)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (hf : ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → ContDiffAt ℝ ∞ f z) :
    ∃ α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k,
      ∀ᶠ y in 𝓝 x, y ∉ D → α.1 k y = ofChart e f y := by
  classical
  obtain ⟨N', hN', -, h⟩ := openForms.exists_eq (I := 𝓡 (2 * d)) hD.compl
    (Filter.inter_mem (e.open_source.mem_nhds hx) ((he.eventually_iff hx).2 hf))
  obtain ⟨α, hα, hα0⟩ := h (Function.update 0 k (ofChart e f)) fun l y hy hyD => by
    rcases eq_or_ne l k with rfl | hl
    · rw [Function.update_self]
      exact he.isSmoothFormAt_ofChart hy.1 (hy.2 hyD)
    · rw [Function.update_of_ne hl]
      exact .zero
  refine ⟨α, fun l hl => hα0 l (Function.update_of_ne (by simpa using hl) _ _), ?_⟩
  filter_upwards [hN'] with y hy hyD
  rw [hα k y hy hyD, Function.update_self]

omit [T2Space M] in
/-- A form on the complement of the divisor in a crossing chart, and its exterior derivative. -/
theorem IsCrossingChart.contDiffAt_inChart_openForms (α : openForms (𝓡 (2 * d)) hD.compl)
    {z : Fin d → ℂ} (hz : z ∈ e.target) (h : ∀ i ∈ T, z i ≠ 0) (k : ℕ) :
    ContDiffAt ℝ ∞ (inChart e (α.1 k)) z ∧
      extDeriv (inChart e (α.1 k)) z = inChart e ((openForms.deriv hD.compl α).1 (k + 1)) z := by
  have h1 := (α.2 k (e.symm z)).1 (he.symm_notMem hz h)
  refine ⟨he.contDiffAt_inChart hz h1, (he.extDeriv_inChart hz h1).trans ?_⟩
  exact congrArg (fun η => ContinuousAlternatingMap.compContinuousLinearMap η _)
    (openForms.deriv_apply α (he.symm_notMem hz h)).symm

omit [T2Space M] in
/-- The exterior derivative of a form that near a point is given in a crossing chart. -/
theorem IsCrossingChart.eventually_deriv_eq (hx : x ∈ e.source)
    {α : openForms (𝓡 (2 * d)) hD.compl} {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : ∀ᶠ y in 𝓝 x, y ∉ D → α.1 k y = ofChart e f y) :
    ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) →
      inChart e ((openForms.deriv hD.compl α).1 (k + 1)) z = extDeriv f z := by
  filter_upwards [((he.eventually_eq_ofChart_iff hx).1 h).eventually_nhds,
    e.open_target.mem_nhds (e.map_source hx)] with z hz hzt h0
  rw [← (he.contDiffAt_inChart_openForms α hzt h0 k).2]
  refine EventuallyEq.extDeriv_eq ?_
  filter_upwards [hz, eventually_ne_zero h0] with w hw hw0
  exact hw hw0

omit [T2Space M] in
/-- A form on the complement of the divisor vanishes near a point if it does so in a crossing
chart. -/
theorem IsCrossingChart.mem_vanishing_iff (hx : x ∈ e.source) {α : openForms (𝓡 (2 * d)) hD.compl}
    (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k) :
    α ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x} ↔
      ∀ᶠ z in 𝓝 (e x), (∀ i ∈ T, z i ≠ 0) → inChart e (α.1 k) z = 0 := by
  refine Iff.trans ⟨fun h => ?_, fun h l y hy => ?_⟩
    (he.eventually_eq_ofChart_iff hx (η := α.1 k) (f := 0))
  · exact (h k x rfl).mono fun y hy _ => hy
  · obtain rfl : y = x := hy
    by_cases hl : l = k
    · subst hl
      filter_upwards [h] with z hz
      by_cases hzD : z ∈ D
      · exact (α.2 l z).2 fun h => h hzD
      · exact hz hzD
    · exact Eventually.of_forall fun z => congrFun (hα l (by exact_mod_cast hl)) z

/-- **Closed forms near a point of a normal crossings divisor**: up to the exterior derivative of a
smooth form, a closed form of positive degree on the complement of the divisor is near `x` a
logarithmic form with constant coefficients. -/
theorem IsCrossingChart.exists_eq_constLogForm_add (hx : x ∈ e.source)
    {α : openForms (𝓡 (2 * d)) hD.compl} (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (k + 1))
    (hdα : openForms.deriv hD.compl α ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x}) :
    ∃ f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ,
      f.compContinuousLinearMap (coordinates (T.filter fun i => e x i = 0)) = f ∧
      ∃ c ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (k + 1),
        (∀ᶠ y in 𝓝 x, y ∉ D → c.1 (k + 1) y = ofChart e (constLogForm T f) y) ∧
        ∃ u ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl k,
          α - (c + openForms.deriv hD.compl u) ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x} := by
  have h0 := (he.mem_vanishing_iff hx (k := k + 1 + 1) (openForms.deriv_mem_ofDegree hα)).1 hdα
  obtain ⟨f, hf, η, h⟩ := exists_eventually_eq_constLogForm_add T (x := e x)
    (β := inChart e (α.1 (k + 1))) (by
      filter_upwards [h0, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt h0
      have h1 := he.contDiffAt_inChart_openForms α hzt h0 (k + 1)
      exact ⟨h1.1, h1.2.trans (hz h0)⟩)
  obtain ⟨c, hc, hcf⟩ := he.exists_openForms hD hx (f := constLogForm T f) <|
    Eventually.of_forall fun z hz => (contDiffOn_constLogForm (x := z) (r := 1) f).contDiffAt
      (isOpen_puncturedPolydisc.mem_nhds ⟨Metric.mem_ball_self one_pos, hz⟩)
  obtain ⟨u, hu, huη⟩ := he.exists_openForms hD hx (f := η) (h.mono fun z hz h0 => (hz h0).1)
  refine ⟨f, hf, c, by exact_mod_cast hc, hcf, u, hu, ?_⟩
  have hsub : α - (c + openForms.deriv hD.compl u) ∈
      openForms.ofDegree (𝓡 (2 * d)) hD.compl (k + 1 : ℕ) := by
    push_cast at hc ⊢
    exact sub_mem hα (add_mem hc (openForms.deriv_mem_ofDegree hu))
  rw [he.mem_vanishing_iff hx hsub]
  filter_upwards [h, (he.eventually_eq_ofChart_iff hx).1 hcf, he.eventually_deriv_eq hx huη,
    e.open_target.mem_nhds (e.map_source hx)] with z hz hcz huz hzt h0
  have h1 : inChart e ((α - (c + openForms.deriv hD.compl u)).1 (k + 1)) z =
    inChart e (α.1 (k + 1)) z - (inChart e (c.1 (k + 1)) z +
      inChart e ((openForms.deriv hD.compl u).1 (k + 1)) z) := rfl
  rw [h1, (hz h0).2, hcz h0, huz h0, sub_self]

omit [T2Space M] in
/-- A closed form of degree zero on the complement of the divisor is constant near `x`. -/
theorem IsCrossingChart.exists_eq_constLogForm (hx : x ∈ e.source)
    {α : openForms (𝓡 (2 * d)) hD.compl} (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl 0)
    (hdα : openForms.deriv hD.compl α ∈ openForms.vanishing (𝓡 (2 * d)) hD.compl {x}) :
    ∃ f : (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ,
      ∀ᶠ y in 𝓝 x, y ∉ D → α.1 0 y = ofChart e (constLogForm T f) y := by
  have h0 := (he.mem_vanishing_iff hx (k := 0 + 1) (openForms.deriv_mem_ofDegree hα)).1 hdα
  simp only [he.eventually_eq_ofChart_iff hx]
  refine exists_eventually_eq_const T ?_
  filter_upwards [h0, e.open_target.mem_nhds (e.map_source hx)] with z hz hzt h0
  have h1 := he.contDiffAt_inChart_openForms α hzt h0 0
  exact ⟨h1.1, h1.2.trans (hz h0)⟩

end FurtherNotions.DeligneWeight

/-
Curves of plane diagrams that cross the boundary of a subset of the plane transversally.
-/
import Canon.Lemmas.Diagram.PlaneDisc
import Canon.Lemmas.Diagram.WitnessBigon
import Canon.Lemmas.Diagram.WitnessTriangle
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Transversal crossings of the boundary of a subset of the plane

The boundary of a subset `Δ` of the plane crosses a curve `γ` transversally at the parameter `u`
when near `γ u` the set `Δ` is the set where a continuously differentiable function `f` is at most
zero, and the derivative of `f ∘ γ` at `u` is not zero.  The condition is written out in the
statements of this file, which does not depend on the definitions that use it.

## Main results

* `Diagram.fderiv_apply_eq_zero_of_line_notMem`: the derivative of a local equation of `Δ` at a
  point of `Δ` vanishes in every direction whose line meets `Δ` near the point only at the point.
* `Diagram.frequently_mem_of_transversal`, `Diagram.frequently_notMem_of_transversal`: a curve
  that crosses the boundary of `Δ` transversally is inside `Δ` and outside `Δ` at parameters
  arbitrarily near the crossing.
* `Diagram.PlaneDiagram.transversal_of_eventually_iff_closedBall`,
  `Diagram.PlaneDiagram.inner_ne_zero_of_transversal_closedBall`: the boundary of a set that
  agrees with a round disc near a diagram crosses the diagram transversally if the tangent vectors
  of the diagram on the boundary circle are not orthogonal to the radius; and conversely for the
  round disc itself.
* `Diagram.PlaneDiagram.deriv_eq_of_transversal`, `Diagram.PlaneDiagram.transversal_of_eq_off`: a
  second diagram that agrees with the first outside the interior of a set has the same tangent
  vectors where the boundary crosses the first transversally, and the boundary crosses it
  transversally too.
* `Diagram.Witness.kinkDiagram_transversal_closedBall`, `bigonDiagram_transversal_closedBall`,
  `triDiagram_transversal_closedBall`: the boundary circles of the discs of the three examples of
  moves cross the diagrams of the examples transversally; `kinkDiagram_transversal_cutDisc`,
  `kinkDiagram_transversal_union`: so do the boundaries of the cut disc and of the disc with a far
  point added.
* `Diagram.Witness.cornerDisc`: the round disc of the kink example cut by the line through the two
  points where its boundary circle meets the round circle; it is a closed disc that contains the
  same points of the kinked circles as the round disc, but its boundary has a corner on the
  kinked circles and does not cross them transversally
  (`deriv_kinkDiagram_cornerDisc_eq_zero`).
-/

open Set Filter Topology

noncomputable section

namespace Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two sets that agree near a point have this point on their boundary together. -/
theorem mem_frontier_congr {X : Type*} [TopologicalSpace X] {s t : Set X} {p : X}
    (h : ∀ᶠ x in 𝓝 p, x ∈ s ↔ x ∈ t) : p ∈ frontier s ↔ p ∈ frontier t := by
  rw [frontier, frontier, Set.mem_sdiff, Set.mem_sdiff, mem_closure_iff_frequently,
    mem_closure_iff_frequently, mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  exact and_congr (frequently_congr h) (not_congr (eventually_congr h))

/-- Two curves that are differentiable at a parameter, have the same point there and agree at
parameters arbitrarily near it have the same tangent vector there. -/
theorem deriv_eq_of_frequently_eq {γ₁ γ₂ : ℝ → E} {u : ℝ} (h₁ : DifferentiableAt ℝ γ₁ u)
    (h₂ : DifferentiableAt ℝ γ₂ u) (hu : γ₁ u = γ₂ u) (h : ∃ᶠ v in 𝓝[≠] u, γ₁ v = γ₂ v) :
    deriv γ₁ u = deriv γ₂ u := by
  refine tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope.1 h₁.hasDerivAt)
    (hasDerivAt_iff_tendsto_slope.1 h₂.hasDerivAt) (h.mono fun v hv => ?_)
  simp only [slope, vsub_eq_sub, hv, hu]

/-- Let `Δ` be, near its point `p`, the set where a function `f` that is differentiable at `p` is
at most zero.  If the line through `p` in the direction `w` meets `Δ` near `p` only at `p`, then
the derivative of `f` at `p` in the direction `w` is zero. -/
theorem fderiv_apply_eq_zero_of_line_notMem {Δ : Set E} {f : E → ℝ} {p w : E}
    (hf : DifferentiableAt ℝ f p) (hΔ : ∀ᶠ x in 𝓝 p, x ∈ Δ ↔ f x ≤ 0) (hp : p ∈ Δ)
    (hw : ∀ᶠ t in 𝓝[≠] (0 : ℝ), p + t • w ∉ Δ) : fderiv ℝ f p w = 0 := by
  have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hcont : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
    have := hline.continuousAt.tendsto
    simpa using this
  have hg : HasDerivAt (fun t : ℝ => f (p + t • w)) (fderiv ℝ f p w) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • w) := by simpa using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  have hp0 : f p ≤ 0 := (hΔ.self_of_nhds).1 hp
  have hmin : IsLocalMin (fun t : ℝ => f (p + t • w)) 0 := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (p + (0 : ℝ) • w) ≤ f (p + t • w) := by
      filter_upwards [hw, (hcont.mono_left nhdsWithin_le_nhds).eventually hΔ] with t ht ht'
      have : ¬ f (p + t • w) ≤ 0 := fun h => ht (ht'.2 h)
      simp only [zero_smul, add_zero]
      linarith
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), f (p + (0 : ℝ) • w) ≤ f (p + t • w) := by
      rw [← nhdsNE_sup_pure (0 : ℝ), eventually_sup]
      exact ⟨h1, by simp⟩
    exact h2
  exact hmin.hasDerivAt_eq_zero hg

/-- A local equation of `Δ` is zero at the points of the boundary of `Δ`: if near `p` the set `Δ`
is the set where a continuous function `f` is at most zero, and `p` is on the boundary of `Δ`, then
`f p = 0`, and `p` is a point of `Δ`. -/
theorem eq_zero_of_mem_frontier {X : Type*} [TopologicalSpace X] {Δ : Set X} {p : X} {f : X → ℝ}
    (hf : Continuous f) (hΔ : ∀ᶠ x in 𝓝 p, x ∈ Δ ↔ f x ≤ 0) (hp : p ∈ frontier Δ) :
    f p = 0 ∧ p ∈ Δ := by
  have h1 : f p ≤ 0 := by
    by_contra hlt
    refine absurd (mem_closure_iff_frequently.1 hp.1) ?_
    rw [not_frequently]
    filter_upwards [hΔ, hf.continuousAt.eventually (lt_mem_nhds (not_le.1 hlt))] with x hx hx'
    exact fun hm => absurd (hx.1 hm) (not_le.2 hx')
  refine ⟨le_antisymm h1 (not_lt.1 fun hlt => hp.2 ?_), (hΔ.self_of_nhds).2 h1⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hΔ, hf.continuousAt.eventually (gt_mem_nhds hlt)] with x hx hx'
  exact hx.2 hx'.le

/-- A curve that crosses the boundary of `Δ` transversally at the parameter `u` is outside `Δ` at
parameters arbitrarily near `u`.  Here `γ u` is a point of the boundary of `Δ`, and near `γ u` the
set `Δ` is the set where a continuous function `f` is at most zero, the derivative of `f ∘ γ` at
`u` being non-zero. -/
theorem frequently_notMem_of_transversal {X : Type*} [TopologicalSpace X] {Δ : Set X} {γ : ℝ → X}
    {u : ℝ} {f : X → ℝ} (hγ : ContinuousAt γ u) (hf : Continuous f)
    (hΔ : ∀ᶠ x in 𝓝 (γ u), x ∈ Δ ↔ f x ≤ 0) (hu : γ u ∈ frontier Δ)
    (hd : deriv (fun v => f (γ v)) u ≠ 0) : ∃ᶠ v in 𝓝[≠] u, γ v ∉ Δ := by
  have h0 : f (γ u) = 0 := (eq_zero_of_mem_frontier hf hΔ hu).1
  have hev : ∀ᶠ v in 𝓝 u, γ v ∈ Δ ↔ f (γ v) ≤ 0 := hγ.eventually hΔ
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun v => f (γ v)) hneg h0
    have h1 : ∀ᶠ v in 𝓝[<] u, γ v ∉ Δ := by
      filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with v hv hv' hlt
      rw [sign_pos (sub_pos.2 hlt)] at hv
      exact fun hm => absurd (hv'.1 hm) (not_le.2 (sign_eq_one_iff.1 hv))
    exact h1.frequently.filter_mono (nhdsLT_le_nhdsNE u)
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun v => f (γ v)) hpos h0
    have h1 : ∀ᶠ v in 𝓝[>] u, γ v ∉ Δ := by
      filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with v hv hv' hlt
      rw [sign_pos (sub_pos.2 hlt)] at hv
      exact fun hm => absurd (hv'.1 hm) (not_le.2 (sign_eq_one_iff.1 hv))
    exact h1.frequently.filter_mono (nhdsGT_le_nhdsNE u)

/-- A curve that crosses the boundary of `Δ` transversally at the parameter `u` is in `Δ` at
parameters arbitrarily near `u`, under the assumptions of `frequently_notMem_of_transversal`. -/
theorem frequently_mem_of_transversal {X : Type*} [TopologicalSpace X] {Δ : Set X} {γ : ℝ → X}
    {u : ℝ} {f : X → ℝ} (hγ : ContinuousAt γ u) (hf : Continuous f)
    (hΔ : ∀ᶠ x in 𝓝 (γ u), x ∈ Δ ↔ f x ≤ 0) (hu : γ u ∈ frontier Δ)
    (hd : deriv (fun v => f (γ v)) u ≠ 0) : ∃ᶠ v in 𝓝[≠] u, γ v ∈ Δ := by
  have h0 : f (γ u) = 0 := (eq_zero_of_mem_frontier hf hΔ hu).1
  have hev : ∀ᶠ v in 𝓝 u, γ v ∈ Δ ↔ f (γ v) ≤ 0 := hγ.eventually hΔ
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun v => f (γ v)) hneg h0
    have h1 : ∀ᶠ v in 𝓝[>] u, γ v ∈ Δ := by
      filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with v hv hv' hlt
      rw [sign_neg (sub_neg.2 hlt)] at hv
      exact hv'.2 (sign_eq_neg_one_iff.1 hv).le
    exact h1.frequently.filter_mono (nhdsGT_le_nhdsNE u)
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun v => f (γ v)) hpos h0
    have h1 : ∀ᶠ v in 𝓝[<] u, γ v ∈ Δ := by
      filter_upwards [hs.filter_mono nhdsWithin_le_nhds, hev.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with v hv hv' hlt
      rw [sign_neg (sub_neg.2 hlt)] at hv
      exact hv'.2 (sign_eq_neg_one_iff.1 hv).le
    exact h1.frequently.filter_mono (nhdsLT_le_nhdsNE u)

namespace PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n} {Δ : Set (EuclideanSpace ℝ (Fin 2))}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The curves of a diagram are differentiable. -/
theorem differentiableAt (D : PlaneDiagram n) (j : Fin n) (u : ℝ) : DifferentiableAt ℝ (D j) u :=
  ((D.contDiff j).differentiable (by simp)).differentiableAt

/-- The derivative of a function on the plane along a curve of a diagram. -/
theorem deriv_comp_apply (D : PlaneDiagram n) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (j : Fin n)
    (u : ℝ) (hf : DifferentiableAt ℝ f (D j u)) :
    deriv (fun v => f (D j v)) u = fderiv ℝ f (D j u) (deriv (D j) u) :=
  fderiv_comp_deriv (l := f) (f := D j) u hf (D.differentiableAt j u)

/-- The derivative along a curve of a diagram of the squared distance to a point. -/
theorem hasDerivAt_norm_sub_sq (D : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (j : Fin n) (u : ℝ) :
    HasDerivAt (fun v => ‖D j v - c‖ ^ 2 - r ^ 2) (2 * inner ℝ (D j u - c) (deriv (D j) u)) u :=
  (((D.differentiableAt j u).hasDerivAt.sub_const c).norm_sq).sub_const (r ^ 2)

/-- A closed round disc is the set where the squared distance to the centre minus the squared
radius is at most zero. -/
theorem mem_closedBall_iff_norm_sq_sub_le (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.closedBall c r ↔ ‖x - c‖ ^ 2 - r ^ 2 ≤ 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_nonpos]
  exact ⟨fun h => pow_le_pow_left₀ (norm_nonneg _) h 2, fun h => le_of_sq_le_sq h hr⟩

/-- **A set that is a round disc near the diagram.**  Let `Δ` agree with a round disc of positive
radius near every point where the diagram `D` meets the boundary of `Δ`.  If the tangent vectors
of `D` on the boundary circle are not orthogonal to the radius, the boundary of `Δ` crosses `D`
transversally: at every point where `D` meets it, `Δ` has a continuously differentiable local
equation whose derivative along `D` is not zero. -/
theorem transversal_of_eventually_iff_closedBall (hr : 0 < r)
    (hΔ : ∀ j u, D j u ∈ frontier Δ → ∀ᶠ x in 𝓝 (D j u), x ∈ Δ ↔ x ∈ Metric.closedBall c r)
    (h : ∀ j u, D j u ∈ Metric.sphere c r → inner ℝ (D j u - c) (deriv (D j) u) ≠ 0) :
    ∀ j u, D j u ∈ frontier Δ → ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
      (∀ᶠ x in 𝓝 (D j u), x ∈ Δ ↔ f x ≤ 0) ∧ deriv (fun v => f (D j v)) u ≠ 0 := by
  intro j u hu
  have hs : D j u ∈ Metric.sphere c r := by
    rw [← frontier_closedBall c hr.ne']
    exact (mem_frontier_congr (hΔ j u hu)).1 hu
  refine ⟨fun x => ‖x - c‖ ^ 2 - r ^ 2, ?_, ?_, ?_⟩
  · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  · filter_upwards [hΔ j u hu] with x hx
    exact hx.trans (mem_closedBall_iff_norm_sq_sub_le hr.le x)
  · rw [(D.hasDerivAt_norm_sub_sq c r j u).deriv]
    exact mul_ne_zero two_ne_zero (h j u hs)

/-- **Transversality to a round disc means that no tangent vector is tangent to the circle.**  If
the boundary circle of a round disc of positive radius crosses the diagram `D` transversally, then
wherever `D` meets the circle its tangent vector is not orthogonal to the radius. -/
theorem inner_ne_zero_of_transversal_closedBall (hr : 0 < r)
    (h : ∀ j u, D j u ∈ frontier (Metric.closedBall c r) →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (D j u), x ∈ Metric.closedBall c r ↔ f x ≤ 0) ∧
        deriv (fun v => f (D j v)) u ≠ 0) :
    ∀ j u, D j u ∈ Metric.sphere c r → inner ℝ (D j u - c) (deriv (D j) u) ≠ 0 := by
  intro j u hu hin
  obtain ⟨f, hf, hfΔ, hd⟩ := h j u (by rwa [frontier_closedBall c hr.ne'])
  have hdf : DifferentiableAt ℝ f (D j u) := (hf.differentiable (by simp)).differentiableAt
  apply hd
  rw [D.deriv_comp_apply j u hdf]
  refine fderiv_apply_eq_zero_of_line_notMem hdf hfΔ (Metric.sphere_subset_closedBall hu) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mem_closedBall_iff_norm_sq_sub_le hr.le, not_le, sub_pos, add_sub_right_comm,
    norm_add_sq_real, inner_smul_right, hin, norm_smul, mul_pow, mem_sphere_iff_norm.1 hu]
  have h1 : 0 < ‖deriv (D j) u‖ ^ 2 := pow_pos (norm_pos_iff.2 (D.deriv_ne_zero j u)) 2
  have h2 : 0 < ‖t‖ ^ 2 := pow_pos (norm_pos_iff.2 ht) 2
  nlinarith [mul_pos h2 h1]

/-- **A diagram that agrees with `D` inside a round disc leaves the disc in the same direction.**
Where the diagram `D` meets the boundary circle of a round disc of positive radius with a tangent
vector that is not orthogonal to the radius, a diagram that has the same points as `D` wherever
`D` is in the closed disc has the same tangent vector. -/
theorem deriv_eq_of_eq_on_closedBall (hr : 0 < r) {j : Fin n} {u : ℝ}
    (hu : D j u ∈ Metric.sphere c r) (hin : inner ℝ (D j u - c) (deriv (D j) u) ≠ 0)
    (heq : ∀ v, D j v ∈ Metric.closedBall c r → D' j v = D j v) :
    deriv (D' j) u = deriv (D j) u := by
  refine deriv_eq_of_frequently_eq (D'.differentiableAt j u) (D.differentiableAt j u)
    (heq u (Metric.sphere_subset_closedBall hu)) ?_
  refine (frequently_mem_of_transversal (f := fun x => ‖x - c‖ ^ 2 - r ^ 2)
    (D.differentiableAt j u).continuousAt ?_
    (Eventually.of_forall (mem_closedBall_iff_norm_sq_sub_le hr.le)) ?_ ?_).mono heq
  · exact ((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const
  · rwa [frontier_closedBall c hr.ne']
  · rw [(D.hasDerivAt_norm_sub_sq c r j u).deriv]
    exact mul_ne_zero two_ne_zero hin

/-- **Where the boundary crosses one diagram transversally, a second diagram that agrees with the
first outside the set has the same tangent vector.** -/
theorem deriv_eq_of_transversal {j : Fin n} {u : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) (hΔ : ∀ᶠ x in 𝓝 (D j u), x ∈ Δ ↔ f x ≤ 0) (hu : D j u ∈ frontier Δ)
    (hd : deriv (fun v => f (D j v)) u ≠ 0) (heq : ∀ v, D j v ∉ interior Δ → D' j v = D j v) :
    deriv (D' j) u = deriv (D j) u := by
  refine deriv_eq_of_frequently_eq (D'.differentiableAt j u) (D.differentiableAt j u)
    (heq u hu.2) ?_
  exact (frequently_notMem_of_transversal (D.differentiableAt j u).continuousAt hf hΔ hu hd).mono
    fun v hv => heq v fun hi => hv (interior_subset hi)

/-- **The boundary crosses two diagrams that agree outside the set transversally together.**  If
the boundary of `Δ` crosses the diagram `D` transversally, and the diagram `D'` has the same points
as `D` wherever `D` is outside the interior of `Δ`, and is in the interior of `Δ` wherever `D` is,
then the boundary of `Δ` crosses `D'` transversally. -/
theorem transversal_of_eq_off
    (h : ∀ j u, D j u ∈ frontier Δ → ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
      (∀ᶠ x in 𝓝 (D j u), x ∈ Δ ↔ f x ≤ 0) ∧ deriv (fun v => f (D j v)) u ≠ 0)
    (heq : ∀ j u, D j u ∉ interior Δ → D' j u = D j u)
    (hint : ∀ j u, D j u ∈ interior Δ → D' j u ∈ interior Δ) :
    ∀ j u, D' j u ∈ frontier Δ → ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
      (∀ᶠ x in 𝓝 (D' j u), x ∈ Δ ↔ f x ≤ 0) ∧ deriv (fun v => f (D' j v)) u ≠ 0 := by
  intro j u hu
  have hni : D j u ∉ interior Δ := fun hi => hu.2 (hint j u hi)
  have e : D' j u = D j u := heq j u hni
  rw [e] at hu ⊢
  obtain ⟨f, hf, hfΔ, hd⟩ := h j u hu
  refine ⟨f, hf, hfΔ, ?_⟩
  have hdf : DifferentiableAt ℝ f (D j u) := (hf.differentiable (by simp)).differentiableAt
  rw [D.deriv_comp_apply j u hdf] at hd
  rw [D'.deriv_comp_apply j u (e ▸ hdf), e,
    deriv_eq_of_transversal hf.continuous hfΔ hu (by rwa [D.deriv_comp_apply j u hdf])
      (heq j)]
  exact hd

end PlaneDiagram

namespace Witness

/-- A point of the plane given by coordinates lies on a circle exactly if its squared distance to
the centre is the squared radius. -/
theorem mk_mem_sphere_iff {a b c d r : ℝ} (hr : 0 ≤ r) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere !₂[c, d] r ↔
      (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, ← dist_sq_mk]
  constructor
  · intro h
    rw [h]
  · intro h
    exact (sq_eq_sq₀ dist_nonneg hr).1 h

/-- The inner product of the difference of two points of the plane with a vector, in
coordinates. -/
theorem inner_mk_sub_mk (a b c d x y : ℝ) :
    inner ℝ ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]) !₂[x, y] =
      (a - c) * x + (b - d) * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- The point reached from a point of the plane along a vector, in coordinates. -/
theorem mk_add_smul_mk (a b t x y : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) + t • !₂[x, y] = !₂[a + t * x, b + t * y] := by
  ext i
  fin_cases i <;> simp

section

variable (e o₁ o₂ : Bool)

/-- Where a curve of the diagrams of the second move meets the boundary circle of the disc of the
move, its tangent vector is not orthogonal to the radius of the circle: the circle is transversal
to the two curves. -/
theorem bigonDiagram_inner_deriv_ne_zero (i : Fin 2) {u : ℝ}
    (hu : bigonDiagram e o₁ o₂ i u ∈ Metric.sphere bigonCentre (5 / 3)) :
    inner ℝ (bigonDiagram e o₁ o₂ i u - bigonCentre) (deriv (bigonDiagram e o₁ o₂ i) u) ≠ 0 := by
  have hsc := Real.sin_sq_add_cos_sq u
  fin_cases i
  · have hu' : bigonDiagram e o₁ o₂ 0 u ∈ Metric.sphere bigonCentre (5 / 3) := hu
    show inner ℝ (bigonDiagram e o₁ o₂ 0 u - bigonCentre) (deriv (bigonDiagram e o₁ o₂ 0) u) ≠ 0
    rw [bigonDiagram_zero_apply, bigonCentre, mk_mem_sphere_iff (by norm_num)] at hu'
    have hc : Real.cos u = 0 := by nlinarith
    rw [deriv_bigonDiagram_zero, bigonDiagram_zero_apply, bigonCentre, inner_mk_sub_mk, hc]
    intro h
    have hs : Real.sin u = 0 := by linarith
    rw [hs, hc] at hsc
    norm_num at hsc
  · have hu' : bigonDiagram e o₁ o₂ 1 u ∈ Metric.sphere bigonCentre (5 / 3) := hu
    show inner ℝ (bigonDiagram e o₁ o₂ 1 u - bigonCentre) (deriv (bigonDiagram e o₁ o₂ 1) u) ≠ 0
    have h1 : Real.cos u ≤ 0 := (exists_mem_Icc_left_iff u).1
      ((bigonDiagram_one_mem_closedBall_iff e o₁ o₂ u).1 (Metric.sphere_subset_closedBall hu'))
    have h2 : ¬ Real.cos u < 0 := fun h =>
      (Metric.mem_ball.1 ((bigonDiagram_one_mem_ball_iff e o₁ o₂ u).2
        ((exists_mem_Ioo_left_iff u).2 h))).ne (Metric.mem_sphere.1 hu')
    have hc : Real.cos u = 0 := le_antisymm h1 (not_lt.1 h2)
    have hd : deriv (bigonDiagram e o₁ o₂ 1) u = !₂[-Real.sin u, Real.cos u] :=
      deriv_bigonCurve_one e (Or.inr (Or.inl (by rw [hc]; norm_num)))
    rw [hd, bigonDiagram_one_apply, fingerX_of_ge e (by rw [hc]; norm_num), bigonCentre,
      inner_mk_sub_mk, hc]
    intro h
    have hs : Real.sin u = 0 := by linarith
    rw [hs, hc] at hsc
    norm_num at hsc

/-- The boundary circle of the disc of the second move crosses the diagrams of the second move
transversally. -/
theorem bigonDiagram_transversal_closedBall :
    ∀ j u, bigonDiagram e o₁ o₂ j u ∈ frontier (Metric.closedBall bigonCentre (5 / 3)) →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (bigonDiagram e o₁ o₂ j u),
          x ∈ Metric.closedBall bigonCentre (5 / 3) ↔ f x ≤ 0) ∧
        deriv (fun v => f (bigonDiagram e o₁ o₂ j v)) u ≠ 0 :=
  PlaneDiagram.transversal_of_eventually_iff_closedBall (by norm_num)
    (fun _ _ _ => Eventually.of_forall fun _ => Iff.rfl)
    fun j _ hu => bigonDiagram_inner_deriv_ne_zero e o₁ o₂ j hu

end

section

variable (e : Bool) (σ : Equiv.Perm (Fin 3))

/-- Where a curve of the diagrams of the third move meets the boundary circle of the disc of the
move, its tangent vector is not orthogonal to the radius of the circle: the circle is transversal
to the three curves. -/
theorem triDiagram_inner_deriv_ne_zero (i : Fin 3) {u : ℝ}
    (hu : triDiagram e σ i u ∈ Metric.sphere triCentre (Real.sqrt (2 / 5))) :
    inner ℝ (triDiagram e σ i u - triCentre) (deriv (triDiagram e σ i) u) ≠ 0 := by
  have hsc := Real.sin_sq_add_cos_sq u
  fin_cases i
  · have hu' : triDiagram e σ 0 u ∈ Metric.sphere triCentre (Real.sqrt (2 / 5)) := hu
    show inner ℝ (triA u - triCentre) (deriv triA u) ≠ 0
    rw [triDiagram_zero_apply, triA_apply, triCentre, mk_mem_sphere_iff (Real.sqrt_nonneg _),
      sq_sqrt_two_fifths] at hu'
    rw [deriv_triA, triA_apply, triCentre, inner_mk_sub_mk]
    intro h
    have hs : Real.sin u = 0 := by linarith
    have hc : Real.cos u = 4 / 5 := by nlinarith
    rw [hs, hc] at hsc
    norm_num at hsc
  · have hu' : triDiagram e σ 1 u ∈ Metric.sphere triCentre (Real.sqrt (2 / 5)) := hu
    show inner ℝ (triB u - triCentre) (deriv triB u) ≠ 0
    rw [triDiagram_one_apply, triB_apply, triCentre, mk_mem_sphere_iff (Real.sqrt_nonneg _),
      sq_sqrt_two_fifths] at hu'
    rw [deriv_triB, triB_apply, triCentre, inner_mk_sub_mk]
    intro h
    have hs : Real.sin u = 0 := by linarith
    have hc : Real.cos u = 4 / 5 := by nlinarith
    rw [hs, hc] at hsc
    norm_num at hsc
  · have hu' : triDiagram e σ 2 u ∈ Metric.sphere triCentre (Real.sqrt (2 / 5)) := hu
    show inner ℝ (triC e u - triCentre) (deriv (triC e) u) ≠ 0
    have h1 : 0 ≤ Real.cos u ∧ |Real.sin u| ≤ 3 / 10 :=
      (exists_int_add_mem_Icc_arcsin_iff (by norm_num) (by norm_num)).1
        ((triDiagram_two_mem_closedBall_iff e σ u).1 (Metric.sphere_subset_closedBall hu'))
    have h2 : ¬ (0 < Real.cos u ∧ |Real.sin u| < 3 / 10) := fun h =>
      (Metric.mem_ball.1 ((triDiagram_two_mem_ball_iff e σ u).2
        ((exists_int_add_mem_Ioo_arcsin_iff (by norm_num) (by norm_num)).2 h))).ne
        (Metric.mem_sphere.1 hu')
    have hs2 : Real.sin u ^ 2 ≤ (3 / 10) ^ 2 := by
      rw [← sq_abs (Real.sin u)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1.2 2
    have hc0 : 0 < Real.cos u := by
      rcases h1.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hsc
        nlinarith
    have hs : |Real.sin u| = 3 / 10 :=
      le_antisymm h1.2 (not_lt.1 fun h => h2 ⟨hc0, h⟩)
    have hs2' : Real.sin u ^ 2 = (3 / 10) ^ 2 := by rw [← sq_abs (Real.sin u), hs]
    have hc1 : 3 / 5 < Real.cos u := by nlinarith
    have hc2 : Real.cos u < 39 / 40 := by nlinarith
    rw [deriv_triC_of_flat e hc1 (Or.inr (Or.inl hc2)), triC_apply, triCentre, inner_mk_sub_mk]
    intro h
    have hs0 : Real.sin u = 0 := by nlinarith
    rw [hs0] at hs2'
    norm_num at hs2'

/-- The boundary circle of the disc of the third move crosses the diagrams of the third move
transversally. -/
theorem triDiagram_transversal_closedBall :
    ∀ j u, triDiagram e σ j u ∈ frontier (Metric.closedBall triCentre (Real.sqrt (2 / 5))) →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (triDiagram e σ j u),
          x ∈ Metric.closedBall triCentre (Real.sqrt (2 / 5)) ↔ f x ≤ 0) ∧
        deriv (fun v => f (triDiagram e σ j v)) u ≠ 0 :=
  PlaneDiagram.transversal_of_eventually_iff_closedBall (Real.sqrt_pos.2 (by norm_num))
    (fun _ _ _ => Eventually.of_forall fun _ => Iff.rfl)
    fun j _ hu => triDiagram_inner_deriv_ne_zero e σ j hu

end

section

variable (a b r₁ r₂ : Bool) (i : Fin 1)

/-- The tangent vector of a kinked circle at a parameter away from the kinks. -/
theorem deriv_kinkDiagram_of_abs_sin_lt {u : ℝ} (h : |Real.sin u| < 3 / 10) :
    deriv (kinkDiagram a b r₁ r₂ i) u = !₂[-Real.sin u, Real.cos u] := by
  have hφ : kinkProfile a b (Real.sin u) = 1 := kinkProfile_of_abs_le a b h.le
  have hd : deriv (kinkProfile a b) (Real.sin u) = 0 := by
    have he : kinkProfile a b =ᶠ[𝓝 (Real.sin u)] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (abs_lt.1 h).1 (abs_lt.1 h).2] with w hw
      exact kinkProfile_of_abs_le a b (abs_le.2 ⟨hw.1.le, hw.2.le⟩)
    rw [he.deriv_eq, deriv_const]
  have h' := deriv_profCurve (contDiff_kinkProfile a b) u
  rw [hφ, hd] at h'
  rw [show -Real.sin u = -Real.sin u * 1 + Real.cos u * (0 * Real.cos u) by ring]
  exact h'

/-- The boundary of a set that agrees with the round disc of the kink example near the kinked
circle crosses the kinked circle transversally. -/
theorem kinkDiagram_transversal_of_eventually_iff {Δ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΔ : ∀ j u, kinkDiagram a b r₁ r₂ j u ∈ frontier Δ →
      ∀ᶠ x in 𝓝 (kinkDiagram a b r₁ r₂ j u),
        x ∈ Δ ↔ x ∈ Metric.closedBall kinkCentre (197 / 100)) :
    ∀ j u, kinkDiagram a b r₁ r₂ j u ∈ frontier Δ →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (kinkDiagram a b r₁ r₂ j u), x ∈ Δ ↔ f x ≤ 0) ∧
        deriv (fun v => f (kinkDiagram a b r₁ r₂ j v)) u ≠ 0 :=
  PlaneDiagram.transversal_of_eventually_iff_closedBall (by norm_num) hΔ
    fun j _ hu => kinkDiagram_inner_deriv_ne_zero a b r₁ r₂ j hu

/-- The boundary circle of the disc of the kink example crosses the kinked circles
transversally. -/
theorem kinkDiagram_transversal_closedBall :
    ∀ j u, kinkDiagram a b r₁ r₂ j u ∈ frontier (Metric.closedBall kinkCentre (197 / 100)) →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (kinkDiagram a b r₁ r₂ j u),
          x ∈ Metric.closedBall kinkCentre (197 / 100) ↔ f x ≤ 0) ∧
        deriv (fun v => f (kinkDiagram a b r₁ r₂ j v)) u ≠ 0 :=
  kinkDiagram_transversal_of_eventually_iff a b r₁ r₂
    fun _ _ _ => Eventually.of_forall fun _ => Iff.rfl

/-- The boundary of the cut disc crosses the kinked circles transversally: near the kinked circles
the cut disc is the round disc. -/
theorem kinkDiagram_transversal_cutDisc :
    ∀ j u, kinkDiagram a b r₁ r₂ j u ∈ frontier cutDisc →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (kinkDiagram a b r₁ r₂ j u), x ∈ cutDisc ↔ f x ≤ 0) ∧
        deriv (fun v => f (kinkDiagram a b r₁ r₂ j v)) u ≠ 0 := by
  refine kinkDiagram_transversal_of_eventually_iff a b r₁ r₂ fun j u _ => ?_
  have hop : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 < 2} :=
    isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous) continuous_const
  filter_upwards [hop.mem_nhds (show kinkDiagram a b r₁ r₂ j u 0 < 2 from
    lt_of_le_of_lt (kinkDiagram_apply_zero_le a b r₁ r₂ j u) (by norm_num))] with x hx
  exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt hx⟩⟩

/-- The boundary of the round disc of the kink example with the point `(10, 0)` added crosses the
kinked circles transversally: near the kinked circles this set is the round disc. -/
theorem kinkDiagram_transversal_union :
    ∀ j u, kinkDiagram a b r₁ r₂ j u ∈
        frontier (Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]}) →
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
        (∀ᶠ x in 𝓝 (kinkDiagram a b r₁ r₂ j u),
          x ∈ Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]} ↔ f x ≤ 0) ∧
        deriv (fun v => f (kinkDiagram a b r₁ r₂ j v)) u ≠ 0 := by
  refine kinkDiagram_transversal_of_eventually_iff a b r₁ r₂ fun j u _ => ?_
  filter_upwards [isOpen_ne.mem_nhds (kinkDiagram_ne_far a b r₁ r₂ j u)] with x hx
  exact ⟨fun h => h.resolve_right hx, Or.inl⟩

end

/-! ### A disc with a corner on the round circle -/

/-- The round disc of the kink example cut by the vertical line through the two points in which
its boundary circle meets the round circle: the part of the closed disc with centre `kinkCentre`
and radius `197/100` on which the first coordinate is at least `-24/25`. -/
def cornerDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall kinkCentre (197 / 100) ∩ {p | -24 / 25 ≤ p 0}

/-- The disc with corners is a closed disc. -/
theorem isClosedDisc_cornerDisc :
    CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) cornerDisc := by
  have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) | -24 / 25 ≤ p 0} :=
    isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous)
  have hcv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | -24 / 25 ≤ p 0} := by
    intro x hx y hy s t hs ht hst
    change -24 / 25 ≤ x 0 at hx
    change -24 / 25 ≤ y 0 at hy
    change -24 / 25 ≤ s * x 0 + t * y 0
    nlinarith
  refine isClosedDisc_of_convex ((convex_closedBall _ _).inter hcv)
    ((isCompact_closedBall _ _).inter_right hcl) ⟨kinkCentre, ?_⟩
  refine mem_interior.2 ⟨Metric.ball kinkCentre 1, fun p hp => ⟨?_, ?_⟩, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩
  · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hp)
  · have h1 : |p 0 - kinkCentre 0| ≤ ‖p - kinkCentre‖ := by
      simpa using PiLp.norm_apply_le (p - kinkCentre) (0 : Fin 2)
    have h2 : ‖p - kinkCentre‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hp
    have h3 : kinkCentre 0 = 99 / 100 := by simp [kinkCentre]
    change -24 / 25 ≤ p 0
    have := (abs_le.1 (h1.trans h2.le)).1
    linarith

section

variable (a b r₁ r₂ : Bool) (i : Fin 1)

/-- The first coordinate of a point of a kinked circle is more than `-24/25`, or it is the cosine
of the parameter. -/
theorem kinkDiagram_apply_zero_gt_or (u : ℝ) :
    -24 / 25 < kinkDiagram a b r₁ r₂ i u 0 ∨ kinkDiagram a b r₁ r₂ i u 0 = Real.cos u := by
  rw [kinkDiagram_apply]
  rcases le_or_gt |Real.sin u| (3 / 10) with h | h
  · right
    simp [kinkProfile_of_abs_le a b h]
  · left
    have hsq := Real.sin_sq_add_cos_sq u
    have h1 : |kinkProfile a b (Real.sin u)| ≤ 1 :=
      abs_kinkProfile_le_one a b ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩
    have hs2 : 9 / 100 < Real.sin u ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin u)]
    have hc : |Real.cos u| < 24 / 25 := by
      rw [abs_lt]
      constructor <;> nlinarith
    have hx : |Real.cos u * kinkProfile a b (Real.sin u)| < 24 / 25 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h1) hc
    have := (abs_lt.1 hx).1
    simpa using by linarith

/-- A kinked circle meets the disc with corners exactly in the closed arc. -/
theorem kinkDiagram_mem_cornerDisc_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ cornerDisc ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc := by
  rw [← kinkDiagram_mem_closedBall_iff a b r₁ r₂ i u]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hc : -24 / 25 ≤ Real.cos u :=
    (exists_mem_Icc_kinkArc_iff u).1 ((kinkDiagram_mem_closedBall_iff a b r₁ r₂ i u).1 h)
  change -24 / 25 ≤ kinkDiagram a b r₁ r₂ i u 0
  rcases kinkDiagram_apply_zero_gt_or a b r₁ r₂ i u with h1 | h1
  · exact h1.le
  · rwa [h1]

/-- A kinked circle meets the interior of the disc with corners exactly in the open arc. -/
theorem kinkDiagram_mem_interior_cornerDisc_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ interior cornerDisc ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  rw [← kinkDiagram_mem_ball_iff a b r₁ r₂ i u]
  have hop : IsOpen {p : EuclideanSpace ℝ (Fin 2) | -24 / 25 < p 0} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 2)).continuous)
  constructor
  · intro h
    have h1 : kinkDiagram a b r₁ r₂ i u ∈ interior (Metric.closedBall kinkCentre (197 / 100)) :=
      interior_mono inter_subset_left h
    rwa [interior_closedBall _ (by norm_num)] at h1
  · intro h
    have hc : -24 / 25 < Real.cos u :=
      (exists_mem_Ioo_kinkArc_iff u).1 ((kinkDiagram_mem_ball_iff a b r₁ r₂ i u).1 h)
    refine mem_interior.2
      ⟨Metric.ball kinkCentre (197 / 100) ∩ {p : EuclideanSpace ℝ (Fin 2) | -24 / 25 < p 0},
      fun p hp => ⟨Metric.ball_subset_closedBall hp.1, le_of_lt (show -24 / 25 < p 0 from hp.2)⟩,
      Metric.isOpen_ball.inter hop, h, ?_⟩
    change -24 / 25 < kinkDiagram a b r₁ r₂ i u 0
    rcases kinkDiagram_apply_zero_gt_or a b r₁ r₂ i u with h1 | h1
    · exact h1
    · rwa [h1]

/-- The sine of the end of the arc. -/
theorem sin_kinkArc : Real.sin kinkArc = 7 / 25 := by
  rw [kinkArc, Real.sin_arccos, show (1 : ℝ) - (-24 / 25) ^ 2 = (7 / 25) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The end point of the arc of a kinked circle. -/
theorem kinkDiagram_kinkArc : kinkDiagram a b r₁ r₂ i kinkArc = !₂[-24 / 25, 7 / 25] := by
  rw [kinkDiagram_apply, sin_kinkArc, cos_kinkArc,
    kinkProfile_of_abs_le a b (by rw [abs_of_nonneg] <;> norm_num), mul_one]

/-- The tangent vector of a kinked circle at the end of the arc. -/
theorem deriv_kinkDiagram_kinkArc :
    deriv (kinkDiagram a b r₁ r₂ i) kinkArc = !₂[-(7 / 25), -24 / 25] := by
  rw [deriv_kinkDiagram_of_abs_sin_lt a b r₁ r₂ i
    (by rw [sin_kinkArc, abs_of_nonneg] <;> norm_num), sin_kinkArc, cos_kinkArc]

/-- The end point of the arc of a kinked circle is on the boundary of the disc with corners. -/
theorem kinkDiagram_kinkArc_mem_frontier_cornerDisc :
    kinkDiagram a b r₁ r₂ i kinkArc ∈ frontier cornerDisc := by
  refine ⟨subset_closure ((kinkDiagram_mem_cornerDisc_iff a b r₁ r₂ i kinkArc).2
    ((exists_mem_Icc_kinkArc_iff kinkArc).2 (by rw [cos_kinkArc]))), fun h => ?_⟩
  have := (exists_mem_Ioo_kinkArc_iff kinkArc).1
    ((kinkDiagram_mem_interior_cornerDisc_iff a b r₁ r₂ i kinkArc).1 h)
  rw [cos_kinkArc] at this
  exact lt_irrefl _ this

/-- **The boundary of the disc with corners does not cross the kinked circles transversally.**  At
the end point of the arc the disc has a corner: whenever a differentiable function `f` is at most
zero exactly on the disc near this point, the derivative of `f` along the kinked circle is zero
there. -/
theorem deriv_kinkDiagram_cornerDisc_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : DifferentiableAt ℝ f (kinkDiagram a b r₁ r₂ i kinkArc))
    (hΔ : ∀ᶠ x in 𝓝 (kinkDiagram a b r₁ r₂ i kinkArc), x ∈ cornerDisc ↔ f x ≤ 0) :
    deriv (fun v => f (kinkDiagram a b r₁ r₂ i v)) kinkArc = 0 := by
  have hp : kinkDiagram a b r₁ r₂ i kinkArc ∈ cornerDisc :=
    (kinkDiagram_mem_cornerDisc_iff a b r₁ r₂ i kinkArc).2
      ((exists_mem_Icc_kinkArc_iff kinkArc).2 (by rw [cos_kinkArc]))
  rw [(kinkDiagram a b r₁ r₂).deriv_comp_apply i kinkArc hf, deriv_kinkDiagram_kinkArc]
  rw [kinkDiagram_kinkArc] at hf hΔ hp ⊢
  have h1 : fderiv ℝ f !₂[-24 / 25, 7 / 25] !₂[28, 195] = 0 := by
    refine fderiv_apply_eq_zero_of_line_notMem hf hΔ hp ?_
    filter_upwards [self_mem_nhdsWithin] with t ht hmem
    have h := hmem.1
    rw [mk_add_smul_mk, kinkCentre, mk_mem_closedBall_iff (by norm_num)] at h
    have : 0 < t ^ 2 := sq_pos_iff.2 ht
    nlinarith
  have h2 : fderiv ℝ f !₂[-24 / 25, 7 / 25] !₂[-1, -8] = 0 := by
    refine fderiv_apply_eq_zero_of_line_notMem hf hΔ hp ?_
    filter_upwards [self_mem_nhdsWithin] with t ht hmem
    rw [mk_add_smul_mk] at hmem
    have h := hmem.1
    have h' : -24 / 25 ≤ (!₂[-24 / 25 + t * -1, 7 / 25 + t * -8] : EuclideanSpace ℝ (Fin 2)) 0 :=
      hmem.2
    rw [kinkCentre, mk_mem_closedBall_iff (by norm_num)] at h
    simp only [Matrix.cons_val_zero] at h'
    have ht0 : t < 0 := lt_of_le_of_ne (by linarith) ht
    nlinarith
  have e : (!₂[-(7 / 25), -24 / 25] : EuclideanSpace ℝ (Fin 2)) =
      (-32 / 725 : ℝ) • !₂[28, 195] + (-693 / 725 : ℝ) • !₂[-1, -8] := by
    ext j
    fin_cases j <;> simp <;> norm_num
  rw [e, map_add, map_smul, map_smul, h1, h2]
  simp

end

end Witness

end Diagram

/-
The rim loop of a round picture in an embedded disc.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UnitInterval

/-!
# The rim loop of a round picture

A reduction disc of a curve diagram is an embedding `e` of the closed unit disc of `ℂ` in which
the diagram shows a round circle of radius `1 / 2`, with centre `0` or `1 / 2`. This file treats
that circle by itself, for any subset `X` of a topological space in place of the diagram, so that
its statements do not depend on the definitions of the pictures.

* `CurveDiagram.exists_exp_pi_mul_eq` : a continuous real function on the unit circle takes the
  same value at two opposite points.
* `CurveDiagram.rimPoint` : the points `c₀ + (t / 2) w` of the closed unit disc.
* `CurveDiagram.rimPoint_mem_of_inter_eq` : if `X` meets the image of the open disc in the image
  of a set which holds the circle of radius `1 / 2` about `c₀`, the image of the whole circle
  lies in every closed set which contains `X`.
-/

open Set Topology

namespace CurveDiagram

/-! ### Opposite points of the circle -/

/-- A continuous real function on the unit circle takes the same value at some point `w` and at
the opposite point `-w`, which is `Circle.exp π * w`. -/
theorem exists_exp_pi_mul_eq (θ : Circle → ℝ) (hθ : Continuous θ) :
    ∃ w : Circle, θ (Circle.exp Real.pi * w) = θ w := by
  let k : ℝ → ℝ := fun x ↦ θ (Circle.exp (x + Real.pi)) - θ (Circle.exp x)
  have hk : Continuous k := by fun_prop
  have h0 : k Real.pi = -k 0 := by
    simp only [k]
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi, zero_add,
      Circle.exp_zero]
    ring
  have hmem : (0 : ℝ) ∈ uIcc (k 0) (k Real.pi) := by
    rw [h0, mem_uIcc]
    rcases le_total 0 (k 0) with h | h
    · exact Or.inr ⟨neg_nonpos.2 h, h⟩
    · exact Or.inl ⟨h, neg_nonneg.2 h⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hk.continuousOn hmem
  refine ⟨Circle.exp x, ?_⟩
  rw [← Circle.exp_add, add_comm]
  exact sub_eq_zero.1 hx

/-- The opposite point `Circle.exp π * w` of a point `w` of the unit circle is `-w`. -/
theorem coe_exp_pi_mul (w : Circle) : ((Circle.exp Real.pi * w : Circle) : ℂ) = -(w : ℂ) := by
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]

/-- The unit circle without the point `1` is dense in the unit circle. -/
theorem dense_compl_one : Dense ({1}ᶜ : Set Circle) := by
  have : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, fun h ↦ by
    have h1 := congrArg (fun w : Circle ↦ (w : ℂ)) h
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1
    norm_num at h1⟩⟩
  exact dense_compl_singleton 1

/-! ### The rim loop -/

/-- The point `c₀ + (t / 2) w` of the closed unit disc of `ℂ`, for a centre `c₀` of norm at
most `1 / 2`, a time `t` of the unit interval and a point `w` of the unit circle. At `t = 1`
these are the points of the circle of radius `1 / 2` about `c₀`; at `t = 0` all of them are
the centre. -/
noncomputable def rimPoint {c₀ : ℂ} (hc : ‖c₀‖ ≤ 2⁻¹) (q : unitInterval × Circle) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨c₀ + ((q.1 : ℝ) : ℂ) * 2⁻¹ * (q.2 : ℂ), by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖((q.1 : ℝ) : ℂ) * 2⁻¹ * (q.2 : ℂ)‖ ≤ 2⁻¹ := by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_inv,
        Complex.norm_two, Real.norm_of_nonneg q.1.2.1]
      have := q.1.2.2
      nlinarith
    calc ‖c₀ + ((q.1 : ℝ) : ℂ) * 2⁻¹ * (q.2 : ℂ)‖
        ≤ ‖c₀‖ + ‖((q.1 : ℝ) : ℂ) * 2⁻¹ * (q.2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 := by linarith⟩

/-- The value of `rimPoint`, as a complex number. -/
theorem coe_rimPoint {c₀ : ℂ} (hc : ‖c₀‖ ≤ 2⁻¹) (q : unitInterval × Circle) :
    (rimPoint hc q : ℂ) = c₀ + ((q.1 : ℝ) : ℂ) * 2⁻¹ * (q.2 : ℂ) := rfl

/-- The points `c₀ + (t / 2) w` depend continuously on `t` and `w`. -/
theorem continuous_rimPoint {c₀ : ℂ} (hc : ‖c₀‖ ≤ 2⁻¹) : Continuous (rimPoint hc) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- On the circle of radius `1 / 2` about `1 / 2`, every point except `1` lies in the open unit
disc. -/
theorem norm_half_add_half_mul_lt {w : Circle} (hw : w ≠ 1) :
    ‖(2⁻¹ : ℂ) + 2⁻¹ * (w : ℂ)‖ < 1 := by
  have h1 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    nlinarith
  have hre : (w : ℂ).re < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have him : (w : ℂ).im = 0 := by nlinarith
    have hre1 : (w : ℂ).re = 1 := by nlinarith
    exact hw (Circle.ext (Complex.ext (by simpa using hre1) (by simpa using him)))
  have h2 : ‖(1 : ℂ) + (w : ℂ)‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  have h3 : ‖(1 : ℂ) + (w : ℂ)‖ < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two h2
  rw [← mul_one_add, norm_mul, norm_inv, Complex.norm_two]
  linarith

variable {S : Type*} [TopologicalSpace S]

/-- If a set `X` meets the image of the open unit disc under a continuous map `e` of the closed
disc in the image of a set `A`, and all points of the circle of radius `1 / 2` about `c₀` except
possibly the one over `1` lie in the open disc and in `A`, then the image of the whole circle
lies in every closed set which contains `X`. -/
theorem rimPoint_mem_of_inter_eq {e : Metric.closedBall (0 : ℂ) 1 → S} (he : Continuous e)
    {c₀ : ℂ} (hc : ‖c₀‖ ≤ 2⁻¹) {X : Set S} {A : Set ℂ}
    (h : X ∩ e '' {z | ‖(z : ℂ)‖ < 1} = e '' {z | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ A})
    (hin : ∀ w : Circle, w ≠ 1 → ‖c₀ + 2⁻¹ * (w : ℂ)‖ < 1 ∧ c₀ + 2⁻¹ * (w : ℂ) ∈ A)
    {K : Set S} (hK : IsClosed K) (hXK : X ⊆ K) (w : Circle) : e (rimPoint hc (1, w)) ∈ K := by
  have hg : Continuous fun w : Circle ↦ e (rimPoint hc (1, w)) :=
    he.comp ((continuous_rimPoint hc).comp (by fun_prop))
  have hcl : IsClosed {w : Circle | e (rimPoint hc (1, w)) ∈ K} := hK.preimage hg
  have hsub : ({1}ᶜ : Set Circle) ⊆ {w : Circle | e (rimPoint hc (1, w)) ∈ K} := by
    intro w hw
    refine hXK ?_
    have hmem : e (rimPoint hc (1, w)) ∈ e '' {z : Metric.closedBall (0 : ℂ) 1 |
        ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ A} := by
      refine mem_image_of_mem e ⟨?_, ?_⟩
      · simpa [coe_rimPoint] using (hin w hw).1
      · simpa [coe_rimPoint] using (hin w hw).2
    rw [← h] at hmem
    exact hmem.1
  exact hcl.closure_subset_iff.2 hsub (dense_compl_one w)

end CurveDiagram

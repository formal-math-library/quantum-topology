/-
Smooth closed curves that follow an arc of a bordered diagram outside a disc at the puncture.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Substitutes for the arcs

The loop of an arc is smooth away from the parameter one.  A smooth map of the circle that avoids
one and is the identity outside a small arc around it turns it into a smooth closed curve with
the same points and velocities outside a given disc at the puncture, to which general position
applies.

## Main results

* `BorderedFloer.exists_circleMap_avoid_one`: the map of the circle.
* `BorderedFloer.AnalyticBorderedDiagram.exists_arcSubstitute`: the closed curve.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer

attribute [local instance] finrank_real_complex_fact'

/-- A smooth map of the circle that avoids one and is the identity far from it. -/
theorem exists_circleMap_avoid_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : Circle → Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ ρ ∧ (∀ z, ρ z ≠ 1) ∧
      ∀ z : Circle, δ ≤ dist (z : ℂ) 1 → ρ z = z := by
  set φ : ContDiffBump (1 : ℂ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  set w : ℂ → ℂ := fun z => (2 * φ z : ℝ) - z
  have hslit : ∀ z : Circle, w z ∈ Complex.slitPlane := fun z => by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : (z : ℂ).im = 0
    · left
      have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      rw [Complex.norm_eq_sqrt_sq_add_sq, him] at h1
      have h2 : (z : ℂ).re ^ 2 = 1 := by simpa using h1
      have h3 : 0 ≤ φ (z : ℂ) := φ.nonneg
      rcases sq_eq_one_iff.1 h2 with h | h
      · have : φ (z : ℂ) = 1 := φ.one_of_mem_closedBall (by
          rw [show (z : ℂ) = 1 from Complex.ext h (by simpa using him)]
          exact Metric.mem_closedBall_self φ.rIn_pos.le)
        simp [w, this, h]
      · simp [w, h]
        linarith
    · right
      simpa [w] using him
  refine ⟨fun z => Circle.exp (π + (Complex.log (w z)).im), ?_, fun z => ?_, fun z hz => ?_⟩
  · refine contMDiff_circleExp.comp fun z => ?_
    have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) z :=
      contMDiff_coe_sphere z
    have hw : ContDiff ℝ ∞ w :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff)).sub contDiff_id
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => π + (Complex.log u).im) (w z) :=
      contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log (hslit z)).restrict_scalars ℝ))
    exact ((h2.comp (z : ℂ) hw.contDiffAt).contMDiffAt).comp z h1
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    rw [Complex.log_im] at hm
    have h1 := Complex.neg_pi_lt_arg (w z)
    have h2 := Complex.arg_le_pi (w z)
    have h3 := (Complex.mem_slitPlane_iff_arg.1 (hslit z)).1
    have hπ := Real.pi_pos
    have hm1 : 0 < m := by
      have : (0 : ℝ) < m := by nlinarith
      exact_mod_cast this
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact h3 (le_antisymm h2 (by nlinarith))
  · have hw : w z = -(z : ℂ) := by simp [w, φ.zero_of_le_dist hz]
    apply Circle.ext
    have h := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [Circle.coe_exp, hw, Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, h, neg_one_mul, neg_neg]

/-- The velocity depends on the curve near the parameter only. -/
theorem velocity_congr_of_eventuallyEq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c c' : Circle → X} {s : Circle} (h : c =ᶠ[𝓝 s] c') : velocity c s = velocity c' s := by
  unfold velocity
  rw [h.eq_of_nhds]
  refine Filter.EventuallyEq.deriv_eq ?_
  have ht : Tendsto (fun θ : ℝ => s * Circle.exp θ) (𝓝 0) (𝓝 s) := by
    simpa [Pi.mul_def] using (continuous_const.mul Circle.exp.continuous).tendsto (0 : ℝ)
  filter_upwards [ht.eventually h] with θ hθ
  rw [hθ]

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A smooth closed curve with the points and velocities of an arc outside an open
neighbourhood of the puncture. -/
theorem exists_arcSubstitute (i : Fin (2 * k)) {V : Set H.Surface} (hV : IsOpen V)
    (hpV : H.puncture ∈ V) :
    ∃ b : Circle → H.Surface, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      ∀ s, H.arc i s ∉ V → b s = H.arc i s ∧ velocity b s = velocity (H.arc i) s := by
  obtain ⟨he, h1, hs, -⟩ := H.arc_spec.1 i
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1
    ((hV.preimage he.continuous).mem_nhds (show (1 : Circle) ∈ H.arc i ⁻¹' V by
      rw [mem_preimage, h1]; exact hpV))
  obtain ⟨ρ, hρ, hρ1, hρid⟩ := exists_circleMap_avoid_one (half_pos hδ)
  refine ⟨H.arc i ∘ ρ, fun s => (hs _ (hρ1 s)).1.comp s (hρ s), fun s hsV => ?_⟩
  have hfar : δ / 2 < dist (s : ℂ) 1 := by
    by_contra hle
    exact hsV (hδV (show dist (s : ℂ) ((1 : Circle) : ℂ) < δ by
      rw [Circle.coe_one]
      linarith [not_lt.1 hle]))
  have heq : H.arc i ∘ ρ =ᶠ[𝓝 s] H.arc i := by
    filter_upwards [(continuous_subtype_val.dist continuous_const).continuousAt.eventually
      (eventually_gt_nhds hfar)] with u hu
    exact congrArg (H.arc i) (hρid u hu.le)
  exact ⟨heq.eq_of_nhds, velocity_congr_of_eventuallyEq heq⟩

end AnalyticBorderedDiagram

end BorderedFloer

end

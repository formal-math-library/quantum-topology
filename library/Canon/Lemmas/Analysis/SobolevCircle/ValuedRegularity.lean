/-
Smoothness of vector-valued Sobolev functions on the circle.
-/
import Canon.Lemmas.Analysis.SobolevCircle.ValuedBounds

/-!
# Regularity of vector-valued Sobolev functions

The values of a function of class `H^r` are `k` times continuously differentiable for
`r > k + 1/2`, smooth periodic maps are the values of functions of every order, and a norm is
controlled by that of the derivative and by the mean-square norm.

## Main results

* `SobolevCircle.Vec.contDiff_vals`: regularity of the values.
* `SobolevCircle.Vec.exists_vals_eq`: smooth periodic maps.
* `SobolevCircle.Vec.exists_norm_le_deriv`: a norm from the norm of the derivative.
-/

open Filter Function Topology Module
open scoped ContDiff ENNReal

noncomputable section

namespace SobolevCircle.Vec

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r s : ℝ}

/-- **A norm from the derivative.** -/
theorem exists_norm_le_deriv (T : ℝ) [hT : Fact (0 < T)] (hs : 0 ≤ s) :
    ∃ C, 0 ≤ C ∧ ∀ a : Vec V s, ‖a‖ ≤ C * (‖deriv T a‖ + ‖incl hs a‖) := by
  let P : Space (s - 1) →L[ℝ] Space s := Space.primitive T
  let Q : Space (0 : ℝ) →L[ℝ] Space s := Space.truncate 0
  refine ⟨‖P‖ + ‖Q‖, by positivity, fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i => ?_⟩
  have hsplit : a i = P (Space.deriv T (a i)) + Q (Space.incl hs (a i)) := by
    refine Space.coeff_injective (funext fun n => ?_)
    rw [Space.coeff_add, Space.coeff_primitive_deriv, Space.coeff_truncate, Space.coeff_incl]
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · rw [if_neg h0, if_neg (by omega), add_zero]
  rw [hsplit, add_mul, mul_add, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (deriv T a) i) (norm_nonneg _))).trans
      (le_add_of_nonneg_right (by positivity))
  · exact ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (incl hs a) i) (norm_nonneg _))).trans
      (le_add_of_nonneg_left (by positivity))

variable [FiniteDimensional ℝ V] {T : ℝ} [hT : Fact (0 < T)]

/-- **Regularity of the values.** -/
theorem contDiff_vals (k : ℕ) : ∀ {r : ℝ} (hr : 1 / 2 < r), (k : ℝ) + 1 / 2 < r →
    ∀ a : Vec V r, ContDiff ℝ k fun y : ℝ => vals (T := T) hr a y := by
  induction k with
  | zero =>
    intro r hr _ a
    exact contDiff_zero.2 ((map_continuous _).comp continuous_quotient_mk')
  | succ k ih =>
    intro r hr hk a
    have h1 : 1 / 2 < r - 1 := by push_cast at hk; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hasDerivAt_vals h1 hr a y).differentiableAt, by simp, ?_⟩
    rw [show _root_.deriv (fun y : ℝ => vals (T := T) hr a y) = fun y : ℝ =>
      vals (T := T) h1 (Vec.deriv T a) y from funext fun y => (hasDerivAt_vals h1 hr a y).deriv]
    exact ih h1 (by push_cast at hk; linarith) _

/-- The values of a function with finitely many coefficients are smooth. -/
theorem contDiff_vals_truncate (hr : 1 / 2 < r) (N : ℕ) (a : Vec V s) :
    ContDiff ℝ ∞ fun y : ℝ => vals (T := T) hr (truncate N a : Vec V r) y := by
  refine contDiff_infty.2 fun k => ?_
  have hR : 1 / 2 < max r (k + 1) := hr.trans_le (le_max_left _ _)
  have hk : (k : ℝ) + 1 / 2 < max r (k + 1) := lt_max_of_lt_right (by linarith)
  have h := contDiff_vals (T := T) k hR hk (truncate N a : Vec V (max r (k + 1)))
  convert h using 1
  funext y
  rw [← incl_truncate (le_max_left r ((k : ℝ) + 1)) N a, vals_incl hr hR]

/-- **Bootstrap.** A function whose derivative is as regular as itself is differentiable in the
classical sense. -/
theorem hasDerivAt_vals_of_deriv_eq_incl (hs : 1 / 2 < s) {k c : Vec V s}
    (h : Vec.deriv T k = incl (sub_le_self s zero_le_one) c) (y : ℝ) :
    HasDerivAt (fun z : ℝ => vals (T := T) hs k z) (vals hs c (y : AddCircle T)) y := by
  set c' : Vec V (s + 1 - 1) := incl (by linarith) c
  have hle : s ≤ s + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨b, hb⟩ := exists_incl_eq T hle k c' (by rw [h, incl_incl])
  have hb' : Vec.deriv T b = c' := incl_injective (sub_le_sub_right hle 1)
    (by rw [← deriv_incl T hle, hb, h, incl_incl])
  have hs1 : 1 / 2 < s + 1 - 1 := by linarith
  have hs' : 1 / 2 < s + 1 := by linarith
  refine ((hasDerivAt_vals (T := T) hs1 hs' b y).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · rw [← hb, vals_incl hs hs']
  · show vals (T := T) hs1 (Vec.deriv T b) _ = _
    rw [hb', vals_incl hs1 hs]

/-- **Smooth periodic maps are the values of functions of every order.** -/
theorem exists_vals_eq {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (hper : Periodic f T) (hs : 1 / 2 < s) :
    ∃ a : Vec V s, ∀ y : ℝ, vals (T := T) hs a y = f y := by
  have hperi : ∀ i, Periodic (fun y => coordEquiv V (f y) i) T := fun i y => by simp only [hper y]
  let g : Fin (finrank ℝ V) → C(AddCircle T, ℝ) := fun i => ⟨(hperi i).lift,
    Continuous.quotient_liftOn' ((continuous_apply i).comp
      ((coordEquiv V).continuous.comp hf.continuous)) _⟩
  have hg : ∀ i, energy s (fun x => (g i x : ℂ)) ≠ ⊤ := fun i =>
    energy_ne_top_of_contDiff s ⟨fun x => (g i x : ℂ),
      Complex.continuous_ofReal.comp (map_continuous (g i))⟩
      (Complex.ofRealCLM.contDiff.comp
        ((contDiff_apply ℝ ℝ i).comp ((coordEquiv V).contDiff.comp hf)))
  refine ⟨fun i => Space.ofFun (g i) (hg i), fun y => (coordEquiv V).injective (funext fun i => ?_)⟩
  rw [coord_vals, Space.toFun_ofFun]
  rfl

end SobolevCircle.Vec

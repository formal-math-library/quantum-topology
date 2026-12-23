/-
The shell coordinates of a parallel, with the radius and the angle as one complex number.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Lift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shell coordinates on the punctured plane

With the radius `ρ` and the time `t` along the component put together to `w = ρ exp (t i)`, the
shell coordinates about a place `p` of the disc are an injective immersion of the pairs `(w, z)`
with `w ≠ 0`.

## Main definitions and results

* `Lasagna.sheetMap T i p`: the coordinates.
* `Lasagna.contDiffOn_sheetMap`, `Lasagna.fderiv_sheetMap_polar`: smooth, with this differential.
* `Lasagna.eq_of_sheetMap_eq`: where they agree.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Complex

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)

/-- The point `‖w‖ • T i (arg w, p + z)` of the coordinates `(w, z)`. -/
def sheetMap (i : Fin m) (p : ℂ) (q : ℂ × ℂ) : E4 := shellMap T i (‖q.1‖, q.1.arg, p + q.2)

theorem norm_sheetMap (i : Fin m) (p : ℂ) (q : ℂ × ℂ) : ‖sheetMap T i p q‖ = ‖q.1‖ := by
  rw [sheetMap, shellMap, norm_smul, BraidShell.norm_chart, mul_one, norm_norm]

/-- Any angle of `w` gives the same point. -/
theorem sheetMap_eq_of_polar (i : Fin m) (p : ℂ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) {t : ℝ}
    (h : q.1 = (‖q.1‖ : ℂ) * exp (t * I)) :
    sheetMap T i p q = shellMap T i (‖q.1‖, t, p + q.2) := by
  have h1 : exp (q.1.arg * I) = exp (t * I) :=
    mul_left_cancel₀ (by simpa using hq) ((norm_mul_exp_arg_mul_I q.1).trans h)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have hn' := congrArg Complex.im hn
  simp at hn'
  rw [sheetMap, hn', shellMap_periodic]

theorem sheetMap_polar (i : Fin m) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (z : ℂ) :
    sheetMap T i p ((ρ : ℂ) * exp (t * I), z) = shellMap T i (ρ, t, p + z) := by
  have hn : ‖(ρ : ℂ) * exp (t * I)‖ = ρ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hρ.le]
  rw [sheetMap_eq_of_polar T i p (t := t) (by simp [hρ.ne', exp_ne_zero]) (by rw [hn]), hn]

/-- The coordinates are smooth off the axis. -/
theorem contDiffAt_sheetMap (i : Fin m) (p : ℂ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (sheetMap T i p) q := by
  have harg : ContDiffAt ℝ ∞ (fun r : ℂ × ℂ => (r.1 / q.1).arg + q.1.arg) q := by
    have hlog : ContDiffAt ℝ ∞ Complex.log (q.1 / q.1) := by
      rw [div_self hq]
      exact (Complex.contDiffAt_log one_mem_slitPlane (n := ∞)).restrict_scalars ℝ
    have h := (Complex.imCLM.contDiff.contDiffAt.comp q
      (hlog.comp q (f := fun r : ℂ × ℂ => r.1 / q.1) (contDiffAt_fst.div_const q.1))).add
        (contDiffAt_const (c := q.1.arg))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp [Complex.log_im])
  have hg : ContDiffAt ℝ ∞ (fun r : ℂ × ℂ => (‖r.1‖, (r.1 / q.1).arg + q.1.arg, p + r.2)) q :=
    (contDiffAt_fst.norm ℝ hq).prodMk (harg.prodMk (contDiffAt_const.add contDiffAt_snd))
  refine ((contDiff_shellMap T i).contDiffAt.comp q hg).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt.eventually_ne hq)] with r hr
  refine sheetMap_eq_of_polar T i p hr ?_
  calc r.1 = r.1 / q.1 * q.1 := (div_mul_cancel₀ _ hq).symm
    _ = (‖r.1 / q.1‖ * exp ((r.1 / q.1).arg * I)) * (‖q.1‖ * exp (q.1.arg * I)) := by
      rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]
    _ = _ := by
      rw [show ‖r.1‖ = ‖r.1 / q.1‖ * ‖q.1‖ by rw [norm_div, div_mul_cancel₀ _ (by simpa using hq)],
        ofReal_mul, ofReal_add, add_mul, exp_add]
      ring

theorem contDiffOn_sheetMap (i : Fin m) (p : ℂ) :
    ContDiffOn ℝ ∞ (sheetMap T i p) {q | q.1 ≠ 0} := fun _ hq =>
  (contDiffAt_sheetMap T i p hq).contDiffWithinAt

/-- **The differential**: outwards is the radius, turning the time, and the disc is kept. -/
theorem fderiv_sheetMap_polar (i : Fin m) (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (z b : ℂ)
    (x y : ℝ) :
    fderiv ℝ (sheetMap T i p) ((ρ : ℂ) * exp (t * I), z)
        (((x : ℂ) + (ρ * y : ℝ) * I) * exp (t * I), b) =
      fderiv ℝ (shellMap T i) (ρ, t, p + z) (x, y, b) := by
  let γ : ℝ → ℂ × ℂ := fun s => (((ρ + s * x : ℝ) : ℂ) * exp ((t + s * y : ℝ) * I), z + s • b)
  have hγ : HasDerivAt γ (((x : ℂ) + (ρ * y : ℝ) * I) * exp (t * I), b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((ρ + s * x : ℝ) : ℂ)) (x : ℂ) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const x).const_add ρ).ofReal_comp)
    have h2 : HasDerivAt (fun s : ℝ => exp ((t + s * y : ℝ) * I))
        (exp (t * I) * ((y : ℂ) * I)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const y).const_add t).ofReal_comp.mul_const I).cexp
    have h3 : HasDerivAt (fun s : ℝ => z + s • b) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add z)
    refine ((h1.mul h2).prodMk h3).congr_deriv (Prod.ext ?_ rfl)
    simp
    ring
  let δ : ℝ → ℝ × ℝ × ℂ := fun s => (ρ + s * x, t + s * y, p + z + s • b)
  have hδ : HasDerivAt δ (x, y, b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ρ + s * x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add ρ
    have h2 : HasDerivAt (fun s : ℝ => t + s * y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add t
    have h3 : HasDerivAt (fun s : ℝ => p + z + s • b) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (p + z))
    exact h1.prodMk (h2.prodMk h3)
  have hA : HasFDerivAt (sheetMap T i p)
      (fderiv ℝ (sheetMap T i p) ((ρ : ℂ) * exp (t * I), z)) (γ 0) := by
    simpa [γ] using ((contDiffAt_sheetMap T i p (q := ((ρ : ℂ) * exp (t * I), z))
      (by simp [hρ.ne', exp_ne_zero])).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt (shellMap T i) (fderiv ℝ (shellMap T i) (ρ, t, p + z)) (δ 0) := by
    simpa [δ] using ((contDiff_shellMap T i).differentiable (by simp) (ρ, t, p + z)).hasFDerivAt
  refine (hA.comp_hasDerivAt 0 hγ).unique ((hB.comp_hasDerivAt 0 hδ).congr_of_eventuallyEq ?_)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < ρ + s * x :=
    continuousAt_const.eventually_lt (by fun_prop) (by simpa using hρ)
  filter_upwards [hpos] with s hs
  simp only [comp_apply, γ, δ]
  rw [sheetMap_polar T i p hs, add_assoc]

/-- The differential is injective off the axis. -/
theorem injective_fderiv_sheetMap (i : Fin m) (p : ℂ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    Injective (fderiv ℝ (sheetMap T i p) q) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨α, b⟩ h
  set ρ := ‖q.1‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hq
  set e := exp (q.1.arg * I) with he
  have hq' : ((ρ : ℂ) * e, q.2) = q := Prod.ext (norm_mul_exp_arg_mul_I q.1) rfl
  set β := α / e with hβ
  have hα : ((β.re : ℂ) + ((ρ * (β.im / ρ) : ℝ) : ℂ) * I) * e = α := by
    rw [mul_div_cancel₀ _ hρ0.ne', re_add_im, hβ, div_mul_cancel₀ _ (exp_ne_zero _)]
  rw [← hq', ← hα, fderiv_sheetMap_polar T i p hρ0] at h
  have h0 := injective_fderiv_shellMap T i (q := (ρ, q.1.arg, p + q.2)) hρ0.ne'
    (h.trans (map_zero _).symm)
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, hρ0.ne', or_false] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  rw [← hα, h1, h2, h3]
  simp

/-- **Where the coordinates agree.** -/
theorem eq_of_sheetMap_eq {i j : Fin m} {p p' : ℂ} {q q' : ℂ × ℂ} (hq : q.1 ≠ 0)
    (hq' : q'.1 ≠ 0) (h : sheetMap T i p q = sheetMap T j p' q') :
    i = j ∧ q.1 = q'.1 ∧ p + q.2 = p' + q'.2 := by
  obtain ⟨hi, hn, hz, n, ht⟩ :=
    eq_of_shellMap_eq T (norm_pos_iff.2 hq) (norm_pos_iff.2 hq') h
  refine ⟨hi, ?_, hz⟩
  simp only at hn ht
  rw [← norm_mul_exp_arg_mul_I q.1, ← norm_mul_exp_arg_mul_I q'.1, hn, ht]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

end Lasagna

end

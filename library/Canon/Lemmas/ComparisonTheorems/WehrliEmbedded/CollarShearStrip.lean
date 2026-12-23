/-
Strips near the side wall of the solid cylinder are smooth surfaces.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarShear

/-!
# Strips near the side wall are smooth surfaces

A strip, which is given by the angle as a smooth function of the radius and of the level, is a
smooth surface in the solid cylinder, transverse to the boundary of the cylinder.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_strip_chart`: the local equation.
-/

open Set Metric BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- **A strip near the side wall is a smooth surface.**  The set of the points of the angle
`arg p + F(r, t)`, where `r` is the radius and `t` the level, has local equations as they are asked
for a surface in the cylinder. -/
theorem exists_strip_chart {p : ℂ} (hp : ‖p‖ = 1) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {q₀ : ℂ × ℝ} (h0 : 0 < ‖q₀.1‖)
    (hq₀ : q₀.1 = ‖q₀.1‖ * (p * Complex.exp (F (‖q₀.1‖, q₀.2) * Complex.I))) :
    ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ q₀ ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
      ∀ q ∈ U, (g q = 0 ↔ q.1 = ‖q.1‖ * (p * Complex.exp (F (‖q.1‖, q.2) * Complex.I))) := by
  obtain ⟨ρ, hρ, -, hρi, hρn, -⟩ := exists_contDiff_norm (half_pos h0)
  let e : ℂ × ℝ → ℂ := fun q => p * Complex.exp (F (ρ q.1, q.2) * Complex.I)
  have he1 : ∀ q, ‖e q‖ = 1 := fun q => by
    rw [norm_mul, hp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hee : ∀ q, e q * (starRingEnd ℂ) (e q) = 1 := fun q => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he1]
    simp
  have hes : ContDiff ℝ ∞ e := by
    refine contDiff_const.mul (ContDiff.cexp (ContDiff.mul ?_ contDiff_const))
    exact Complex.ofRealCLM.contDiff.comp (hF.comp ((hρ.comp contDiff_fst).prodMk contDiff_snd))
  let u : ℂ × ℝ → ℂ := fun q => q.1 * (starRingEnd ℂ) (e q)
  have hu : ContDiff ℝ ∞ u :=
    contDiff_fst.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hes)
  have hue : ∀ q, u q * e q = q.1 := fun q => by
    show q.1 * (starRingEnd ℂ) (e q) * e q = q.1
    rw [mul_assoc, mul_comm _ (e q), hee, mul_one]
  have hun : ∀ q, ‖u q‖ = ‖q.1‖ := fun q => by
    rw [norm_mul, RCLike.norm_conj, he1, mul_one]
  let g : ℂ × ℝ → ℝ := fun q => (u q).im
  have hg : ContDiff ℝ ∞ g := Complex.imCLM.contDiff.comp hu
  have heq : ∀ q, ‖q₀.1‖ / 2 ≤ ‖q.1‖ →
      e q = p * Complex.exp (F (‖q.1‖, q.2) * Complex.I) := fun q hq => by
    simp only [e, hρn q.1 hq]
  have key : ∀ q, q.1 = ‖q.1‖ * e q ↔ u q = ‖q.1‖ := fun q => by
    constructor
    · intro h
      show q.1 * (starRingEnd ℂ) (e q) = ‖q.1‖
      conv_lhs => rw [h]
      rw [mul_assoc, hee, mul_one]
    · intro h
      rw [← h, hue]
  refine ⟨{q | ‖q₀.1‖ / 2 < ‖q.1‖ ∧ 0 < (u q).re}, g, ?_, ⟨half_lt_self h0, ?_⟩, hg,
    fun q hq => ⟨(q.1 * Complex.I, 0), ⟨fun _ => ?_, fun _ => rfl⟩, ?_⟩, fun q hq => ?_⟩
  · exact (isOpen_lt continuous_const continuous_fst.norm).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hu.continuous))
  · rw [← heq q₀ (half_le_self h0.le)] at hq₀
    rw [(key q₀).1 hq₀, Complex.ofReal_re]
    exact h0
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · -- the derivative along the circle
    have hq0 : polar q.1 ((1, q.2), 0) = q := by simp [polar]
    have h1 : HasDerivAt (fun s : ℝ => g (polar q.1 ((1, q.2), s)))
        (fderiv ℝ g q (q.1 * Complex.I, 0)) 0 := by
      have h2 : HasFDerivAt g (fderiv ℝ g q) (polar q.1 ((1, q.2), 0)) := by
        rw [hq0]
        exact (hg.differentiable (by simp) q).hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_polar q.1 q.2)
    have h2 : ∀ s : ℝ, g (polar q.1 ((1, q.2), s)) = (Complex.exp (s * Complex.I) * u q).im :=
      fun s => by
      have h3 : e (polar q.1 ((1, q.2), s)) = e q := by
        have h4 : ρ (polar q.1 ((1, q.2), s)).1 = ρ q.1 := hρi _ _ (by
          simp [polar, Complex.norm_exp_ofReal_mul_I])
        simp only [e, h4]
        rfl
      show ((polar q.1 ((1, q.2), s)).1 * (starRingEnd ℂ) (e (polar q.1 ((1, q.2), s)))).im =
        (Complex.exp (s * Complex.I) * (q.1 * (starRingEnd ℂ) (e q))).im
      rw [h3]
      congr 1
      simp only [polar, Complex.ofReal_one]
      ring
    have h3 : HasDerivAt (fun s : ℝ => g (polar q.1 ((1, q.2), s))) (u q).re 0 := by
      have h4 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * u q)
          (Complex.I * u q) 0 := by
        have h5 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ) * Complex.I) (1 * Complex.I) (0 : ℝ) :=
          Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        simpa using h5.cexp.mul_const (u q)
      have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
      exact (h5.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall h2)
    rw [h1.unique h3]
    exact hq.2.ne'
  · rw [← heq q hq.1.le, key, ← hun q]
    constructor
    · intro h
      have h1 : u q = ((u q).re : ℂ) := Complex.ext (by simp) (by simpa using h)
      rw [h1, Complex.norm_real, Real.norm_of_nonneg hq.2.le]
    · intro h
      show (u q).im = 0
      rw [h, Complex.ofReal_im]

end ComparisonTheorems.WehrliEmbedded

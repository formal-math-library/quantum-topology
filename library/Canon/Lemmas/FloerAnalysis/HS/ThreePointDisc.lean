/-
A holomorphic self map of the disc that keeps three boundary arcs and their end points.
-/
import Canon.Lemmas.HeegaardFloer.BigonUnique

/-!
# The triangle is unique

A conformal map of a small triangular region onto the disc turns a holomorphic triangle in it into
a self map of the closed disc of modulus one on the circle that keeps the three arcs cut out by
`-i`, `-1`, `i` and fixes these points.  It winds once, so it is an automorphism, hence the
identity.

## Main result

* `FloerAnalysis.eqOn_id_of_three_arcs`: such a map is the identity.
-/

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk

open scoped Real ComplexConjugate

namespace FloerAnalysis

/-- A map of the circle to itself that keeps its two halves of non-negative and non-positive real
part and fixes `-i` and `i` winds once. -/
theorem hasWinding_one_of_two_arcs {g : ℂ → ℂ} (hc : ContinuousOn g (sphere 0 1))
    (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ = 1) (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → 0 ≤ (g z).re)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (g z).re ≤ 0) (hm : g (-I) = -I) (hp : g I = I) :
    HasWinding g 1 := by
  have hgc : Continuous fun t : ℝ => g (exp (t * I)) :=
    hc.comp_continuous (by fun_prop) fun t => by simp [norm_exp_ofReal_mul_I]
  have hargc : ContinuousOn arg slitPlane := fun z hz => (continuousAt_arg hz).continuousWithinAt
  have hne : ∀ t : ℝ, g (exp (t * I)) ≠ 0 := fun t h => by
    simpa [h] using h1 _ (norm_exp_ofReal_mul_I t)
  have hR : ∀ t ∈ Icc (-(π / 2)) (π / 2), g (exp (t * I)) ∈ slitPlane := fun t ht => by
    refine mem_slitPlane_of_norm_eq_one (h1 _ (norm_exp_ofReal_mul_I t)) fun h => ?_
    have := hr _ (norm_exp_ofReal_mul_I t)
      (by rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
    rw [h] at this
    norm_num at this
  have hL : ∀ t ∈ Icc (π / 2) (3 * π / 2), -g (exp (t * I)) ∈ slitPlane := fun t ht => by
    refine mem_slitPlane_of_norm_eq_one (by rw [norm_neg, h1 _ (norm_exp_ofReal_mul_I t)])
      fun h => ?_
    have := hl _ (norm_exp_ofReal_mul_I t) (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
    rw [neg_inj.1 h] at this
    norm_num at this
  refine ⟨fun t => arg (g (exp (t * I))), fun t => arg (-g (exp (t * I))) + π,
    hargc.comp hgc.continuousOn hR, (hargc.comp hgc.neg.continuousOn hL).add continuousOn_const,
    fun t _ => exp_arg_mul_I (hne t), fun t _ => ?_, ?_⟩
  · push_cast
    rw [add_mul, exp_add, exp_arg_mul_I (neg_ne_zero.2 (hne t)), exp_pi_mul_I, norm_neg]
    ring
  · simp only [exp_pi_div_two_mul_I', ModelDisk.exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I, hm, hp,
      neg_neg, arg_I, arg_neg_I]
    push_cast
    ring

/-- **Rigidity of the disc with three marked points.**  A map continuous on the closed disc,
holomorphic inside, of modulus one on the circle, keeping its two halves and fixing `-i`, `-1`
and `i` is the identity. -/
theorem eqOn_id_of_three_arcs {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ = 1)
    (hr : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → 0 ≤ (g z).re)
    (hl : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (g z).re ≤ 0) (hm : g (-I) = -I) (hy : g (-1) = -1)
    (hp : g I = I) : EqOn g id (closedBall 0 1) := by
  obtain ⟨a, c, ha, -, hg⟩ := (hasWinding_one_of_two_arcs (hc.mono sphere_subset_closedBall) h1 hr
    hl hm hp).exists_eq_blaschke hc hd h1
  have key : ∀ z : ℂ, ‖z‖ = 1 → g z = z → c * (z - a) = z * (1 - conj a * z) := by
    intro z hz hgz
    have h := hg z (mem_closedBall_zero_iff.2 hz.le)
    rw [hgz, blaschke, mul_div_assoc', eq_div_iff (one_sub_conj_mul_ne_zero ha hz.le)] at h
    exact h.symm
  have e1 := key I (by simp) hp
  have e2 := key (-I) (by simp) hm
  have e3 := key (-1) (by simp) hy
  have hc1 : c = 1 := by
    have : (c - 1) * (2 * I) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by simp [I_ne_zero]))
  subst hc1
  have ha0 : a = 0 := by
    have h3 : conj a = a := by linear_combination e3
    have h4 : a + conj a = 0 := by linear_combination (-(1 : ℂ) / 2) * (e1 + e2) + conj a * I_mul_I
    rw [h3] at h4
    exact (mul_eq_zero.1 (by rw [two_mul]; exact h4 : (2 : ℂ) * a = 0)).resolve_left two_ne_zero
  subst ha0
  intro z hz
  simp [hg z hz, blaschke]

end FloerAnalysis

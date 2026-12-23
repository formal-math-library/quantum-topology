/-
Vector fields along a triangle in a surface that are tangent to its three sides.
-/
import Canon.Lemmas.FloerAnalysis.HS.BoundaryCone
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A small triangle is rigid

A function holomorphic on the disc and continuous on the closed disc, zero at `-i`, `-1`, `i`, whose
values on the three arcs between them lie on lines with continuous arguments that turn at the
three points as the sides of a triangle do, is zero.  So the linearised equation at a product of
small triangles has no kernel.

## Main results

* `FloerAnalysis.exists_entire_im_near`: boundary values of imaginary parts of entire functions
  are dense.
* `FloerAnalysis.eqOn_zero_of_tangent_triangle`: the rigidity.
-/

noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace FloerAnalysis

/-- Every continuous periodic function is uniformly near the imaginary part of an entire function
on the circle. -/
theorem exists_entire_im_near {q : ℝ → ℝ} {t₀ : ℝ} (hq : ContinuousOn q (Icc t₀ (t₀ + 2 * π)))
    (hper : q t₀ = q (t₀ + 2 * π)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      ∀ t ∈ Icc t₀ (t₀ + 2 * π), |(P (exp (t * I))).im - q t| ≤ ε := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set g : C(AddCircle (2 * π), ℂ) := ⟨AddCircle.liftIco (2 * π) t₀ fun t => (q t : ℂ),
    AddCircle.liftIco_continuous (by rw [hper]) (continuous_ofReal.comp_continuousOn hq)⟩
  have hg : g ∈ closure ((Submodule.span ℂ (range (fourier (T := 2 * π))) :
      Submodule ℂ C(AddCircle (2 * π), ℂ)) : Set C(AddCircle (2 * π), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  obtain ⟨f, hf, hfd⟩ := Metric.mem_closure_iff.1 hg ε hε
  have hrep : ∀ F ∈ Submodule.span ℂ (range (fourier (T := 2 * π))), ∃ A B : ℂ → ℂ,
      Differentiable ℂ A ∧ Differentiable ℂ B ∧
      ∀ t : ℝ, F (t : AddCircle (2 * π)) = A (exp (t * I)) + conj (B (exp (t * I))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have hexp : ∀ t : ℝ, fourier (T := 2 * π) n (t : AddCircle (2 * π)) =
          exp (t * I) ^ n := fun t => by
        rw [fourier_coe_apply, ← exp_int_mul]
        congr 1
        have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        push_cast
        field_simp
      rcases le_total 0 n with hn | hn
      · refine ⟨fun z => z ^ n.toNat, fun _ => 0, by fun_prop, by fun_prop, fun t => ?_⟩
        rw [hexp, map_zero, add_zero]
        dsimp only
        rw [← zpow_natCast, Int.toNat_of_nonneg hn]
      · refine ⟨fun _ => 0, fun z => z ^ (-n).toNat, by fun_prop, by fun_prop, fun t => ?_⟩
        rw [hexp, zero_add]
        dsimp only
        rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.2 hn),
          zpow_neg, ← inv_zpow, show conj (exp (t * I)) = (exp (t * I))⁻¹ by
            rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]]
        rw [inv_inv]
    | zero => exact ⟨fun _ => 0, fun _ => 0, by fun_prop, by fun_prop, fun t => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, B, hA, hB, h⟩ := hx
      obtain ⟨A', B', hA', hB', h'⟩ := hy
      exact ⟨A + A', B + B', hA.add hA', hB.add hB', fun t => by simp [h, h']; ring⟩
    | smul k x _ hx =>
      obtain ⟨A, B, hA, hB, h⟩ := hx
      exact ⟨fun z => k * A z, fun z => conj k * B z, hA.const_mul k, hB.const_mul _,
        fun t => by simp [h, mul_add]⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := hrep f hf
  refine ⟨fun z => I * (A z + B z), (hA.add hB).const_mul I, fun t ht => ?_⟩
  have hgt : g (t : AddCircle (2 * π)) = (q t : ℂ) := by
    simp only [g, ContinuousMap.coe_mk]
    rcases ht.2.lt_or_eq with h | h
    · rw [AddCircle.liftIco_coe_apply ⟨ht.1, h⟩]
    · rw [h, AddCircle.coe_add_period, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith [Real.pi_pos]⟩,
        hper]
  have h := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) (t : AddCircle (2 * π))).trans hfd.le
  rw [hgt, hAB, dist_eq_norm] at h
  refine le_trans ?_ ((abs_re_le_norm _).trans h)
  rw [abs_sub_comm]
  refine le_of_eq (congrArg _ ?_)
  simp [mul_im]

/-- The factor `(1 - z / v) ^ α` on the circle. -/
theorem one_sub_cpow_eq {v : ℂ} {τ t θ : ℝ} (hv : v = exp (τ * I)) (hθ : θ ∈ Icc 0 (2 * π))
    (ht : exp (t * I) = exp ((τ + θ : ℝ) * I)) {α : ℝ} (hα : 0 < α) :
    ∃ R : ℝ, 0 ≤ R ∧ (1 - exp (t * I) / v) ^ (α : ℂ) = R * exp ((α * ((θ - π) / 2) : ℝ) * I) := by
  set s : ℝ := 2 * Real.sin (θ / 2) with hs
  have hs0 : 0 ≤ s := mul_nonneg two_pos.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have hval : 1 - exp (t * I) / v = (s : ℂ) * exp (((θ - π) / 2 : ℝ) * I) := by
    rw [hv, ht, ← exp_sub, show ((τ + θ : ℝ) : ℂ) * I - (τ : ℂ) * I = (θ : ℂ) * I by
      push_cast; ring]
    have hsin := Real.sin_two_mul (θ / 2)
    have hcos := Real.cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hsin hcos
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    apply Complex.ext <;>
      simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im,
        exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_sub, hs] <;>
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring]
    · rw [Real.cos_sub_pi_div_two]
      linear_combination -hcos - h2
    · rw [Real.sin_sub_pi_div_two]
      linear_combination -hsin
  rcases hs0.lt_or_eq with h | h
  · refine ⟨s ^ α, Real.rpow_nonneg hs0 _, ?_⟩
    have hlog : log (1 - exp (t * I) / v) = Real.log s + (((θ - π) / 2 : ℝ) : ℂ) * I := by
      rw [hval, log_ofReal_mul h (exp_ne_zero _), log_exp]
      · simp; linarith [hθ.1, Real.pi_pos]
      · simp; linarith [hθ.2, Real.pi_pos]
    have hne : 1 - exp (t * I) / v ≠ 0 := by
      rw [hval]; exact mul_ne_zero (ofReal_ne_zero.2 h.ne') (exp_ne_zero _)
    rw [cpow_def_of_ne_zero hne, hlog, Real.rpow_def_of_pos h, ofReal_exp, ← exp_add]
    congr 1
    push_cast
    ring
  · refine ⟨0, le_rfl, ?_⟩
    rw [hval, ← h, ofReal_zero, zero_mul, zero_mul, zero_cpow (ofReal_ne_zero.2 hα.ne')]

/-- The function `z ↦ (1 - z / v) ^ α` is continuous on the closed disc, holomorphic inside, and has
modulus `‖z - v‖ ^ α`. -/
theorem one_sub_cpow_facts {v : ℂ} (hv : ‖v‖ = 1) {α : ℝ} (hα : 0 < α) :
    DiffContOnCl ℂ (fun z => (1 - z / v) ^ (α : ℂ)) (ball 0 1) ∧
      ∀ z, ‖(1 - z / v) ^ (α : ℂ)‖ = ‖z - v‖ ^ α := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  refine ⟨⟨?_, ?_⟩, fun z => ?_⟩
  · intro z hz
    refine (DifferentiableAt.cpow_const (by fun_prop) ?_).differentiableWithinAt
    refine Or.inl ?_
    have : (z / v).re < 1 := (re_le_norm _).trans_lt (by
      rw [norm_div, hv, div_one]; exact mem_ball_zero_iff.1 hz)
    simpa using this
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    intro z hz
    have hle : (z / v).re ≤ 1 := (re_le_norm _).trans (by
      rw [norm_div, hv, div_one]; exact mem_closedBall_zero_iff.1 hz)
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : 1 - z / v = 0
    · have h := continuousAt_cpow_zero_of_re_pos (z := (α : ℂ)) (by simpa using hα)
      exact ContinuousAt.comp_of_eq (g := fun x : ℂ × ℂ => x.1 ^ x.2)
        (f := fun w : ℂ => (1 - w / v, (α : ℂ))) h (by fun_prop) (by simp [h0])
    · refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
      rw [mem_slitPlane_iff]
      by_contra hs
      push Not at hs
      refine h0 (Complex.ext ?_ (by simpa using hs.2))
      simp at hs ⊢
      linarith
  · rw [norm_cpow_of_imp (by simp [hα.ne'])]
    simp [one_sub_div hv0, hv, norm_sub_rev]

/-- **Rigidity of a triangle.**  A holomorphic function on the disc that is zero at the three
vertices and whose boundary values lie on lines with the arguments `La`, `Lc`, `Lb` on the three
arcs vanishes, when the lines turn at the vertices as the sides of a triangle do. -/
theorem eqOn_zero_of_tangent_triangle {h : ℂ → ℂ} (hh : DiffContOnCl ℂ h (ball 0 1))
    {La Lb Lc : ℝ → ℝ} (hLa : ContinuousOn La (Icc (-(π / 2)) (π / 2)))
    (hLc : ContinuousOn Lc (Icc (π / 2) π)) (hLb : ContinuousOn Lb (Icc π (3 * π / 2)))
    (hsa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∃ r : ℝ, h (exp (t * I)) = r * exp (La t * I))
    (hsc : ∀ t ∈ Icc (π / 2) π, ∃ r : ℝ, h (exp (t * I)) = r * exp (Lc t * I))
    (hsb : ∀ t ∈ Icc π (3 * π / 2), ∃ r : ℝ, h (exp (t * I)) = r * exp (Lb t * I))
    {mx my mv : ℤ} (hx : Lb (3 * π / 2) - La (-(π / 2)) + mx * π ∈ Ioo 0 π)
    (hy : Lc π - Lb π + my * π ∈ Ioo 0 π) (hv : Lc (π / 2) - La (π / 2) + mv * π ∈ Ioo 0 π)
    (hm : mv = mx + my) : EqOn h 0 (closedBall 0 1) := by
  have hpi := Real.pi_pos
  set Dx := Lb (3 * π / 2) - La (-(π / 2)) + mx * π with hDx
  set Dy := Lc π - Lb π + my * π with hDy
  set Dv := Lc (π / 2) - La (π / 2) + mv * π with hDv
  set αx := 2 * (π - Dx) / π with hαx
  set αy := 2 * (π - Dy) / π with hαy
  set αv := 2 * Dv / π with hαv
  have hαx0 : 0 < αx := div_pos (by linarith [hx.2]) hpi
  have hαy0 : 0 < αy := div_pos (by linarith [hy.2]) hpi
  have hαv0 : 0 < αv := div_pos (by linarith [hv.1]) hpi
  -- the arguments of the factors and the function that remains
  set kb : ℝ := -2 * π * mv + 2 * π * (my - 1) with hkb
  set qa : ℝ → ℝ := fun t =>
    2 * t - 2 * La t - (αx * (t - π / 2) + αy * t + αv * (t + π / 2)) / 2 with hqa
  set qc : ℝ → ℝ := fun t => 2 * t - 2 * Lc t
    - (αx * (t - π / 2) + αy * t + αv * (t - 3 * π / 2)) / 2 - 2 * π * mv with hqc
  set qb : ℝ → ℝ := fun t => 2 * t - 2 * Lb t
    - (αx * (t - π / 2) + αy * (t - 2 * π) + αv * (t - 3 * π / 2)) / 2 + kb with hqb
  have hav : qa (π / 2) = qc (π / 2) := by
    simp only [hqa, hqc, hαv, hDv]; field_simp; ring
  have hcy : qc π = qb π := by
    simp only [hqc, hqb, hkb, hαy, hDy]; field_simp; ring
  have hbx : qa (-(π / 2)) = qb (3 * π / 2) := by
    simp only [hqa, hqb, hkb, hαx, hαy, hαv, hDx, hm]; field_simp; push_cast; ring
  set q : ℝ → ℝ := fun t => if t ≤ π / 2 then qa t else if t ≤ π then qc t else qb t with hq
  have hqA : EqOn q qa (Icc (-(π / 2)) (π / 2)) := fun t ht => if_pos ht.2
  have hqC : EqOn q qc (Icc (π / 2) π) := fun t ht => by
    rcases ht.1.lt_or_eq with h | h
    · simp only [hq, if_neg (not_le.2 h), if_pos ht.2]
    · subst h; simp only [hq, le_refl, if_true, hav]
  have hqB : EqOn q qb (Icc π (3 * π / 2)) := fun t ht => by
    rcases ht.1.lt_or_eq with h | h
    · simp only [hq, if_neg (not_le.2 (by linarith : π / 2 < t)), if_neg (not_le.2 h)]
    · subst h
      simp only [hq, if_neg (not_le.2 (by linarith : π / 2 < π)), le_refl, if_true, hcy]
  have hqc' : ContinuousOn q (Icc (-(π / 2)) (-(π / 2) + 2 * π)) := by
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring,
      ← Icc_union_Icc_eq_Icc (by linarith : -(π / 2) ≤ π) (by linarith : π ≤ 3 * π / 2),
      ← Icc_union_Icc_eq_Icc (by linarith : -(π / 2) ≤ π / 2) (by linarith : π / 2 ≤ π)]
    refine ((ContinuousOn.congr ?_ hqA).union_of_isClosed (ContinuousOn.congr ?_ hqC) isClosed_Icc
      isClosed_Icc).union_of_isClosed (ContinuousOn.congr ?_ hqB) (isClosed_Icc.union isClosed_Icc)
      isClosed_Icc
    all_goals simp only [hqa, hqc, hqb]; fun_prop
  have hα3 : 0 < min αx (min αy αv) := lt_min hαx0 (lt_min hαy0 hαv0)
  set ε := min (π / 8) (π * min αx (min αy αv) / 8) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨P, hPd, hPq⟩ := exists_entire_im_near hqc' (by
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, hqA (left_mem_Icc.2 (by linarith)),
      hqB (right_mem_Icc.2 (by linarith)), hbx]) hε
  have hcx : ‖(-I : ℂ)‖ = 1 := by simp
  have hcy' : ‖(-1 : ℂ)‖ = 1 := by simp
  have hcv : ‖I‖ = 1 := norm_I
  set N : ℂ → ℂ := fun z => h z ^ 2 * ((1 - z / (-I)) ^ (αx : ℂ) * (1 - z / (-1)) ^ (αy : ℂ) *
    (1 - z / I) ^ (αv : ℂ)) * exp (P z) with hN
  obtain ⟨hfx, hnx⟩ := one_sub_cpow_facts hcx hαx0
  obtain ⟨hfy, hny⟩ := one_sub_cpow_facts hcy' hαy0
  obtain ⟨hfv, hnv⟩ := one_sub_cpow_facts hcv hαv0
  have hNd : DiffContOnCl ℂ N (ball 0 1) :=
    ⟨(((hh.differentiableOn.pow 2).mul ((hfx.differentiableOn.mul hfy.differentiableOn).mul
      hfv.differentiableOn)).mul hPd.differentiableOn.cexp),
      (((hh.continuousOn.pow 2).mul ((hfx.continuousOn.mul hfy.continuousOn).mul
        hfv.continuousOn)).mul hPd.continuous.continuousOn.cexp)⟩
  -- the boundary values lie in the sector
  have hedge : ∀ (t : ℝ) (L θx θy θv : ℝ) (n : ℤ),
      (∃ r : ℝ, h (exp (t * I)) = r * exp (L * I)) → θx ∈ Icc 0 (2 * π) → θy ∈ Icc 0 (2 * π) →
      θv ∈ Icc 0 (2 * π) → exp (t * I) = exp ((-(π / 2) + θx : ℝ) * I) →
      exp (t * I) = exp ((π + θy : ℝ) * I) → exp (t * I) = exp ((π / 2 + θv : ℝ) * I) →
      t ∈ Icc (-(π / 2)) (-(π / 2) + 2 * π) →
      q t = 2 * t - 2 * L - (αx * (θx - π) + αy * (θy - π) + αv * (θv - π)) / 2 + n * (2 * π) →
      ∃ R ω : ℝ, 0 ≤ R ∧ |ω| ≤ ε ∧ N (exp (t * I)) / exp (t * I) ^ 2 = R * exp (ω * I) := by
    intro t L θx θy θv n ⟨r, hr⟩ hθx hθy hθv htx hty htv ht hqt
    obtain ⟨Rx, hRx, hX⟩ := one_sub_cpow_eq (v := -I) (τ := -(π / 2)) (by
      rw [ofReal_neg, neg_mul, exp_neg]; push_cast; rw [exp_pi_div_two_mul_I, inv_I]) hθx htx hαx0
    obtain ⟨Ry, hRy, hY⟩ := one_sub_cpow_eq (v := -1) (τ := π) exp_pi_mul_I.symm hθy hty hαy0
    obtain ⟨Rv, hRv, hV⟩ := one_sub_cpow_eq (v := I) (τ := π / 2)
      (by push_cast; exact exp_pi_div_two_mul_I.symm) hθv htv hαv0
    refine ⟨r ^ 2 * (Rx * Ry * Rv) * Real.exp (P (exp (t * I))).re,
      (P (exp (t * I))).im - q t, by positivity, hPq t ht, ?_⟩
    have hexpP : exp (P (exp (t * I))) = (Real.exp (P (exp (t * I))).re : ℂ) *
        exp (((P (exp (t * I))).im : ℂ) * I) := by
      rw [ofReal_exp, ← exp_add, re_add_im]
    simp only [hN]
    rw [hr, hX, hY, hV, hexpP, div_eq_iff (pow_ne_zero 2 (exp_ne_zero _)), mul_pow, ← exp_nat_mul,
      ← exp_nat_mul]
    have key : exp (((2 : ℕ) : ℂ) * (L * I)) * (exp ((αx * ((θx - π) / 2) : ℝ) * I) *
        exp ((αy * ((θy - π) / 2) : ℝ) * I) * exp ((αv * ((θv - π) / 2) : ℝ) * I)) *
        exp (((P (exp (t * I))).im : ℂ) * I) =
        exp (((P (exp (t * I))).im - q t : ℝ) * I) * exp (((2 : ℕ) : ℂ) * (t * I)) := by
      simp only [← exp_add]
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨n, by rw [hqt]; push_cast; ring⟩
    simp only [ofReal_mul, ofReal_pow, ← mul_assoc] at key ⊢
    linear_combination ((r : ℂ) ^ 2 * ((Rx : ℂ) * Ry * Rv) *
      (Real.exp (P (exp (t * I))).re : ℂ)) * key
  have hcone : ∀ z : ℂ, ‖z‖ = 1 →
      ∃ R ω : ℝ, 0 ≤ R ∧ |ω| ≤ ε ∧ N z / z ^ 2 = R * exp (ω * I) := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (-(π / 2)) (3 * π / 2), exp (t * I) = z := by
      have hz' : exp (arg z * I) = z := by
        have := norm_mul_exp_arg_mul_I z
        rwa [hz, ofReal_one, one_mul] at this
      by_cases h : -(π / 2) ≤ arg z
      · exact ⟨arg z, ⟨h, by linarith [arg_le_pi z]⟩, hz'⟩
      · refine ⟨arg z + 2 * π, ⟨by linarith [neg_pi_lt_arg z], by linarith⟩, ?_⟩
        push_cast
        rw [add_mul, exp_add, hz', exp_two_pi_mul_I, mul_one]
    have hper : ∀ s : ℝ, exp ((s + 2 * π : ℝ) * I) = exp (s * I) := fun s => by
      push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    have ht' : t ∈ Icc (-(π / 2)) (-(π / 2) + 2 * π) := ⟨ht.1, by linarith [ht.2]⟩
    rcases le_total t (π / 2) with h1 | h1
    · refine hedge t (La t) (t + π / 2) (t + π) (t + 3 * π / 2) 0 (hsa t ⟨ht.1, h1⟩)
        ⟨by linarith [ht.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩
        ⟨by linarith [ht.1], by linarith⟩ (by congr 2; push_cast; ring)
        (by rw [← hper t]; congr 2; push_cast; ring) (by rw [← hper t]; congr 2; push_cast; ring) ht' ?_
      rw [hqA ⟨ht.1, h1⟩, hqa]; push_cast; ring
    rcases le_total t π with h2 | h2
    · refine hedge t (Lc t) (t + π / 2) (t + π) (t - π / 2) (-mv) (hsc t ⟨h1, h2⟩)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by congr 2; push_cast; ring) (by rw [← hper t]; congr 2; push_cast; ring)
        (by congr 2; push_cast; ring) ht' ?_
      rw [hqC ⟨h1, h2⟩, hqc]; push_cast; ring
    · refine hedge t (Lb t) (t + π / 2) (t - π) (t - π / 2) (-mv + my - 1) (hsb t ⟨h2, ht.2⟩)
        ⟨by linarith, by linarith [ht.2]⟩ ⟨by linarith, by linarith [ht.2]⟩
        ⟨by linarith, by linarith [ht.2]⟩
        (by congr 2; push_cast; ring) (by congr 2; push_cast; ring)
        (by congr 2; push_cast; ring) ht' ?_
      rw [hqB ⟨h2, ht.2⟩, hqb, hkb]; push_cast; ring
  -- the decay at the vertices
  have hclos : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => h z ^ 2 * exp (P z))
    (((hclos ▸ hh.continuousOn).pow 2).mul hPd.continuous.continuousOn.cexp)
  set α := min αx (min αy αv) with hα
  set M := (2 : ℝ) ^ αx * 2 ^ αy * 2 ^ αv with hM
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 (mem_closedBall_self zero_le_one))
  have hdec : ∀ w : ℂ, (w = -I ∨ w = -1 ∨ w = I) → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖N z‖ ≤ H * M * 2 ^ (αx + αy + αv) * ‖z - w‖ ^ α := by
    intro w hw z hz
    have hd : ∀ v : ℂ, ‖v‖ = 1 → ‖z - v‖ ≤ 2 := fun v hv' => (norm_sub_le _ _).trans (by
      rw [hv']; linarith [mem_closedBall_zero_iff.1 hz])
    have hNz : ‖N z‖ ≤ H * (‖z - -I‖ ^ αx * ‖z - -1‖ ^ αy * ‖z - I‖ ^ αv) := by
      have e : ‖N z‖ = ‖h z ^ 2 * exp (P z)‖ *
          (‖z - -I‖ ^ αx * ‖z - -1‖ ^ αy * ‖z - I‖ ^ αv) := by
        simp only [hN, norm_mul, hnx, hny, hnv]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (hH z hz) (by positivity)
    have hone : ∀ {v : ℂ} {β : ℝ}, ‖v‖ = 1 → 0 ≤ β → ‖z - v‖ ^ β ≤ 2 ^ β := fun hv' hβ =>
      Real.rpow_le_rpow (norm_nonneg _) (hd _ hv') hβ
    have hmin : ∀ {v : ℂ} {β : ℝ}, ‖v‖ = 1 → α ≤ β →
        ‖z - v‖ ^ β ≤ 2 ^ β * ‖z - v‖ ^ α := fun {v β} hv' hαβ => by
      rw [show ‖z - v‖ ^ β = ‖z - v‖ ^ (β - α) * ‖z - v‖ ^ α by
        rw [← Real.rpow_add' (norm_nonneg _) (by linarith), sub_add_cancel]]
      refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (norm_nonneg _) (hd _ hv')
        (sub_nonneg.2 hαβ)).trans ?_) (Real.rpow_nonneg (norm_nonneg _) _)
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    refine hNz.trans ?_
    have h2 : (1 : ℝ) ≤ 2 ^ (αx + αy + αv) := Real.one_le_rpow one_le_two (by linarith)
    calc H * (‖z - -I‖ ^ αx * ‖z - -1‖ ^ αy * ‖z - I‖ ^ αv)
        ≤ H * (M * ‖z - w‖ ^ α) := by
          refine mul_le_mul_of_nonneg_left ?_ hH0
          have hmulle : ∀ {a b c a' b' c' : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ a' → b ≤ b' → c ≤ c' →
              a * b * c ≤ a' * b' * c' := fun ha hb hc ha' hb' hc' =>
            mul_le_mul (mul_le_mul ha' hb' hb (ha.trans ha')) hc' hc
              (mul_nonneg (ha.trans ha') (hb.trans hb'))
          rcases hw with rfl | rfl | rfl
          · refine (hmulle (by positivity) (by positivity) (by positivity)
              (hmin hcx (min_le_left _ _)) (hone hcy' hαy0.le) (hone hcv hαv0.le)).trans_eq ?_
            rw [hM]; ring
          · refine (hmulle (by positivity) (by positivity) (by positivity) (hone hcx hαx0.le)
              (hmin hcy' ((min_le_right _ _).trans (min_le_left _ _)))
              (hone hcv hαv0.le)).trans_eq ?_
            rw [hM]; ring
          · refine (hmulle (by positivity) (by positivity) (by positivity) (hone hcx hαx0.le)
              (hone hcy' hαy0.le)
              (hmin hcv ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq ?_
            rw [hM]; ring
      _ = H * M * 1 * ‖z - w‖ ^ α := by ring
      _ ≤ _ := by gcongr
  have hαle : 4 * ε < π * α := by
    have : ε ≤ π * α / 8 := min_le_right _ _
    have : 0 < π * α := mul_pos hpi hα3
    linarith
  have hne : ∀ {x y : ℂ}, (x.re ≠ y.re ∨ x.im ≠ y.im) → x ≠ y := fun hxy e => by
    subst e; simp at hxy
  have hN0 := eqOn_zero_of_cone hNd hε ((min_le_left _ _).trans_lt (by linarith)) hcone hcx hcy'
    hcv (hne (by simp)) (hne (by norm_num)) (hne (by simp)) hαle
    (hdec _ (Or.inl rfl)) (hdec _ (Or.inr (Or.inl rfl))) (hdec _ (Or.inr (Or.inr rfl)))
  refine EqOn.of_subset_closure (fun z hz => ?_) (hclos ▸ hh.continuousOn) continuousOn_const
    ball_subset_closedBall hclos.symm.subset
  have hzero := hN0 (ball_subset_closedBall hz)
  have hfac : ∀ {v : ℂ} {β : ℝ}, ‖v‖ = 1 → (∀ w, ‖(1 - w / v) ^ (β : ℂ)‖ = ‖w - v‖ ^ β) →
      (1 - z / v) ^ (β : ℂ) ≠ 0 := fun {v β} hv' hn h0 => by
    have h1 := hn z
    rw [h0, norm_zero] at h1
    have hpos : 0 < ‖z - v‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by
      rw [e, mem_ball_zero_iff, hv'] at hz; exact lt_irrefl _ hz)
    exact (Real.rpow_pos_of_pos hpos β).ne h1
  by_contra hz0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) (mul_ne_zero
    (mul_ne_zero (hfac hcx hnx) (hfac hcy' hny)) (hfac hcv hnv))) (exp_ne_zero _) hzero

end FloerAnalysis

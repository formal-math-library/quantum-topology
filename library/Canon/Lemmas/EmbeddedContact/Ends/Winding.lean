/-
Winding numbers of eigenvectors and the Conley–Zehnder index of a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Loops
import Canon.Lemmas.Manifold3.ConleyZehnder
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Winding numbers and the Conley–Zehnder index

The eigenvectors of the operator `-i d/dt - S` on loops solve the linear equation
`x' = i (S + μ) x`, where `μ` is the eigenvalue.  The argument of a solution does not overtake that
of a solution for a larger eigenvalue, as the derivative of the cross product of two solutions is
the difference of the eigenvalues times the inner product.  The linearised flow consists of the
solutions with `μ = 0`, so that the winding numbers of the eigenvectors give bounds for its
Conley–Zehnder index.

## Main results

* `EmbeddedContact.Ends.argument_le`, `EmbeddedContact.Ends.argument_lt`: comparison of arguments.
* `EmbeddedContact.Ends.two_mul_le_conleyZehnderIndex`: the bounds for the index.
-/

open Complex Filter Manifold3 Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} {x y : ℝ → ℂ} {μ ν a b : ℝ} {φ ψ : ℝ → ℝ}

/-- An eigenvector of the operator solves a linear equation. -/
theorem hasDerivAt_eigenvector (hS : IsSymmetricLoop S) {e : loops}
    (he : loopOperator hS e = μ • e) (t : ℝ) :
    HasDerivAt (e : ℝ → ℂ) (I * (S t ((e : ℝ → ℂ) t) + μ * (e : ℝ → ℂ) t)) t := by
  have h := congrArg (fun f : loops => (f : ℝ → ℂ) t) he
  simp only [loopOperator_apply, Submodule.coe_smul, Pi.smul_apply, real_smul] at h
  refine (differentiable_loop e t).hasDerivAt.congr_deriv ?_
  linear_combination I * h + deriv (e : ℝ → ℂ) t * I_mul_I

/-- A solution that vanishes somewhere vanishes everywhere. -/
theorem eq_zero_of_apply_eq_zero (hS : IsSymmetricLoop S)
    (hx : ∀ t, HasDerivAt x (I * (S t (x t) + μ * x t)) t) {t : ℝ} (ht : x t = 0) : x = 0 := by
  let A (t : ℝ) : ℂ →L[ℝ] ℂ := I • (S t + μ • ContinuousLinearMap.id ℝ ℂ)
  have hA : Function.Periodic A 1 := fun t => by simp only [A, hS.periodic t]
  obtain ⟨C, hC⟩ := (hA.isBounded_of_continuous one_ne_zero
    ((hS.contDiff.continuous.add continuous_const).const_smul I)).exists_norm_le
  refine ODE_solution_unique_univ (v := fun t => A t) (s := fun _ => univ) (t₀ := t)
    (K := C.toNNReal) (fun t => ?_) (fun t => ⟨(hx t).congr_deriv ?_, trivial⟩)
    (fun t => ⟨(hasDerivAt_const t (0 : ℂ)).congr_deriv ?_, trivial⟩) ht
  · exact ((A t).lipschitz.weaken
      (NNReal.le_toNNReal_of_coe_le (hC _ (mem_range_self t)))).lipschitzOnWith
  · simp [A, mul_add]
  · simp

/-- The derivative of the cross product of two solutions. -/
theorem hasDerivAt_cross (hS : IsSymmetricLoop S) {t : ℝ}
    (hx : HasDerivAt x (I * (S t (x t) + μ * x t)) t)
    (hy : HasDerivAt y (I * (S t (y t) + ν * y t)) t) :
    HasDerivAt (fun t => cross (y t) (x t)) ((μ - ν) * ⟪y t, x t⟫) t := by
  have h := hS.inner_apply t (y t) (x t)
  have hre {z : ℝ → ℂ} {z' : ℂ} (hz : HasDerivAt z z' t) : HasDerivAt (fun t => (z t).re) z'.re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him {z : ℝ → ℂ} {z' : ℂ} (hz : HasDerivAt z z' t) : HasDerivAt (fun t => (z t).im) z'.im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t hz
  simp only [cross_eq]
  refine (((hre hy).mul (him hx)).sub ((him hy).mul (hre hx))).congr_deriv ?_
  simp [Complex.inner] at h ⊢
  linear_combination -h

theorem inner_exp (r s a b : ℝ) :
    ⟪(r : ℂ) * exp (a * I), (s : ℂ) * exp (b * I)⟫ = r * s * Real.cos (b - a) := by
  simp [Complex.inner, exp_re, exp_im, Real.cos_sub]
  ring

/-- The argument of a solution does not overtake that of a solution for a larger eigenvalue. -/
theorem argument_le (hS : IsSymmetricLoop S) (hμ : μ ≤ ν)
    (hx : ∀ t, HasDerivAt x (I * (S t (x t) + μ * x t)) t)
    (hy : ∀ t, HasDerivAt y (I * (S t (y t) + ν * y t)) t)
    (hφ : ContinuousOn φ (Icc a b))
    (hφx : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ x t = (r : ℂ) * exp (φ t * I))
    (hψ : ContinuousOn ψ (Icc a b))
    (hψy : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ y t = (r : ℂ) * exp (ψ t * I))
    (h : φ a ≤ ψ a) (hab : a ≤ b) : φ b ≤ ψ b := by
  by_contra! hb
  obtain ⟨T, ⟨hT, hle⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hφ hψ) (sep_subset _ _)).exists_isGreatest
      ⟨a, left_mem_Icc.2 hab, h⟩
  have hTb : T < b := hT.2.lt_of_ne fun h => by subst h; exact hb.not_ge hle
  have hlt (t : ℝ) (ht : t ∈ Ioc T b) : ψ t < φ t := by
    by_contra! h
    exact ht.1.not_ge (hmax ⟨⟨hT.1.trans ht.1.le, ht.2⟩, h⟩)
  have hsub : Ioc T b ⊆ Icc a b := fun t ht => ⟨hT.1.trans ht.1.le, ht.2⟩
  have heq : φ T = ψ T := hle.antisymm <| ContinuousWithinAt.closure_le
    (by rw [closure_Ioc hTb.ne]; exact left_mem_Icc.2 hTb.le) ((hψ T hT).mono hsub)
    ((hφ T hT).mono hsub) fun t ht => (hlt t ht).le
  have hev : {t | φ t - ψ t < Real.pi / 2} ∈ 𝓝[Icc a b] T :=
    ((hφ.sub hψ) T hT).eventually_lt_const (by simp [heq, Real.pi_pos])
  obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (Filter.inter_mem (Ioc_mem_nhdsGT hTb) (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hTb) hsub) hev))
  have hanti : AntitoneOn (fun t => cross (y t) (x t)) (Icc T c) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T c)
      (fun t _ => (hasDerivAt_cross hS (hx t) (hy t)).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_cross hS (hx t) (hy t)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hts := hcs (Ioo_subset_Ioc_self ht)
    obtain ⟨r, hr, er⟩ := hφx t (hsub hts.1)
    obtain ⟨s, hs, es⟩ := hψy t (hsub hts.1)
    rw [er, es, inner_exp]
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := φ t - ψ t)
      (by linarith [hlt t hts.1, Real.pi_pos]) (le_of_lt hts.2)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hcc := hcs (right_mem_Ioc.2 hc)
  have := hanti (left_mem_Icc.2 (le_of_lt hc)) (right_mem_Icc.2 (le_of_lt hc)) (le_of_lt hc)
  obtain ⟨r, hr, er⟩ := hφx c (hsub hcc.1)
  obtain ⟨s, hs, es⟩ := hψy c (hsub hcc.1)
  obtain ⟨r', hr', er'⟩ := hφx T hT
  obtain ⟨s', hs', es'⟩ := hψy T hT
  simp only [er, es, er', es', cross_exp, heq, sub_self, Real.sin_zero, mul_zero] at this
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := φ c - ψ c) (by linarith [hlt c hcc.1])
    (by have := hcc.2; simp only [mem_ofPred_eq] at this; linarith [Real.pi_pos])
  exact this.not_gt (by positivity)

/-- The argument of a solution falls behind that of a solution for a larger eigenvalue. -/
theorem argument_lt (hS : IsSymmetricLoop S) (hμ : μ < ν)
    (hx : ∀ t, HasDerivAt x (I * (S t (x t) + μ * x t)) t)
    (hy : ∀ t, HasDerivAt y (I * (S t (y t) + ν * y t)) t)
    (hφ : ContinuousOn φ (Icc a b))
    (hφx : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ x t = (r : ℂ) * exp (φ t * I))
    (hψ : ContinuousOn ψ (Icc a b))
    (hψy : ∀ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ y t = (r : ℂ) * exp (ψ t * I))
    (h : φ a ≤ ψ a) (hab : a < b) : φ b < ψ b := by
  have hle (t : ℝ) (ht : t ∈ Icc a b) : φ t ≤ ψ t :=
    have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    argument_le hS hμ.le hx hy (hφ.mono hs) (fun s h => hφx s (hs h)) (hψ.mono hs)
      (fun s h => hψy s (hs h)) h ht.1
  have hb := right_mem_Icc.2 hab.le
  refine (hle b hb).lt_of_ne fun heq => ?_
  have hd := hasDerivAt_cross hS (hx b) (hy b)
  obtain ⟨r, hr, er⟩ := hφx b hb
  obtain ⟨s, hs, es⟩ := hψy b hb
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg (x₀ := b)
    (f := fun t => cross (y t) (x t))
    (by
      rw [hd.deriv, er, es, inner_exp, heq, sub_self, Real.cos_zero, mul_one]
      exact mul_neg_of_neg_of_pos (by linarith) (by positivity))
    (by simp only [er, es, cross_exp, heq, sub_self, Real.sin_zero, mul_zero])
  have hev : ∀ᶠ t in 𝓝[Icc a b] b, -Real.pi < φ t - ψ t :=
    ((hφ.sub hψ) b hb).eventually_const_lt (by simp [heq, Real.pi_pos])
  have hIco : Ico a b ∈ 𝓝[<] b := Ico_mem_nhdsLT hab
  obtain ⟨t, ht, htf, hte⟩ := (Filter.nonempty_of_mem (Filter.inter_mem hIco (Filter.inter_mem
    (nhdsWithin_le_nhds hsign) (nhdsWithin_le_of_mem
      (mem_of_superset hIco Ico_subset_Icc_self) hev))))
  obtain ⟨r, hr, er⟩ := hφx t (Ico_subset_Icc_self ht)
  obtain ⟨s, hs, es⟩ := hψy t (Ico_subset_Icc_self ht)
  have hpos : 0 < cross (y t) (x t) := by
    rw [← sign_eq_one_iff, htf, sign_eq_one_iff]
    linarith [ht.2]
  rw [er, es, cross_exp] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hle t (Ico_subset_Icc_self ht)])
      (le_of_lt hte)))

/-- Eigenvectors vanish nowhere. -/
theorem eigenvector_ne_zero (hS : IsSymmetricLoop S) {e : loops} (he0 : e ≠ 0)
    (he : loopOperator hS e = μ • e) (t : ℝ) : (e : ℝ → ℂ) t ≠ 0 := fun h =>
  he0 (Subtype.ext (eq_zero_of_apply_eq_zero hS (hasDerivAt_eigenvector hS he) h))

/-- The arguments of an eigenvector. -/
theorem exists_pos_eigenvector (hS : IsSymmetricLoop S) {e : loops} (he0 : e ≠ 0)
    (he : loopOperator hS e = μ • e)
    (hφ : ∀ t, (e : ℝ → ℂ) t = ‖(e : ℝ → ℂ) t‖ * exp (2 * Real.pi * φ t * I)) (m : ℤ) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ (e : ℝ → ℂ) t = (r : ℂ) * exp ((2 * Real.pi * (φ t + m) : ℝ) * I) := by
  refine ⟨‖(e : ℝ → ℂ) t‖, norm_pos_iff.2 (eigenvector_ne_zero hS he0 he t), ?_⟩
  have h : ((2 * Real.pi * (φ t + m) : ℝ) : ℂ) * I =
      2 * Real.pi * φ t * I + m * (2 * Real.pi * I) := by push_cast; ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  exact hφ t

/-- The argument is unique up to full turns. -/
theorem exists_int_of_mul_exp_eq {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r : ℂ) * exp ((2 * Real.pi * a : ℝ) * I) = s * exp ((b : ℝ) * I)) :
    ∃ n : ℤ, 2 * Real.pi * (a + n) = b := by
  have hrs := congrArg norm h
  simp only [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg hs.le, mul_one] at hrs
  rw [hrs] at h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (ofReal_ne_zero.2 hs.ne') h.symm)
  refine ⟨n, ?_⟩
  have h2 : ((2 * Real.pi * (a + n) : ℝ) : ℂ) = b := mul_right_cancel₀ I_ne_zero (by
    rw [hn]
    push_cast
    ring)
  exact mod_cast h2

/-- If a vector turns by more than `k` the index is at least `2k`, and if it turns by less than `k`
the index is at most `2k`. -/
theorem two_mul_le_conleyZehnderIndex_of_lt_turns {Φ : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn Φ (Icc 0 T)) (hinj : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) {v : ℂ}
    (hv : v ≠ 0) {k : ℤ} :
    (k < turns Φ T v → 2 * k ≤ conleyZehnderIndex Φ T) ∧
      (turns Φ T v < k → conleyZehnderIndex Φ T ≤ 2 * k) := by
  set s := turns Φ T '' Metric.sphere (0 : ℂ) 1 with hs
  have hnear : ∀ x ∈ s, |x - turns Φ T v| < 1 / 2 := by
    rintro _ ⟨w, hw, rfl⟩
    exact abs_turns_sub_turns_lt hT hc hinj (Metric.ne_of_mem_sphere hw one_ne_zero) hv
  have hmem : turns Φ T v ∈ s :=
    ⟨(‖v‖⁻¹ : ℝ) • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv),
      turns_smul hT hc (fun t ht h => hv (hinj t ht (h.trans (map_zero _).symm)))
        (inv_ne_zero (norm_ne_zero_iff.2 hv))⟩
  have hlo : turns Φ T v - 1 / 2 ≤ sInf s :=
    le_csInf ⟨_, hmem⟩ fun x hx => by linarith [(abs_lt.1 (hnear x hx)).1]
  have hhi : sSup s ≤ turns Φ T v + 1 / 2 :=
    csSup_le ⟨_, hmem⟩ fun x hx => by linarith [(abs_lt.1 (hnear x hx)).2]
  have hlo' : sInf s ≤ turns Φ T v := csInf_le
    ⟨turns Φ T v - 1 / 2, fun x hx => by linarith [(abs_lt.1 (hnear x hx)).1]⟩ hmem
  have hhi' : turns Φ T v ≤ sSup s := le_csSup
    ⟨turns Φ T v + 1 / 2, fun x hx => by linarith [(abs_lt.1 (hnear x hx)).2]⟩ hmem
  rw [conleyZehnderIndex, ← hs]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : k - 1 ≤ ⌊sInf s⌋ := Int.le_floor.2 (by push_cast; linarith)
    have h2 : k < ⌈sSup s⌉ := Int.lt_ceil.2 (by linarith)
    lia
  · have h1 : ⌊sInf s⌋ < k := Int.floor_lt.2 (by linarith)
    have h2 : ⌈sSup s⌉ ≤ k + 1 := Int.ceil_le.2 (by push_cast; linarith)
    lia

/-- The vectors moved by the linearised flow are the solutions for the eigenvalue zero. -/
theorem hasDerivAt_flow_apply {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t => Φ t z) (I * (S t (Φ t z) + (0 : ℝ) * Φ t z)) t :=
  ((hΦ t).clm_apply (hasDerivAt_const t z)).congr_deriv (by simp)

theorem injective_flow (hS : IsSymmetricLoop S) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)
    (t : ℝ) : Function.Injective (Φ t) := (injective_iff_map_eq_zero _).2 fun z hz => by
  simpa [h0] using congrFun (eq_zero_of_apply_eq_zero hS (hasDerivAt_flow_apply hΦ z) hz) 0

/-- **Winding numbers and the Conley–Zehnder index.**  For the winding number `k` of an eigenvector
the index is at least `2k` if the eigenvalue is negative and at most `2k` if it is positive. -/
theorem two_mul_le_conleyZehnderIndex (hS : IsSymmetricLoop S) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) {e : loops} (he : e ≠ 0) {μ : ℝ}
    (hμ : loopOperator hS e = μ • e) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφe : ∀ t, (e : ℝ → ℂ) t = ‖(e : ℝ → ℂ) t‖ * exp (2 * Real.pi * φ t * I)) {k : ℤ}
    (hk : φ 1 - φ 0 = k) :
    (μ < 0 → 2 * k ≤ conleyZehnderIndex Φ 1) ∧
      (0 < μ → conleyZehnderIndex Φ 1 ≤ 2 * k) := by
  have hd := hasDerivAt_flow_apply hΦ
  have hinj := injective_flow hS h0 hΦ
  have hc : ContinuousOn Φ (Icc 0 1) := fun t _ => (hΦ t).continuousAt.continuousWithinAt
  have hv := eigenvector_ne_zero hS he hμ 0
  obtain ⟨ψ, hψ, hψΦ⟩ := exists_argument zero_le_one hc fun t _ h =>
    hv (hinj t (h.trans (map_zero _).symm))
  obtain ⟨r, hr, her⟩ := exists_pos_eigenvector hS he hμ hφe 0 0
  obtain ⟨s, hs, hes⟩ := hψΦ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨n, hn⟩ := exists_int_of_mul_exp_eq hr hs (her.symm.trans (by simpa [h0] using hes))
  simp only [Int.cast_zero, add_zero] at hn
  have hturns : turns Φ 1 ((e : ℝ → ℂ) 0) = (ψ 1 - ψ 0) / (2 * Real.pi) :=
    turns_eq zero_le_one hψ hψΦ
  have hle := two_mul_le_conleyZehnderIndex_of_lt_turns zero_le_one hc (fun t _ => hinj t) hv
    (k := k)
  rw [hturns, ← hk, lt_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, ← hn] at hle
  refine ⟨fun h => hle.1 ?_, fun h => hle.2 ?_⟩
  · have := argument_lt hS h (hasDerivAt_eigenvector hS hμ) (hd ((e : ℝ → ℂ) 0))
      (φ := fun t => 2 * Real.pi * (φ t + n)) (by fun_prop)
      (fun t _ => exists_pos_eigenvector hS he hμ hφe n t) hψ hψΦ hn.le zero_lt_one
    linarith
  · have := argument_lt hS h (hd ((e : ℝ → ℂ) 0)) (hasDerivAt_eigenvector hS hμ)
      hψ hψΦ (ψ := fun t => 2 * Real.pi * (φ t + n)) (by fun_prop)
      (fun t _ => exists_pos_eigenvector hS he hμ hφe n t) hn.ge zero_lt_one
    linarith

end EmbeddedContact.Ends

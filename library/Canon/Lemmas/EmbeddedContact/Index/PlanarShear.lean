/-
The Conley–Zehnder index in frames whose second vector is arbitrary.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlanarIndex

/-!
# The Conley–Zehnder index and the second vector of the frame

The Conley–Zehnder index of a closed orbit in a positive frame depends only on the first vector of
the frame.

## Main result

* `EmbeddedContact.conleyZehnderIndex_eq_of_apply_eq`
-/

open Complex EmbeddedContact.Ends Manifold3 Set

noncomputable section

namespace EmbeddedContact

/-- The argument of `cos x + b sin x`. -/
private def shearArgument (b : ℂ) (x : ℝ) : ℝ :=
  x + arg ((Real.cos x + Real.sin x * b) * exp (-(x * I)))

private theorem mul_exp_mem_slitPlane {b : ℂ} (hb : 0 < b.im) (x : ℝ) :
    (Real.cos x + Real.sin x * b) * exp (-(x * I)) ∈ slitPlane := by
  have h1 : exp (-(x * I)) = Real.cos x - Real.sin x * I := by
    rw [← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]
    ring
  rw [h1, mem_slitPlane_iff]
  by_contra! h
  obtain ⟨h2, h3⟩ := h
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
    at h2 h3
  have h4 := Real.sin_sq_add_cos_sq x
  rcases eq_or_ne (Real.sin x) 0 with h5 | h5
  · rw [h5] at h2 h4
    nlinarith
  · have h6 : Real.cos x * (b.im - 1) - Real.sin x * b.re = 0 :=
      mul_left_cancel₀ h5 (by linear_combination h3)
    exact hb.not_ge (by linear_combination h2 + Real.cos x * h6 - b.im * h4)

private theorem exists_eq_mul_exp_shearArgument {b : ℂ} (hb : 0 < b.im) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ Real.cos x + Real.sin x * b = r * exp (shearArgument b x * I) := by
  have h0 := mul_exp_mem_slitPlane hb x
  rw [shearArgument]
  generalize hw : (Real.cos x + Real.sin x * b) * exp (-(x * I)) = w at h0 ⊢
  refine ⟨‖w‖, norm_pos_iff.2 (slitPlane_ne_zero h0), ?_⟩
  rw [ofReal_add, add_mul, exp_add, mul_left_comm, norm_mul_exp_arg_mul_I, ← hw, mul_left_comm,
    ← exp_add, add_neg_cancel, exp_zero, mul_one]

private theorem shearArgument_add (b : ℂ) (x : ℝ) (n : ℤ) :
    shearArgument b (x + n * (2 * Real.pi)) = shearArgument b x + n * (2 * Real.pi) := by
  have h : -(((x + n * (2 * Real.pi) : ℝ) : ℂ) * I) = -(x * I) + (-n : ℤ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [shearArgument, shearArgument, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, h,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  ring

private theorem continuousOn_shearArgument {X : Type*} [TopologicalSpace X] {s : Set X} {b : X → ℂ}
    {x : X → ℝ} (hb : ContinuousOn b s) (hx : ContinuousOn x s) (h0 : ∀ p ∈ s, 0 < (b p).im) :
    ContinuousOn (fun p => shearArgument (b p) (x p)) s :=
  hx.add (ContinuousOn.comp (t := slitPlane) (fun _ h => (continuousAt_arg h).continuousWithinAt)
    (by fun_prop) fun p hp => mul_exp_mem_slitPlane (h0 p hp) _)

private theorem eq_zero_of_re_add_im_mul {b z : ℂ} (hb : 0 < b.im) (h : z.re + z.im * b = 0) :
    z = 0 := by
  have h1 : z.im = 0 := by simpa [hb.ne'] using congrArg im h
  exact Complex.ext (by simpa [h1] using congrArg re h) h1

/-- The order of the arguments. -/
private theorem shearArgument_le_iff {b : ℂ} (hb : 0 < b.im) (x y : ℝ) :
    shearArgument b x ≤ shearArgument b y ↔ x ≤ y := by
  let B (u : ℝ) : ℂ := ⟨u * b.re, Real.exp (u * Real.log b.im)⟩
  have hB (u : ℝ) : 0 < (B u).im := Real.exp_pos _
  have hBc : Continuous B := by
    have h (u : ℝ) : B u = (u * b.re : ℝ) + (Real.exp (u * Real.log b.im) : ℝ) * I :=
      mk_eq_add_mul_I _ _
    simp only [funext h]
    fun_prop
  let Φ (u : ℝ) : ℂ →L[ℝ] ℂ := reCLM.smulRight (1 : ℂ) + imCLM.smulRight (B u)
  have hΦ (u : ℝ) : Function.Injective (Φ u) := (injective_iff_map_eq_zero _).2 fun z hz =>
    eq_zero_of_re_add_im_mul (hB u) (by simpa [Φ] using hz)
  have h0 (x : ℝ) : shearArgument (B 0) x = x := by
    have h : B 0 = I := by simp [B, Complex.ext_iff]
    rw [shearArgument, h, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_add, add_neg_cancel, exp_zero,
      arg_one, add_zero]
  have h1 (x : ℝ) : shearArgument (B 1) x = shearArgument b x := by
    simp [B, Real.exp_log hb]
  have h2 (x : ℝ) : Continuous fun u => shearArgument (B u) x :=
    continuousOn_univ.1 (continuousOn_shearArgument hBc.continuousOn continuousOn_const
      fun u _ => hB u)
  have h3 (x u : ℝ) : ∃ r : ℝ, 0 < r ∧ Φ u (exp (x * I)) = r * exp (shearArgument (B u) x * I) := by
    obtain ⟨r, hr, e⟩ := exists_eq_mul_exp_shearArgument (hB u) x
    refine ⟨r, hr, Eq.trans ?_ e⟩
    simp [Φ, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  constructor <;> intro h
  · have h4 := argument_le_argument hΦ (h2 x) (h2 y) (h3 x) (h3 y) (a := 1) (b := 0)
    rw [h0, h0, h1, h1] at h4
    exact h4 h
  · have h4 := argument_le_argument hΦ (h2 x) (h2 y) (h3 x) (h3 y) (a := 0) (b := 1)
    rw [h0, h0, h1, h1] at h4
    exact h4 h

variable {Φ Φ' : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {b : ℝ → ℂ}

/-- The turns of a vector in both frames have the same integral parts. -/
private theorem floor_turns_eq_of_apply_eq (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hb0 : ∀ t ∈ Icc 0 T, 0 < (b t).im) (hbT : b T = b 0) {v : ℂ}
    (hv : ∀ t ∈ Icc 0 T, Φ t v ≠ 0)
    (h : ∀ t ∈ Icc 0 T, Φ' t v = (Φ t v).re + (Φ t v).im * b t) :
    ⌊turns Φ' T v⌋ = ⌊turns Φ T v⌋ ∧ ⌈turns Φ' T v⌉ = ⌈turns Φ T v⌉ := by
  obtain ⟨θ, hθ, e⟩ := exists_argument hT hc hv
  have h0 := hb0 0 (left_mem_Icc.2 hT)
  rw [turns_eq hT hθ e, turns_eq hT (φ := fun t => shearArgument (b t) (θ t))
    (continuousOn_shearArgument hb hθ hb0) fun t ht => ?_, hbT]
  · refine ⟨eq_of_forall_le_iff fun n => ?_, eq_of_forall_ge_iff fun n => ?_⟩
    · rw [Int.le_floor, Int.le_floor, le_div_iff₀ Real.two_pi_pos, le_div_iff₀ Real.two_pi_pos,
        le_sub_iff_add_le', le_sub_iff_add_le', ← shearArgument_add, shearArgument_le_iff h0]
    · rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos,
        sub_le_iff_le_add', sub_le_iff_le_add', ← shearArgument_add, shearArgument_le_iff h0]
  · obtain ⟨r, hr, e⟩ := e t ht
    obtain ⟨s, hs, e'⟩ := exists_eq_mul_exp_shearArgument (hb0 t ht) (θ t)
    refine ⟨r * s, mul_pos hr hs, ?_⟩
    rw [h t ht, e, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      ofReal_mul r s, mul_assoc, ← e']
    push_cast
    ring

/-- **The Conley–Zehnder index and the second vector of the frame.**  The path `Φ'` is `Φ` in the
frame whose vectors are `1` and `b`, as long as it is positive. -/
theorem conleyZehnderIndex_eq_of_apply_eq (hT : 0 ≤ T) (hc : ContinuousOn Φ (Icc 0 T))
    (hi : ∀ t ∈ Icc 0 T, Function.Injective (Φ t)) (hb : ContinuousOn b (Icc 0 T))
    (hb0 : ∀ t ∈ Icc 0 T, 0 < (b t).im) (hbT : b T = b 0)
    (h : ∀ t ∈ Icc 0 T, ∀ v, Φ' t v = (Φ t v).re + (Φ t v).im * b t) :
    conleyZehnderIndex Φ' T = conleyZehnderIndex Φ T := by
  have h1 (v : ℂ) (hv : v ∈ Metric.sphere (0 : ℂ) 1) := floor_turns_eq_of_apply_eq hT hc hb hb0 hbT
    (fun t ht h => Metric.ne_of_mem_sphere hv one_ne_zero (hi t ht (h.trans (map_zero _).symm)))
    fun t ht => h t ht v
  have h2 : (turns Φ T '' Metric.sphere 0 1).Nonempty :=
    ⟨_, mem_image_of_mem _ (by simp : (1 : ℂ) ∈ _)⟩
  have h3 (x : ℝ) (hx : x ∈ turns Φ T '' Metric.sphere 0 1) : |x - turns Φ T 1| < 1 / 2 := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact abs_turns_sub_turns_lt hT hc hi (Metric.ne_of_mem_sphere hv one_ne_zero) one_ne_zero
  rw [conleyZehnderIndex, conleyZehnderIndex, floor_sInf_eq_sub (m := 0) h2
    ⟨turns Φ T 1 - 1 / 2, fun x hx => by linarith [(abs_lt.1 (h3 x hx)).1]⟩
      (forall_mem_image.2 fun v hv => ⟨_, mem_image_of_mem _ hv, by rw [(h1 v hv).1, sub_zero]⟩)
      (forall_mem_image.2 fun v hv => ⟨_, mem_image_of_mem _ hv, by rw [(h1 v hv).1, sub_zero]⟩),
    ceil_sSup_eq_sub (m := 0) h2
      ⟨turns Φ T 1 + 1 / 2, fun x hx => by linarith [(abs_lt.1 (h3 x hx)).2]⟩
      (forall_mem_image.2 fun v hv => ⟨_, mem_image_of_mem _ hv, by rw [(h1 v hv).2, sub_zero]⟩)
      (forall_mem_image.2 fun v hv => ⟨_, mem_image_of_mem _ hv, by rw [(h1 v hv).2, sub_zero]⟩),
    sub_zero, sub_zero]

/-- **The Conley–Zehnder index in a frame with any second vector.**  The path `Φ'` is `Φ` from the
time `s` on, in a positive frame whose first vector is `1`. -/
theorem conleyZehnderIndex_eq_of_shift (hT : 0 ≤ T) (hc : Continuous Φ)
    (hi : ∀ t, Function.Injective (Φ t)) (hTΦ : ∀ t v, Φ (t + T) v = Φ t (Φ T v))
    (hb : Continuous b) (hb0 : ∀ t, 0 < (b t).im) (hbT : b T = b 0) {s : ℝ} {P : ℂ →L[ℝ] ℂ}
    (h : ∀ t v, Φ' t (P v) = (Φ (t + s) v).re + (Φ (t + s) v).im * b t) :
    conleyZehnderIndex Φ' T = conleyZehnderIndex Φ T := by
  have hP : Function.Injective P := (injective_iff_map_eq_zero _).2 fun v hv =>
    hi (0 + s) ((eq_zero_of_re_add_im_mul (hb0 0) (by rw [← h, hv, map_zero])).trans
      (map_zero _).symm)
  let E := (LinearEquiv.ofInjectiveEndo P.toLinearMap hP).toContinuousLinearEquiv
  have hE (v : ℂ) : E v = P v := rfl
  let Ψ (t : ℝ) : ℂ →L[ℝ] ℂ := (Φ (t + s)).comp (E.symm : ℂ →L[ℝ] ℂ)
  have hΨ (t : ℝ) (v : ℂ) : Ψ t v = Φ (t + s) (E.symm v) := rfl
  rw [conleyZehnderIndex_eq_of_apply_eq (Φ := Ψ) hT
    ((hc.comp (continuous_add_const s)).clm_comp continuous_const).continuousOn
    (fun t _ => (hi _).comp E.symm.injective) hb.continuousOn (fun t _ => hb0 t) hbT fun t _ v => by
      rw [hΨ, ← h, ← hE, E.apply_symm_apply]]
  exact (conleyZehnderIndex_eq_sub (q := fun _ => 1) (m := 0) (P := P) hc hi hT hTΦ
    ⟨fun _ => one_ne_zero, 0, continuous_const, by simp, by simp⟩ fun t v => by
      rw [one_mul, hΨ, ← hE, E.symm_apply_apply]).trans (by simp)

end EmbeddedContact

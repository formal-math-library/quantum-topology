/-
Curves whose velocity never points upwards: their turning, and their bigons with a vertical curve.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.BorderedFloer.RegularHomotopy.Whitney
import Canon.Lemmas.StatementNotions.BorderedFloer.ModelPairs
import Canon.Lemmas.Topology.LogChange

/-!
# Curves whose velocity never points upwards

Along such a curve the direction of the velocity has a continuous angle in an open interval of
length one turn.  A closed one therefore does not turn, and in a bigon with a vertical curve the
angle decreases from the first corner to the second one, which leaves one kind of bigon.

## Main results

* `BorderedFloer.CurvePosition.hasTurning_zero`: a closed curve whose velocity never points upwards
  has turning number zero.
* `BorderedFloer.CurvePosition.upright_isBigon`: the directions and the order of the corners of a
  bigon between the vertical curve and a curve whose velocity never points upwards.
-/

open Set Real
open scoped ContDiff Topology unitInterval

noncomputable section

namespace BorderedFloer.CurvePosition

open BorderedFloer SineFinger RegularHomotopy StatementNotions StatementNotions.ModelPairs

/-- A vector after a quarter turn, as a complex number. -/
private def turned (v : ℝ × ℝ) : ℂ := ⟨-v.2, v.1⟩

private theorem turned_smul (a : ℝ) (v : ℝ × ℝ) : turned (a • v) = a * turned v :=
  Complex.ext (by simp [turned]) (by simp [turned])

private theorem continuous_turned : Continuous turned := by
  have h : turned = fun v => ((-v.2 : ℝ) : ℂ) + (v.1 : ℂ) * Complex.I := by
    funext v
    exact Complex.ext (by simp [turned]) (by simp [turned])
  rw [h]
  fun_prop

private theorem turned_ne_zero {v : ℝ × ℝ} (h : v ≠ 0) : turned v ≠ 0 := fun h0 => h (by
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp [turned] at h1 h2
  exact Prod.ext h2 h1)

private theorem im_turned_div (v w : ℝ × ℝ) :
    (turned w / turned v).im = cross v w / Complex.normSq (turned v) := by
  rw [Complex.div_im]
  simp only [turned, cross]
  ring

private theorem turned_mem_slitPlane {v : ℝ × ℝ} (h : v.2 < 0 ∨ v.1 ≠ 0) :
    turned v ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (h.imp_left neg_pos.2)

/-- A closed curve whose velocity never points upwards does not turn. -/
theorem hasTurning_zero {V : ℝ → ℝ × ℝ} {p : ℤ × ℤ} (hV : ContDiff ℝ ∞ V)
    (hp : ∀ t, V (t + 1) = V t + latticePoint p)
    (hup : ∀ t, (deriv V t).2 < 0 ∨ (deriv V t).1 ≠ 0) : HasTurning V 0 := by
  have hcut (t : ℝ) := turned_mem_slitPlane (hup t)
  refine ⟨fun t => (turned (deriv V t)).arg - π / 2, ?_, fun t => ⟨‖turned (deriv V t)‖,
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (hcut t)), ?_⟩, fun t => ?_⟩
  · refine ContDiff.sub (contDiff_iff_contDiffAt.2 fun t => ?_) contDiff_const
    have h1 : ContDiff ℝ ∞ fun t => turned (deriv V t) := by
      have h2 : ContDiff ℝ ∞ (deriv V) := (contDiff_infty_iff_deriv.1 hV).2
      have e : (fun t => turned (deriv V t)) =
          fun t => ((-(deriv V t).2 : ℝ) : ℂ) + ((deriv V t).1 : ℂ) * Complex.I :=
        funext fun t => Complex.ext (by simp [turned]) (by simp [turned])
      rw [e]
      exact (Complex.ofRealCLM.contDiff.comp h2.snd.neg).add
        ((Complex.ofRealCLM.contDiff.comp h2.fst).mul contDiff_const)
    have h2 := ((Complex.contDiffAt_log (hcut t)).restrict_scalars ℝ).comp t h1.contDiffAt
    exact (Complex.imCLM.contDiff.contDiffAt.comp t h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (Complex.log_im _).symm)
  · have h1 := Complex.norm_mul_cos_arg (turned (deriv V t))
    have h2 := Complex.norm_mul_sin_arg (turned (deriv V t))
    simp only [rotate, cos_sub_pi_div_two, sin_sub_pi_div_two, zero_mul, add_zero, mul_neg, h1, h2]
    simp [turned]
  · simp only [deriv_add_one hp]
    simp

/-- A real function without zeros on the interval has one sign. -/
private theorem mul_pos_of_ne_zero {a : I → ℝ} (ha : Continuous a) (h0 : ∀ s, a s ≠ 0) (s : I) :
    0 < a 0 * a s := by
  by_contra! h
  have h1 : 0 < a 0 * a 0 := mul_self_pos.2 (h0 0)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (continuous_const.mul ha) ⟨s, h⟩
    ⟨0, h1.le⟩
  exact (mul_ne_zero (h0 0) (h0 r)) hr

/-- The angle of a real curve without zeros does not change. -/
private theorem im_logChange_ofReal {a : I → ℝ} (ha : Continuous a) (h0 : ∀ s, a s ≠ 0) :
    (Complex.logChange fun s => (a s : ℂ)).im = 0 := by
  have hpos := mul_pos_of_ne_zero ha h0
  have h := Complex.logChange_const_mul (c := (a 0 : ℂ)) (γ := fun s => (a s : ℂ))
    (Complex.ofReal_ne_zero.2 (h0 0)) (Complex.continuous_ofReal.comp ha)
    fun s => Complex.ofReal_ne_zero.2 (h0 s)
  have hc : Continuous fun s => (a 0 : ℂ) * a s := by fun_prop
  rw [← h, Complex.logChange_of_mem_slitPlane hc
    fun s => by rw [← Complex.ofReal_mul]; exact Complex.ofReal_mem_slitPlane.2 (hpos s)]
  simp only [← Complex.ofReal_mul, Complex.sub_im, Complex.log_im, Complex.arg_ofReal_of_nonneg
    (hpos _).le, sub_self]

/-- The angle of a vector that turns to the left by less than half a turn increases. -/
private theorem sign_im_logChange {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {v : I → ℝ × ℝ} (hv : Continuous v)
    (h0 : v 0 ≠ 0) (h : ∀ s, 0 < s → 0 < ε * cross (v 0) (v s)) :
    0 < ε * (Complex.logChange fun s => turned (v s)).im := by
  have hz : turned (v 0) ≠ 0 := turned_ne_zero h0
  have hn : 0 < Complex.normSq (turned (v 0)) := Complex.normSq_pos.2 hz
  have hq (s : I) (hs : 0 < s) : 0 < ε * (turned (v s) / turned (v 0)).im := by
    rw [im_turned_div, ← mul_div_assoc]
    exact div_pos (h s hs) hn
  have hslit (s : I) : turned (v s) / turned (v 0) ∈ Complex.slitPlane := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := s)) with rfl | hs
    · rw [div_self hz]
      exact Complex.one_mem_slitPlane
    · exact Complex.mem_slitPlane_iff.2 (Or.inr fun e => by
        have := hq s hs
        rw [e, mul_zero] at this
        exact lt_irrefl _ this)
  have hc : Continuous fun s => turned (v s) / turned (v 0) :=
    (continuous_turned.comp hv).div_const _
  have e : (fun s => turned (v s)) = fun s => turned (v 0) * (turned (v s) / turned (v 0)) :=
    funext fun s => (mul_div_cancel₀ _ hz).symm
  rw [e, Complex.logChange_const_mul hz hc fun s => Complex.slitPlane_ne_zero (hslit s),
    Complex.logChange_of_mem_slitPlane hc hslit, div_self hz, Complex.log_one, sub_zero,
    Complex.log_im]
  have h1 := hq 1 zero_lt_one
  rcases hε with rfl | rfl
  · rw [one_mul] at h1 ⊢
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h2 =>
      h1.ne (Complex.arg_eq_zero_iff.1 h2.symm).2.symm
  · rw [neg_one_mul, neg_pos] at h1 ⊢
    exact Complex.arg_neg_iff.2 h1

/-- The parameter of the lens at a point of the unit interval. -/
private def par (s : I) : ℝ := 2 * s - 1

/-- A bigon with the vertical curve as its lower side, and as upper side a curve whose velocity is
never vertical upwards: the upper side leaves the first corner to the right and comes to the second
one from the left or the reverse, and rises along it in the direction against its parameter. -/
theorem upright_isBigon {V : ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    (hup : ∀ t, (deriv V t).2 < 0 ∨ (deriv V t).1 ≠ 0) {s s' t t' : ℝ}
    (h : IsBigon upright V s s' t t') :
    (∃ p : ℤ, 1 / 2 = (V t).1 + p ∧ 1 / 2 = (V t').1 + p) ∧ 0 < (deriv V t).1 ∧
      (deriv V t').1 < 0 ∧ ((V t').2 - (V t).2) * (t' - t) < 0 := by
  have hcut (t : ℝ) := turned_mem_slitPlane (hup t)
  obtain ⟨f, φ, ψ, p, hf, hφ, hψ, rfl, rfl, rfl, rfl, himm, hside⟩ := h
  have hpar (s : I) : par s ∈ Icc (-1 : ℝ) 1 := by
    have := s.2
    simp only [par, mem_Icc] at this ⊢
    constructor <;> linarith
  have hD (z : ℝ × ℝ) : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.differentiable (by simp) z).hasFDerivAt
  have hlow (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      fderiv ℝ f (x, -lensHeight x) (1, x) = deriv φ x • ((0, 1) : ℝ × ℝ) := by
    have h1 : HasDerivAt (fun u : ℝ => (u, -lensHeight u)) ((1, x) : ℝ × ℝ) x := by
      unfold lensHeight
      exact (hasDerivAt_id x).prodMk
        ((((hasDerivAt_pow 2 x).const_sub 1).div_const 2).neg.congr_deriv (by simp; ring))
    have h2 := (hasDerivAt_upright (φ x)).scomp x (hφ.differentiable (by simp) x).hasDerivAt
    exact (uniqueDiffOn_Icc (by norm_num) x hx).eq_deriv _
      ((hD _).comp_hasDerivAt x h1).hasDerivWithinAt
      (h2.hasDerivWithinAt.congr (fun u hu => (hside u hu).1) (hside x hx).1)
  have hupp (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      fderiv ℝ f (x, lensHeight x) (1, -x) = deriv ψ x • deriv V (ψ x) := by
    have h1 : HasDerivAt (fun u : ℝ => (u, lensHeight u)) ((1, -x) : ℝ × ℝ) x := by
      unfold lensHeight
      exact (hasDerivAt_id x).prodMk
        ((((hasDerivAt_pow 2 x).const_sub 1).div_const 2).congr_deriv (by simp; ring))
    have h2 := ((hV.differentiable (by simp) (ψ x)).hasDerivAt.scomp x
      (hψ.differentiable (by simp) x).hasDerivAt).add_const (latticePoint p)
    exact (uniqueDiffOn_Icc (by norm_num) x hx).eq_deriv _
      ((hD _).comp_hasDerivAt x h1).hasDerivWithinAt
      (h2.hasDerivWithinAt.congr (fun u hu => (hside u hu).2) (hside x hx).2)
  have hheight (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ lensHeight x := by
    unfold lensHeight
    nlinarith [hx.1, hx.2]
  have hm1 : lensHeight (-1) = 0 := by norm_num [lensHeight]
  have h1 : lensHeight 1 = 0 := by norm_num [lensHeight]
  have p0 : par 0 = -1 := by norm_num [par]
  have p1 : par 1 = 1 := by norm_num [par]
  have hparc : Continuous par := by unfold par; fun_prop
  -- the directions of the curves between the two sides
  let W : I × I → ℝ × ℝ := fun z =>
    fderiv ℝ f (par z.1, par z.2 * lensHeight (par z.1)) (1, -(par z.2 * par z.1))
  have hW : Continuous W := by
    refine ((hf.continuous_fderiv (by simp)).comp ?_).clm_apply ?_
    · unfold lensHeight
      fun_prop
    · fun_prop
  have hlens (z : I × I) : (par z.1, par z.2 * lensHeight (par z.1)) ∈ lens := by
    have h2 := hheight _ (hpar z.1)
    change |par z.2 * lensHeight (par z.1)| ≤ lensHeight (par z.1)
    rw [abs_mul, abs_of_nonneg h2]
    exact mul_le_of_le_one_left h2 (abs_le.2 (hpar z.2))
  have hlin (z : ℝ × ℝ) (c : ℝ) :
      fderiv ℝ f z (1, c) = fderiv ℝ f z (1, 0) + c • fderiv ℝ f z (0, 1) := by
    rw [← map_smul, ← map_add]
    simp
  have hW0 (z : I × I) : W z ≠ 0 := fun h => by
    have h2 := (himm _ (hlens z)).1
    simp only [W] at h
    rw [hlin, add_eq_zero_iff_eq_neg] at h
    rw [h] at h2
    simp only [cross, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    linarith
  have hW₁ (s : I) : W (s, 0) = deriv φ (par s) • ((0, 1) : ℝ × ℝ) := by
    rw [← hlow _ (hpar s)]
    simp only [W, p0, neg_mul, one_mul, neg_neg]
  have hW₂ (s : I) : W (s, 1) = deriv ψ (par s) • deriv V (ψ (par s)) := by
    rw [← hupp _ (hpar s)]
    simp only [W, p1, one_mul]
  have hW₃ (s : I) : W (0, s) = fderiv ℝ f (-1, 0) (1, 0) + par s • fderiv ℝ f (-1, 0) (0, 1) := by
    rw [← hlin]
    simp only [W, p0, hm1, mul_zero, mul_neg, mul_one, neg_neg]
  have hW₄ (s : I) : W (1, s) = fderiv ℝ f (1, 0) (1, 0) + (-par s) • fderiv ℝ f (1, 0) (0, 1) := by
    rw [← hlin]
    simp only [W, p1, h1, mul_zero, mul_one]
  have hm : ((-1 : ℝ), (0 : ℝ)) ∈ lens := by simpa [p0, hm1] using hlens (0, 0)
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ lens := by simpa [p1, h1] using hlens (1, 0)
  have hpar0 (s : I) (hs : 0 < s) : -1 < par s := by
    have : (0 : ℝ) < s := hs
    simp only [par]
    linarith
  have hleft (s : I) (hs : 0 < s) : 0 < 1 * cross (W (0, 0)) (W (0, s)) := by
    have h2 := (himm _ hm).1
    rw [hW₃, hW₃, p0]
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 ⊢
    nlinarith [hpar0 s hs, mul_pos (by linarith [hpar0 s hs] : 0 < par s + 1) h2]
  have hright (s : I) (hs : 0 < s) : 0 < -1 * cross (W (1, 0)) (W (1, s)) := by
    have h2 := (himm _ hp).1
    rw [hW₄, hW₄, p0]
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2 ⊢
    nlinarith [hpar0 s hs, mul_pos (by linarith [hpar0 s hs] : 0 < par s + 1) h2]
  have hφ' : Continuous fun s : I => deriv φ (par s) :=
    (hφ.continuous_deriv (by simp)).comp hparc
  have hψ' : Continuous fun s : I => deriv ψ (par s) :=
    (hψ.continuous_deriv (by simp)).comp hparc
  have hφ0 (s : I) : deriv φ (par s) ≠ 0 := fun h => hW0 (s, 0) (by rw [hW₁, h, zero_smul])
  have hψ0 (s : I) : deriv ψ (par s) ≠ 0 := fun h => hW0 (s, 1) (by rw [hW₂, h, zero_smul])
  have hV' : Continuous fun s : I => turned (deriv V (ψ (par s))) :=
    continuous_turned.comp ((hV.continuous_deriv (by simp)).comp (hψ.continuous.comp hparc))
  have key := congrArg Complex.im (Complex.logChange_boundary (G := fun z => turned (W z))
    (continuous_turned.comp hW) fun z => turned_ne_zero (hW0 z))
  have k₁ : (Complex.logChange fun s => turned (W (s, 0))).im = 0 := by
    have e : (fun s => turned (W (s, 0))) = fun s => ((-deriv φ (par s) : ℝ) : ℂ) :=
      funext fun s => by
        rw [hW₁]
        exact Complex.ext (by simp [turned]) (by simp [turned])
    rw [e]
    exact im_logChange_ofReal hφ'.neg fun s => neg_ne_zero.2 (hφ0 s)
  have k₂ : (Complex.logChange fun s => turned (W (s, 1))).im =
      (turned (deriv V (ψ 1))).arg - (turned (deriv V (ψ (-1)))).arg := by
    have e : (fun s => turned (W (s, 1))) =
        fun s => ((deriv ψ (par s) : ℝ) : ℂ) * turned (deriv V (ψ (par s))) :=
      funext fun s => by rw [hW₂, turned_smul]
    have hc : Continuous fun s : I => ((deriv ψ (par s) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hψ'
    rw [e, Complex.logChange_mul hc
      (fun s => Complex.ofReal_ne_zero.2 (hψ0 s)) hV'
      fun s => Complex.slitPlane_ne_zero (hcut _), Complex.add_im, im_logChange_ofReal hψ' hψ0,
      zero_add, Complex.logChange_of_mem_slitPlane hV' fun s => hcut _, p0, p1, Complex.sub_im,
      Complex.log_im, Complex.log_im]
  have k₃ := sign_im_logChange (Or.inl rfl) (hW.comp (continuous_const.prodMk continuous_id))
    (hW0 _) hleft
  have k₄ := sign_im_logChange (Or.inr rfl) (hW.comp (continuous_const.prodMk continuous_id))
    (hW0 _) hright
  simp only [Function.comp_apply, id] at k₃ k₄
  rw [Complex.add_im, Complex.add_im, k₁, k₂] at key
  have harg : (turned (deriv V (ψ 1))).arg < (turned (deriv V (ψ (-1)))).arg := by linarith
  -- the corners
  have c₁ := hleft 1 zero_lt_one
  have c₂ := hright 1 zero_lt_one
  rw [hW₁, hW₂, p0] at c₁
  rw [hW₁, hW₂, p1] at c₂
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_mul,
    zero_sub, one_mul, neg_mul, neg_neg] at c₁ c₂
  have s₁ := mul_pos_of_ne_zero hφ' hφ0
  have s₂ := mul_pos_of_ne_zero hψ' hψ0
  have e₁ := hside (-1) (by norm_num)
  have e₂ := hside 1 (by norm_num)
  rw [hm1, neg_zero] at e₁
  rw [h1, neg_zero] at e₂
  have e₁' := e₁.1.symm.trans e₁.2
  have e₂' := e₂.1.symm.trans e₂.2
  simp only [upright, latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e₁' e₂'
  -- the mean values of the velocities of the parameters
  have hmean {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
      (hs : ∀ s : I, 0 < deriv θ (par 0) * deriv θ (par s)) :
      0 < deriv θ (-1) * (θ 1 - θ (-1)) := by
    obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope θ (by norm_num : (-1 : ℝ) < 1)
      hθ.continuous.continuousOn (hθ.differentiable (by simp)).differentiableOn
    have hx' : (x + 1) / 2 ∈ I := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := hs ⟨_, hx'⟩
    rw [p0, show par ⟨_, hx'⟩ = x by simp only [par]; ring, e] at h2
    rw [← mul_div_assoc] at h2
    norm_num at h2
    exact h2
  have m₁ := hmean hφ s₁
  have m₂ := hmean hψ s₂
  have s₁' := s₁ 1
  have s₂' := s₂ 1
  rw [p0, p1] at s₁' s₂'
  have hX : 0 < (deriv V (ψ (-1))).1 := by
    by_contra! hle
    have hlt : (deriv V (ψ (-1))).1 < 0 := lt_of_le_of_ne hle fun h0 => by simp [h0] at c₁
    have hab : 0 < deriv φ (-1) * deriv ψ (-1) := by
      by_contra! h2
      nlinarith
    have hab' : 0 < deriv φ 1 * deriv ψ 1 := by
      by_contra! h2
      nlinarith [mul_pos s₁' s₂']
    have hX' : 0 < (deriv V (ψ 1)).1 := by
      by_contra! h2
      nlinarith
    have a₁ : 0 ≤ (turned (deriv V (ψ 1))).arg := Complex.arg_nonneg_iff.2 hX'.le
    have a₂ : (turned (deriv V (ψ (-1)))).arg < 0 := Complex.arg_neg_iff.2 hlt
    linarith
  have hab : deriv φ (-1) * deriv ψ (-1) < 0 := by
    by_contra! h2
    nlinarith
  have hab' : deriv φ 1 * deriv ψ 1 < 0 := by
    by_contra! h2
    nlinarith [mul_pos s₁' s₂']
  refine ⟨⟨p.1, e₁'.1, e₂'.1⟩, hX, ?_, ?_⟩
  · by_contra! h2
    nlinarith
  · rw [show (V (ψ 1)).2 - (V (ψ (-1))).2 = φ 1 - φ (-1) by linarith [e₁'.2, e₂'.2]]
    by_contra! h2
    nlinarith [mul_pos m₁ m₂]

end BorderedFloer.CurvePosition

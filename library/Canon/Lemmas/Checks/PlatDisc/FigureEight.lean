import Canon.BraidRep.Homological.Bigelow
import Canon.Lemmas.Topology.LogChange

/-!
# The figure eights of Bigelow's torus

The curve `F_i` in the definition of the torus `T̃` is given by a formula. Here it is shown to be a
figure eight around the two punctures of its pair: it turns once around each of them, in opposite
directions, and not at all around the others, it has one double point, and it crosses the tine edge
twice. The product of these curves is an immersion of the torus.

## Main results

* `Checks.FigureEight.torusTuple_immersion`: the product of the curves is an immersion.
* `Checks.FigureEight.exists_figureEight_eq_iff`: the only double point.
* `Checks.FigureEight.figureEight_mem_edge_iff`: the two crossings with the tine edge.
* `Checks.FigureEight.logTurns_figureEight`: the winding numbers around the punctures.
-/

open Set Metric Function Topology Braid Braid.LKCover
open Braid.PlatDisc

noncomputable section

namespace Checks.FigureEight

variable {n : ℕ} (D : PlatDisc n) (i : Fin n)

/-- The figure eight as a curve in the plane, with the angle as parameter. -/
def curve (φ : ℝ) : ℂ :=
  ⟨D.mid i + (D.halfWidth i + D.margin / 2) * Real.sin φ - D.margin / 4 * (1 - Real.cos φ),
    -(D.margin / 4) * (Real.cos φ * Real.sin φ)⟩

/-- The figure eight at `θ` is the curve at the angle `2 π θ`. -/
theorem figureEight_coe (θ : ℝ) :
    ((D.figureEight i (θ : UnitAddCircle)).1 : ℂ) = curve D i (2 * Real.pi * θ) := by
  show D.eightPoint i ((AddCircle.toCircle (θ : UnitAddCircle) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, eightPoint,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, curve]

/-- The velocity of the figure eight. -/
theorem hasDerivAt_curve (φ : ℝ) :
    HasDerivAt (curve D i)
      ⟨(D.halfWidth i + D.margin / 2) * Real.cos φ - D.margin / 4 * Real.sin φ,
        -(D.margin / 4) * (Real.cos φ ^ 2 - Real.sin φ ^ 2)⟩ φ := by
  have h1 := ((((Real.hasDerivAt_sin φ).const_mul (D.halfWidth i + D.margin / 2)).const_add
    (D.mid i)).sub (((Real.hasDerivAt_cos φ).const_sub 1).const_mul (D.margin / 4))).ofReal_comp
  have h2 := ((((Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_sin φ)).const_mul
    (-(D.margin / 4))).ofReal_comp).mul_const Complex.I
  convert! h1.add h2 using 1
  · ext φ
    exact Complex.mk_eq_add_mul_I _ _
  · rw [Complex.mk_eq_add_mul_I]
    push_cast
    ring

/-- The curve is smooth. -/
theorem contDiff_curve : ContDiff ℝ ⊤ (curve D i) := by
  have h1 : ContDiff ℝ ⊤ fun φ => D.mid i + (D.halfWidth i + D.margin / 2) * Real.sin φ -
      D.margin / 4 * (1 - Real.cos φ) := by fun_prop
  have h2 : ContDiff ℝ ⊤ fun φ => -(D.margin / 4) * (Real.cos φ * Real.sin φ) := by fun_prop
  convert! (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const) using 1
  exact funext fun φ => Complex.mk_eq_add_mul_I _ _

/-- The velocity is nowhere zero. -/
theorem deriv_curve_ne_zero (φ : ℝ) : deriv (curve D i) φ ≠ 0 := by
  rw [(hasDerivAt_curve D i φ).deriv]
  intro h
  have h1 : (D.halfWidth i + D.margin / 2) * Real.cos φ - D.margin / 4 * Real.sin φ = 0 :=
    congrArg Complex.re h
  have h2 : -(D.margin / 4) * (Real.cos φ ^ 2 - Real.sin φ ^ 2) = 0 := congrArg Complex.im h
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  have hs := Real.sin_sq_add_cos_sq φ
  have h3 : Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  have h4 : ((D.halfWidth i + D.margin / 2) ^ 2 - (D.margin / 4) ^ 2) * Real.sin φ ^ 2 = 0 := by
    linear_combination ((D.halfWidth i + D.margin / 2) * Real.cos φ + D.margin / 4 * Real.sin φ) *
      h1 - (D.halfWidth i + D.margin / 2) ^ 2 * h3
  rcases mul_eq_zero.1 h4 with h | h
  · nlinarith
  · nlinarith

/-- **The product of the figure eights is an immersion of the torus**: in the coordinates of `ℝ^n`
it is smooth and its derivative is injective at every point. -/
theorem torusTuple_immersion : ContDiff ℝ ⊤ (fun x : Fin n → ℝ =>
    Config.point (D.torusTuple (Manifold.FlatTorus.proj (WithLp.toLp 2 x)))) ∧
      ∀ x, Injective (fderiv ℝ (fun x : Fin n → ℝ =>
        Config.point (D.torusTuple (Manifold.FlatTorus.proj (WithLp.toLp 2 x)))) x) := by
  have h : (fun x : Fin n → ℝ =>
      Config.point (D.torusTuple (Manifold.FlatTorus.proj (WithLp.toLp 2 x)))) =
        fun x i => curve D i (2 * Real.pi * x i) :=
    funext fun x => funext fun i => figureEight_coe D i (x i)
  rw [h]
  refine ⟨contDiff_pi.2 fun i => (contDiff_curve D i).comp (by fun_prop), fun x => ?_⟩
  have hx : HasFDerivAt (fun (x : Fin n → ℝ) i => curve D i (2 * Real.pi * x i))
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.toSpanSingleton ℝ
        (deriv (curve D i) (2 * Real.pi * x i))).comp
          ((2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) x :=
    hasFDerivAt_pi.2 fun i => HasFDerivAt.comp x
      (hasDerivAt_curve D i _).differentiableAt.hasDerivAt.hasFDerivAt
      ((2 * Real.pi) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  rw [hx.fderiv, injective_iff_map_eq_zero]
  intro y hy
  funext i
  have h1 : (2 * Real.pi * y i) • deriv (curve D i) (2 * Real.pi * x i) = 0 := congrFun hy i
  exact (mul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right (deriv_curve_ne_zero D i _))).resolve_left
    Real.two_pi_pos.ne'

/-- Two points of the circle where the curve has the same position are equal, or opposite and on
one line. -/
theorem eq_or_opposite {k H c s c' s' : ℝ} (hk : 0 < k) (hH : k < H) (h1 : c ^ 2 + s ^ 2 = 1)
    (h2 : c' ^ 2 + s' ^ 2 = 1) (h3 : H * s + k * c = H * s' + k * c') (h4 : c * s = c' * s') :
    (c' = c ∧ s' = s) ∨ (c' = -c ∧ s' = -s ∧ H * s + k * c = 0) := by
  have hd : H * (s - s') = -(k * (c - c')) := by linarith
  have hH0 : H ≠ 0 := (hk.trans hH).ne'
  rcases eq_or_ne (c - c') 0 with he | he
  · rw [he, mul_zero, neg_zero] at hd
    exact Or.inl ⟨by linarith, by linarith [(mul_eq_zero.1 hd).resolve_left hH0]⟩
  have h5 : k * c' = H * s := mul_left_cancel₀ he (by linear_combination c' * hd - H * h4)
  have h6 : k * c = H * s' := by linarith
  have h7 : (H ^ 2 - k ^ 2) * (s' ^ 2 - s ^ 2) = 0 := by
    linear_combination k ^ 2 * (h1 - h2) - (k * c + H * s') * h6 + (k * c' + H * s) * h5
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left
    (by nlinarith))) with h | h
  · exact absurd (mul_left_cancel₀ hk.ne' (h6.trans (by rw [h, h5]))) (sub_ne_zero.1 he)
  · rw [h] at h6
    exact Or.inr ⟨mul_left_cancel₀ hk.ne' (by linarith), h, by linarith⟩

/-- **The figure eight has one double point.**  It passes this point at two parameters `a` and `b`,
and every other point at most once. -/
theorem exists_figureEight_eq_iff :
    ∃ a b : UnitAddCircle, a ≠ b ∧ ∀ θ θ' : UnitAddCircle, θ ≠ θ' →
      (D.figureEight i θ = D.figureEight i θ' ↔ (θ = a ∧ θ' = b) ∨ (θ = b ∧ θ' = a)) := by
  set k := D.margin / 4 with hk
  set H := D.halfWidth i + D.margin / 2 with hH
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  have hk0 : 0 < k := by linarith
  have hkH : k < H := by linarith
  have hH0 : 0 < H := hk0.trans hkH
  let W : UnitAddCircle → ℂ := fun θ => (AddCircle.toCircle θ : Circle)
  have hWinj : ∀ {θ θ'}, W θ = W θ' → θ = θ' := fun h =>
    AddCircle.injective_toCircle one_ne_zero (Circle.ext h)
  have hW1 : ∀ θ, (W θ).re ^ 2 + (W θ).im ^ 2 = 1 := fun θ => by
    have := Circle.normSq_coe (AddCircle.toCircle θ)
    rw [Complex.normSq_apply] at this
    linarith
  have hWhalf : ∀ θ, W (θ + ((1 / 2 : ℝ) : UnitAddCircle)) = -W θ := fun θ => by
    show ((AddCircle.toCircle _ : Circle) : ℂ) = _
    rw [AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I, mul_neg_one]
  obtain ⟨a, ha⟩ : ∃ a, H * (W a).im + k * (W a).re = 0 := by
    refine ⟨((Real.arctan (-(k / H)) / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
    have h : W ((Real.arctan (-(k / H)) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
        Complex.exp (Real.arctan (-(k / H)) * Complex.I) := by
      show ((AddCircle.toCircle _ : Circle) : ℂ) = _
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
        mul_div_cancel₀ _ Real.two_pi_pos.ne']
    rw [h, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Real.sin_arctan,
      Real.cos_arctan]
    field_simp
    ring
  refine ⟨a, a + ((1 / 2 : ℝ) : UnitAddCircle), fun h => ?_, fun θ θ' hne => ?_⟩
  · have h2 := hWhalf a
    rw [← h] at h2
    exact Circle.coe_ne_zero _ (self_eq_neg.1 h2)
  have hF : D.figureEight i θ = D.figureEight i θ' ↔
      H * (W θ).im + k * (W θ).re = H * (W θ').im + k * (W θ').re ∧
        (W θ).re * (W θ).im = (W θ').re * (W θ').im := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    show D.eightPoint i (W θ) = D.eightPoint i (W θ') ↔ _
    rw [Complex.ext_iff]
    show (_ + H * (W θ).im - k * (1 - _) = _ + H * (W θ').im - k * (1 - _) ∧ -k * _ = -k * _) ↔ _
    exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => mul_left_cancel₀ (neg_ne_zero.2 hk0.ne') h, fun h => congrArg _ h⟩
  rw [hF]
  have hline : ∀ {θ}, H * (W θ).im + k * (W θ).re = 0 →
      θ = a ∨ θ = a + ((1 / 2 : ℝ) : UnitAddCircle) := fun {θ} h => by
    have h1 : (H ^ 2 + k ^ 2) * ((W θ).re ^ 2 - (W a).re ^ 2) = 0 := by
      linear_combination H ^ 2 * (hW1 θ - hW1 a) - (H * (W θ).im - k * (W θ).re) * h +
        (H * (W a).im - k * (W a).re) * ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
      (by positivity))) with h2 | h2
    · exact Or.inl (hWinj (Complex.ext h2 (mul_left_cancel₀ hH0.ne' (by rw [h2] at h; linarith))))
    · refine Or.inr (hWinj ?_)
      rw [hWhalf]
      exact Complex.ext h2 (mul_left_cancel₀ hH0.ne' (by
        rw [h2] at h
        rw [Complex.neg_im]
        linarith))
  constructor
  · rintro ⟨h3, h4⟩
    rcases eq_or_opposite hk0 hkH (hW1 θ) (hW1 θ') h3 h4 with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩
    · exact absurd (hWinj (Complex.ext h5 h6)).symm hne
    · have h8 : H * (W θ').im + k * (W θ').re = 0 := by
        rw [h5, h6]
        linarith
      rcases hline h7 with rfl | rfl <;> rcases hline h8 with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [hWhalf, Complex.neg_re, Complex.neg_im] <;>
      exact ⟨by linarith, by ring⟩

/-- The figure eight crosses the tine edge of its pair twice, at the parameters `0` and `1/2`. -/
theorem figureEight_mem_edge_iff (θ : UnitAddCircle) :
    (∃ x ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)),
      ((D.figureEight i θ).1 : ℂ) = (x : ℂ)) ↔ θ = 0 ∨ θ = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  have hhalf : (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
  have hinj : ∀ {θ'}, (AddCircle.toCircle θ : ℂ) = AddCircle.toCircle θ' → θ = θ' := fun h =>
    AddCircle.injective_toCircle one_ne_zero (Circle.ext h)
  constructor
  · rintro ⟨x, hx, h⟩
    have him : -(D.margin / 4) *
        ((AddCircle.toCircle θ : ℂ).re * (AddCircle.toCircle θ : ℂ).im) = 0 :=
      (congrArg Complex.im h).trans (Complex.ofReal_im x)
    have hre : D.mid i + (D.halfWidth i + D.margin / 2) * (AddCircle.toCircle θ : ℂ).im -
        D.margin / 4 * (1 - (AddCircle.toCircle θ : ℂ).re) = x :=
      (congrArg Complex.re h).trans (Complex.ofReal_re x)
    simp only [mid, halfWidth] at hre hh
    rcases circle_coe_cases _ ((mul_eq_zero.1 him).resolve_left (by linarith)) with
      (e | e) | (e | e)
    · exact Or.inl (hinj (by rw [e, AddCircle.toCircle_zero, Circle.coe_one]))
    · exact Or.inr (hinj (e.trans hhalf.symm))
    · rw [e, Complex.I_re, Complex.I_im] at hre
      linarith [hx.2]
    · rw [e, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at hre
      linarith [hx.1]
  · have h : ∀ s : ℝ, Real.sin (2 * Real.pi * s) = 0 →
        ((D.figureEight i (s : UnitAddCircle)).1 : ℂ) =
          ((D.mid i - D.margin / 4 * (1 - Real.cos (2 * Real.pi * s)) : ℝ) : ℂ) := fun s hs => by
      rw [figureEight_coe, curve, hs, mul_zero, add_zero, mul_zero, mul_zero]
      rfl
    simp only [mid, halfWidth] at h hh
    rintro (rfl | rfl)
    · refine ⟨_, ?_, h 0 (by simp)⟩
      rw [mul_zero, Real.cos_zero]
      constructor <;> linarith
    · have e : 2 * Real.pi * (1 / 2) = Real.pi := by ring
      refine ⟨_, ?_, h (1 / 2) (by rw [e, Real.sin_pi])⟩
      rw [e, Real.cos_pi]
      constructor <;> linarith

/-- Two continuous logarithms of a curve change equally. -/
theorem sub_eq_sub {f ℓ : ℝ → ℂ} {L : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hℓ : Continuous ℓ) (h : ∀ s ∈ Icc a b, Complex.exp (ℓ s) = f s)
    (hL : ∀ s ∈ Icc a b, ContinuousAt L (f s) ∧ Complex.exp (L (f s)) = f s) :
    ℓ b - ℓ a = L (f b) - L (f a) := by
  have hσ : Continuous fun s : unitInterval => a + (b - a) * (s : ℝ) := by fun_prop
  have hσm : ∀ s : unitInterval, a + (b - a) * (s : ℝ) ∈ Icc a b := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have e1 := Complex.logChange_eq (hℓ.comp hσ) fun s => h _ (hσm s)
  have e2 := Complex.logChange_eq (ℓ := fun s : unitInterval => L (f (a + (b - a) * (s : ℝ))))
    (continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := L) (hL _ (hσm s)).1
      (hf.comp hσ).continuousAt) fun s => (hL _ (hσm s)).2
  simpa using e1.symm.trans e2

/-- The curve is on or below the axis in the first and third quarter of the turn, and on or above it
in the others. -/
theorem curve_im (φ : ℝ) : (curve D i φ).im = -(D.margin / 8) * Real.sin (2 * φ) := by
  rw [Real.sin_two_mul]
  show -(D.margin / 4) * _ = _
  ring

/-- **The winding numbers of the figure eight**: it turns once counterclockwise around the right
puncture of its pair, once clockwise around the left one, and not at all around the others. -/
theorem logTurns_figureEight (j : Fin (2 * n)) :
    Complex.logTurns (fun s : unitInterval =>
        ((D.figureEight i ((s : ℝ) : UnitAddCircle)).1 : ℂ) - D.point j) =
      if j = rightIdx i then 1 else if j = leftIdx i then -1 else 0 := by
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth i
  let f : ℝ → ℂ := fun s => curve D i (2 * Real.pi * s) - D.point j
  have hf : Continuous f := by
    have : Continuous (curve D i) := continuous_iff_continuousAt.2 fun φ =>
      (hasDerivAt_curve D i φ).continuousAt
    fun_prop
  have hf0 : ∀ s, f s ≠ 0 := fun s h => (D.figureEight i (s : UnitAddCircle)).2
    ((mem_punctures_marked D).2 ⟨j, ((figureEight_coe D i s).trans (sub_eq_zero.1 h)).symm⟩)
  obtain ⟨ℓ₀, hℓ₀, hexp₀⟩ := Complex.exists_continuous_log_of_ne_zero
    (hf.comp continuous_subtype_val : Continuous fun s : unitInterval => f s) fun s => hf0 s
  let ℓ : ℝ → ℂ := IccExtend zero_le_one ℓ₀
  have hℓ : Continuous ℓ := hℓ₀.Icc_extend'
  have hexp : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (ℓ s) = f s := fun s hs => by
    show Complex.exp (IccExtend zero_le_one ℓ₀ s) = _
    rw [IccExtend_of_mem _ _ hs]
    exact hexp₀ ⟨s, hs⟩
  have low : ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ Icc 0 1 → (∀ s ∈ Icc a b, (f s).im ≤ 0) →
      ℓ b - ℓ a = lowerLog (f b) - lowerLog (f a) := fun hab hsub h =>
    sub_eq_sub hab hf hℓ (fun s hs => hexp s (hsub hs)) fun s hs =>
      ⟨continuousAt_lowerLog fun h' => hf0 s (Complex.ext h'.1 ((h s hs).antisymm h'.2)),
        exp_lowerLog (hf0 s)⟩
  have up : ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ Icc 0 1 → (∀ s ∈ Icc a b, 0 ≤ (f s).im) →
      ℓ b - ℓ a = upperLog (f b) - upperLog (f a) := fun hab hsub h =>
    sub_eq_sub hab hf hℓ (fun s hs => hexp s (hsub hs)) fun s hs =>
      ⟨continuousAt_upperLog fun h' => hf0 s (Complex.ext h'.1 (h'.2.antisymm (h s hs))),
        exp_upperLog (hf0 s)⟩
  have him : ∀ s, (f s).im = -(D.margin / 8) * Real.sin (2 * (2 * Real.pi * s)) := fun s => by
    rw [← curve_im D i]
    exact (Complex.sub_im _ _).trans (by rw [Complex.ofReal_im, sub_zero])
  have hpi := Real.pi_pos
  have h1 := low (a := 0) (b := 1 / 4) (by norm_num) (Icc_subset_Icc le_rfl (by norm_num))
    fun s hs => by
      rw [him]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * (2 * Real.pi * s)) (by nlinarith [hs.1])
        (by nlinarith [hs.2])
      nlinarith
  have h2 := up (a := 1 / 4) (b := 1 / 2) (by norm_num) (Icc_subset_Icc (by norm_num)
    (by norm_num)) fun s hs => by
      rw [him, ← Real.sin_sub_two_pi]
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * (2 * Real.pi * s) - 2 * Real.pi)
        (by nlinarith [hs.2]) (by nlinarith [hs.1])
      nlinarith
  have h3 := low (a := 1 / 2) (b := 3 / 4) (by norm_num) (Icc_subset_Icc (by norm_num)
    (by norm_num)) fun s hs => by
      rw [him, ← Real.sin_sub_two_pi]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * (2 * Real.pi * s) - 2 * Real.pi)
        (by nlinarith [hs.1]) (by nlinarith [hs.2])
      nlinarith
  have h4 := up (a := 3 / 4) (b := 1) (by norm_num) (Icc_subset_Icc (by norm_num) le_rfl)
    fun s hs => by
      rw [him, ← Real.sin_sub_two_pi, ← Real.sin_sub_two_pi]
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (x := 2 * (2 * Real.pi * s) - 2 * Real.pi - 2 * Real.pi) (by nlinarith [hs.2])
        (by nlinarith [hs.1])
      nlinarith
  have hval : ∀ s x : ℝ, D.mid i + (D.halfWidth i + D.margin / 2) * Real.sin (2 * Real.pi * s) -
      D.margin / 4 * (1 - Real.cos (2 * Real.pi * s)) = x → Real.sin (2 * (2 * Real.pi * s)) = 0 →
        f s = ((x - D.point j : ℝ) : ℂ) := fun s x hx h0 => by
    refine Complex.ext ?_ (by rw [him, h0, mul_zero, Complex.ofReal_im])
    rw [← hx, Complex.ofReal_re]
    exact (Complex.sub_re _ _).trans (by rw [Complex.ofReal_re]; rfl)
  have e0 := hval 0 (D.mid i) (by simp) (by simp)
  have e1 := hval (1 / 4) (D.point (rightIdx i) + D.margin / 4) (by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two, mid, halfWidth]
    ring) (by rw [show 2 * (2 * Real.pi * (1 / 4)) = Real.pi by ring, Real.sin_pi])
  have e2 := hval (1 / 2) (D.mid i - D.margin / 2) (by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
    ring) (by rw [show 2 * (2 * Real.pi * (1 / 2)) = 2 * Real.pi by ring, Real.sin_two_pi])
  have e3 := hval (3 / 4) (D.point (leftIdx i) - 3 * D.margin / 4) (by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two, mid, halfWidth]
    ring) (by rw [show 2 * (2 * Real.pi * (3 / 4)) = Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi])
  have e4 := hval 1 (D.mid i) (by simp) (by
    rw [show 2 * (2 * Real.pi * 1) = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_two_pi])
  have hpos : ∀ {x : ℝ}, 0 < x → upperLog x = lowerLog x := fun hx =>
    upperLog_eq_lowerLog (Or.inl hx)
  have hneg : ∀ {x : ℝ}, x < 0 → upperLog x = lowerLog x + 2 * Real.pi * Complex.I := fun hx =>
    upperLog_eq_lowerLog_add (Or.inl hx)
  rw [e0, e1] at h1
  rw [e1, e2] at h2
  rw [e2, e3] at h3
  rw [e3, e4] at h4
  refine Complex.logTurns_eq ((Complex.logChange_eq (ℓ := ℓ₀) hℓ₀ fun s => ?_).trans ?_)
  · rw [figureEight_coe]
    exact hexp₀ s
  have hℓ0 : ℓ 0 = ℓ₀ 0 := IccExtend_left _ _
  have hℓ1 : ℓ 1 = ℓ₀ 1 := IccExtend_right _ _
  rw [← hℓ0, ← hℓ1]
  have hlr : leftIdx i ≠ rightIdx i := fun h => by
    have := congrArg D.point h
    simp only [halfWidth] at hh
    linarith
  simp only [mid, halfWidth] at *
  rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl)
  · rw [hpos (by linarith), hpos (by linarith)] at h2 h4
    rw [if_neg, if_neg]
    · linear_combination h1 + h2 + h3 + h4
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  · rw [hpos (by linarith), hpos (by linarith)] at h2
    rw [hpos (by linarith), hneg (by linarith)] at h4
    rw [if_neg hlr, if_pos rfl]
    push_cast
    linear_combination h1 + h2 + h3 + h4
  · rw [hneg (by linarith), hneg (by linarith)] at h2 h4
    rw [if_neg, if_neg]
    · linear_combination h1 + h2 + h3 + h4
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  · rw [hneg (by linarith), hpos (by linarith)] at h2
    rw [hneg (by linarith), hneg (by linarith)] at h4
    rw [if_pos rfl]
    push_cast
    linear_combination h1 + h2 + h3 + h4

end Checks.FigureEight

import Canon.Lemmas.Bordism.Torus.InvertibleObject

/-!
# 1-morphisms when the 2-morphisms are invertible

A 1-morphism `Y` with functions `(x, y)`, the intervals of the first direction round `0` and `1`,
lies in a closed oval: the functions `(x, 1/4 - σ x - y²)` with `σ` zero on `[0, 1]` and at least
`1` away from it.  The oval is a composite through invertible objects of two end pieces and of
the product of `Y` and its reversal, so this product is invertible, and hence so is `Y`.

## Main definitions

* `HigherBord.endBump δ`: the function `σ`.

## Main results

* `HigherBord.StructuredSubset.invHor_cell_of_invVert`: 1-morphisms.
-/

noncomputable section

open Bundle Set Function Filter CategoryTheory Simplicial Opposite TensorCat HigherCat
open HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- Zero on `[0, 1]` and at least `1` outside `(-δ, 1 + δ)`. -/
def endBump (δ x : ℝ) : ℝ :=
  (expNegInvGlue (-x) + expNegInvGlue (x - 1)) / expNegInvGlue δ

variable {δ : ℝ}

/-- The function is smooth. -/
theorem contDiff_endBump : ContDiff ℝ ∞ (endBump δ) :=
  ((expNegInvGlue.contDiff.comp contDiff_neg).add
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))).div_const _

/-- The function is non-negative. -/
theorem endBump_nonneg (x : ℝ) : 0 ≤ endBump δ x :=
  div_nonneg (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    (expNegInvGlue.nonneg _)

/-- The function vanishes on `[0, 1]`. -/
theorem endBump_of_mem {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : endBump δ x = 0 := by
  simp [endBump, expNegInvGlue.zero_of_nonpos (show -x ≤ 0 by linarith),
    expNegInvGlue.zero_of_nonpos (show x - 1 ≤ 0 by linarith)]

/-- The function is at least `1` away from `(-δ, 1 + δ)`. -/
theorem one_le_endBump (hδ : 0 < δ) {x : ℝ} (h : x ≤ -δ ∨ 1 + δ ≤ x) : 1 ≤ endBump δ x := by
  rw [endBump, one_le_div (expNegInvGlue.pos_of_pos hδ)]
  rcases h with h | h
  · have := expNegInvGlue.monotone (show δ ≤ -x by linarith)
    linarith [expNegInvGlue.nonneg (x - 1)]
  · have := expNegInvGlue.monotone (show δ ≤ x - 1 by linarith)
    linarith [expNegInvGlue.nonneg (-x)]

/-- The derivative vanishes on `[0, 1]`. -/
theorem deriv_endBump_of_mem {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : deriv (endBump δ) x = 0 :=
  IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun z => by rw [endBump_of_mem h h']; exact endBump_nonneg z)

/-- The derivative does not vanish where the function is positive. -/
theorem deriv_endBump_ne_zero (hδ : 0 < δ) {x : ℝ} (h : endBump δ x ≠ 0) :
    deriv (endBump δ) x ≠ 0 := by
  have hg : ∀ z : ℝ, 0 < z →
      HasDerivAt expNegInvGlue (Real.exp (-z⁻¹) * (z ^ 2)⁻¹) z := fun z hz => by
    refine (((hasDerivAt_inv hz.ne').neg.exp).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [lt_mem_nhds hz] with w hw
    simp [expNegInvGlue, not_le.2 hw]
  have hc : expNegInvGlue δ ≠ 0 := (expNegInvGlue.pos_of_pos hδ).ne'
  rcases lt_or_ge x 0 with hx | hx
  · have he : endBump δ =ᶠ[𝓝 x] fun z => expNegInvGlue (-z) / expNegInvGlue δ := by
      filter_upwards [gt_mem_nhds hx] with w hw
      simp [endBump, expNegInvGlue.zero_of_nonpos (show w - 1 ≤ 0 by linarith)]
    have hD : HasDerivAt (fun z => expNegInvGlue (-z) / expNegInvGlue δ)
        (Real.exp (-(-x)⁻¹) * ((-x) ^ 2)⁻¹ * -1 / expNegInvGlue δ) x :=
      ((hg _ (neg_pos.2 hx)).comp x (hasDerivAt_neg x)).div_const _
    rw [he.deriv_eq, hD.deriv]
    simp [hc, hx.ne, Real.exp_ne_zero]
  rcases le_or_gt x 1 with hx' | hx'
  · exact absurd (endBump_of_mem hx hx') h
  · have he : endBump δ =ᶠ[𝓝 x] fun z => expNegInvGlue (z - 1) / expNegInvGlue δ := by
      filter_upwards [lt_mem_nhds hx'] with w hw
      simp [endBump, expNegInvGlue.zero_of_nonpos (show -w ≤ 0 by linarith)]
    have hD : HasDerivAt (fun z => expNegInvGlue (z - 1) / expNegInvGlue δ)
        (Real.exp (-(x - 1)⁻¹) * ((x - 1) ^ 2)⁻¹ * 1 / expNegInvGlue δ) x :=
      ((hg _ (sub_pos.2 hx')).comp x ((hasDerivAt_id x).sub_const 1)).div_const _
    rw [he.deriv_eq, hD.deriv]
    simp [hc, sub_ne_zero.2 hx'.ne', Real.exp_ne_zero]

/-- The second function `1/4 - p σ x - y²` of the oval, for `p = 1`, and of two copies of the
1-morphism, for `p = 0`. -/
def ovalFun (δ p x y : ℝ) : ℝ := (1 / 4 - p * endBump δ x) - y ^ 2

/-- The functions are smooth. -/
theorem contDiff_planeMap_ovalFun : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
    planeMap (fun x _ => x) (ovalFun δ z.2) z.1 := by
  have h0 : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 1 :=
    (contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp contDiff_fst
  refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨h0, ?_⟩)
  show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => ovalFun δ z.2 (z.1 0) (z.1 1)
  exact (contDiff_const.sub (contDiff_snd.mul (contDiff_endBump.comp h0))).sub (h1.pow 2)

/-- Each of the functions is smooth. -/
theorem contDiff_planeMap_ovalFun_apply (p : ℝ) :
    ContDiff ℝ ∞ (planeMap (fun x _ => x) (ovalFun δ p)) :=
  contDiff_planeMap_ovalFun.comp (contDiff_id.prodMk contDiff_const)

/-- The partial derivatives. -/
theorem deriv_ovalFun (p x y : ℝ) :
    deriv (fun x' => ovalFun δ p x' y) x = -(p * deriv (endBump δ) x) ∧
      deriv (ovalFun δ p x) y = -(2 * y) :=
  ⟨((((contDiff_endBump.differentiable (by simp) x).hasDerivAt.const_mul p).const_sub _).sub_const
      _).deriv, show deriv (fun y' : ℝ => (1 / 4 - p * endBump δ x) - y' ^ 2) y = _ by simp⟩

namespace Cuts

/-- The intervals of the second direction are `[-3, 3]`, those of the first contain the
`3δ`-neighbourhoods of `0` and `1`. -/
structure IsStrip (I : Cuts 1 0) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1 / 8
  left_one : I.left 1 0 = -3
  right_one : I.right 1 0 = 3
  left_zero : I.left 0 (0 : Fin 2) ≤ -(3 * δ)
  right_zero : 3 * δ ≤ I.right 0 (0 : Fin 2)
  left_last : I.left 0 (1 : Fin 2) ≤ 1 - 3 * δ
  right_last : 1 + 3 * δ ≤ I.right 0 (1 : Fin 2)

variable {I : Cuts 1 0} {δ : ℝ}

/-- The points of the strip lie in its box. -/
theorem IsStrip.inBox (h : I.IsStrip δ) {x y : ℝ} (h1 : -(2 * δ) < x) (h2 : x < 1 + 2 * δ)
    (h3 : -3 < y) (h4 : y < 3) : I.InBox ![x, y] :=
  Fin.forall_fin_two.2
    ⟨⟨show I.left 0 (0 : Fin 2) < x by linarith [h.left_zero, h.pos],
      show x < I.right 0 (1 : Fin 2) by linarith [h.right_last, h.pos]⟩,
      ⟨h.left_one.trans_lt h3, h4.trans_eq h.right_one.symm⟩⟩

/-- The neighbourhoods of `0` and `1` lie in the zone. -/
theorem IsStrip.zone (h : I.IsStrip δ) {x : ℝ}
    (hx : (-(3 * δ) ≤ x ∧ x ≤ 3 * δ) ∨ (1 - 3 * δ ≤ x ∧ x ≤ 1 + 3 * δ)) : I.Zone x := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(0 : Fin 2), h.left_zero.trans h1, h2.trans h.right_zero⟩
  · exact ⟨(1 : Fin 2), h.left_last.trans h1, h2.trans h.right_last⟩

/-- The oval cut near `0`. -/
def ovalLeft (δ : ℝ) (h : 0 < δ) (h' : δ < 1 / 8) : Cuts 2 0 :=
  mk (IntSimplex.ofEnds ![-(2 * δ), δ / 4, 1 + δ] ![-δ, δ / 2, 1 + 2 * δ]
    (by intro j; fin_cases j <;> simp <;> linarith)
    (monotone_three (by linarith) (by linarith)) (monotone_three (by linarith) (by linarith)))
    middle

/-- The right part of the oval cut near `1`. -/
def ovalRight (δ : ℝ) (h : 0 < δ) (h' : δ < 1 / 8) : Cuts 2 0 :=
  mk (IntSimplex.ofEnds ![δ / 4, 1 - δ / 2, 1 + δ] ![δ / 2, 1 - δ / 4, 1 + 2 * δ]
    (by intro j; fin_cases j <;> simp <;> linarith)
    (monotone_three (by linarith) (by linarith)) (monotone_three (by linarith) (by linarith)))
    middle

/-- The middle part of the oval. -/
def ovalMiddle (δ : ℝ) (h : 0 < δ) (h' : δ < 1 / 8) : Cuts 1 0 :=
  mk (IntSimplex.constPair 0 (δ / 4) (δ / 2) (1 - δ / 2) (1 - δ / 4) (by linarith) (by linarith)
    (by linarith) (by linarith)) middle

/-- Cuts fit the functions of the oval when their intervals avoid the points where the oval
turns. -/
theorem IsStrip.planeFits {a : ℕ} (h : I.IsStrip δ) {J : Cuts a 0} {p : ℝ} (hp : 0 ≤ p)
    (hbox : ∀ x y, J.InBox ![x, ovalFun δ p x y] →
      (-(2 * δ) < x ∧ x < 1 + 2 * δ) ∧ -1 / 16 < ovalFun δ p x y ∧ ovalFun δ p x y < 1 / 16)
    (hz : ∀ j x, J.left 0 j ≤ x → x ≤ J.right 0 j →
      ((x ≤ -δ ∨ 1 + δ ≤ x) ∧ p = 1 ∨ (0 ≤ x ∧ x ≤ 1)) ∧ ((-(3 * δ) ≤ x ∧ x ≤ 3 * δ) ∨
        (1 - 3 * δ ≤ x ∧ x ≤ 1 + 3 * δ))) :
    I.PlaneFits univ univ (fun x _ => x) (ovalFun δ p) J := by
  have hpos := h.pos
  refine ⟨fun x y _ hb => ?_, fun x y _ hb j _ _ => ?_, fun x y _ hb j hlo hhi => ?_⟩ <;>
    obtain ⟨h0, h1⟩ := hbox x y hb <;> unfold ovalFun at h1
  · have hy : y ^ 2 < 1 := by
      linarith [h1.1, mul_nonneg hp (endBump_nonneg (δ := δ) x)]
    exact ⟨h.inBox h0.1 h0.2 (by nlinarith) (by nlinarith), mem_univ _⟩
  · by_cases hs : endBump δ x = 0
    · have hy : y ≠ 0 := fun hy => by
        rw [hs, hy] at h1
        norm_num at h1
      by_cases hx : 0 ≤ x ∧ x ≤ 1
      · refine Or.inl ⟨?_, ?_⟩
        · rw [(deriv_ovalFun p x y).1, deriv_endBump_of_mem hx.1 hx.2, mul_zero, neg_zero]
        · rw [(deriv_ovalFun p x y).2]
          simpa using hy
      · refine Or.inr ⟨h.zone ?_, Or.inr (by rw [(deriv_ovalFun p x y).2]; simpa using hy)⟩
        rcases not_and_or.1 hx with hx | hx
        · exact Or.inl ⟨by linarith, by linarith [not_le.1 hx]⟩
        · exact Or.inr ⟨by linarith [not_le.1 hx], by linarith⟩
    · refine Or.inr ⟨h.zone ?_, ?_⟩
      · rcases lt_or_ge x 0 with hx | hx
        · exact Or.inl ⟨by linarith, by linarith⟩
        rcases le_or_gt x 1 with hx' | hx'
        · exact absurd (endBump_of_mem hx hx') hs
        · exact Or.inr ⟨by linarith, by linarith⟩
      · by_cases hy : y = 0
        · refine Or.inl ?_
          rw [(deriv_ovalFun p x y).1]
          refine neg_ne_zero.2 (mul_ne_zero ?_ (deriv_endBump_ne_zero hpos hs))
          intro h'
          rw [h', hy] at h1
          norm_num at h1
        · exact Or.inr (by rw [(deriv_ovalFun p x y).2]; simpa using hy)
  · obtain ⟨hside, hzone⟩ := hz j x hlo hhi
    refine ⟨h.zone hzone, ?_⟩
    rw [deriv_id'', (deriv_ovalFun p x y).2, deriv_const, zero_mul, sub_zero, one_mul]
    intro hy
    obtain rfl : y = 0 := by linarith
    rcases hside with ⟨hx, rfl⟩ | hx
    · linarith [h1.1, one_le_endBump hpos hx]
    · rw [endBump_of_mem hx.1 hx.2] at h1
      norm_num at h1

/-- The oval cut near `0` fits. -/
theorem planeFits_ovalLeft (h : I.IsStrip δ) :
    I.PlaneFits univ univ (fun x _ => x) (ovalFun δ 1) (ovalLeft δ h.pos h.lt) := by
  have hd := h.lt
  have hp := h.pos
  refine h.planeFits zero_le_one (fun x y hb => ⟨hb 0, hb 1⟩) fun j x hlo hhi => ?_
  obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
    rcases j with ⟨_ | _ | _ | j, hj⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      absurd hj (show ¬ j + 3 < 3 by omega)]
  · have h1 : -(2 * δ) ≤ x := hlo
    have h2 : x ≤ -δ := hhi
    exact ⟨Or.inl ⟨Or.inl h2, rfl⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · have h1 : δ / 4 ≤ x := hlo
    have h2 : x ≤ δ / 2 := hhi
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · have h1 : 1 + δ ≤ x := hlo
    have h2 : x ≤ 1 + 2 * δ := hhi
    exact ⟨Or.inl ⟨Or.inr h1, rfl⟩, Or.inr ⟨by linarith, by linarith⟩⟩

/-- The right part of the oval cut near `1` fits. -/
theorem planeFits_ovalRight (h : I.IsStrip δ) :
    I.PlaneFits univ univ (fun x _ => x) (ovalFun δ 1) (ovalRight δ h.pos h.lt) := by
  have hd := h.lt
  have hp := h.pos
  refine h.planeFits zero_le_one (fun x y hb => ?_) fun j x hlo hhi => ?_
  · have h0 : δ / 4 < x ∧ x < 1 + 2 * δ := hb 0
    exact ⟨⟨by linarith, h0.2⟩, hb 1⟩
  obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
    rcases j with ⟨_ | _ | _ | j, hj⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      absurd hj (show ¬ j + 3 < 3 by omega)]
  · have h1 : δ / 4 ≤ x := hlo
    have h2 : x ≤ δ / 2 := hhi
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · have h1 : 1 - δ / 2 ≤ x := hlo
    have h2 : x ≤ 1 - δ / 4 := hhi
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
  · have h1 : 1 + δ ≤ x := hlo
    have h2 : x ≤ 1 + 2 * δ := hhi
    exact ⟨Or.inl ⟨Or.inr h1, rfl⟩, Or.inr ⟨by linarith, by linarith⟩⟩

/-- The middle part of the oval fits for all the functions. -/
theorem planeFits_ovalMiddle (h : I.IsStrip δ) (p : Icc (0 : ℝ) 1) :
    I.PlaneFits univ univ (fun x _ => x) (ovalFun δ p) (ovalMiddle δ h.pos h.lt) := by
  have hd := h.lt
  have hp := h.pos
  refine h.planeFits p.2.1 (fun x y hb => ?_) fun j x hlo hhi => ?_
  · have h0 : δ / 4 < x ∧ x < 1 - δ / 4 := hb 0
    exact ⟨⟨by linarith, by linarith⟩, hb 1⟩
  obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
    rcases j with ⟨_ | _ | j, hj⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
  · have h1 : δ / 4 ≤ x := hlo
    have h2 : x ≤ δ / 2 := hhi
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · have h1 : 1 - δ / 2 ≤ x := hlo
    have h2 : x ≤ 1 - δ / 4 := hhi
    exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩

/-- The lower copy, moved straight to the level `-1/2`, fits. -/
theorem planeFits_ovalMiddle_lower (h : I.IsStrip δ) (p : Icc (0 : ℝ) 1) :
    I.PlaneFits {z | z 1 < 0} {z | z 1 ≤ -1 / 4} (fun x _ => x)
      (fun x y => (1 - p) * ovalFun δ 0 x y + p * (y + 1 / 2)) (ovalMiddle δ h.pos h.lt) := by
  obtain ⟨p, hp0, hp1⟩ := p
  have hδ := h.pos
  have hd' := h.lt
  have hin : ∀ x y, y < 0 → (ovalMiddle δ h.pos h.lt).InBox
      ![x, (1 - p) * ovalFun δ 0 x y + p * (y + 1 / 2)] →
      (δ / 4 < x ∧ x < 1 - δ / 4) ∧ -3 < y ∧ y ≤ -1 / 4 := fun x y hy hb => by
    have h0 : δ / 4 < x ∧ x < 1 - δ / 4 := hb 0
    have h1 : -1 / 16 < (1 - p) * ovalFun δ 0 x y + p * (y + 1 / 2) ∧
        (1 - p) * ovalFun δ 0 x y + p * (y + 1 / 2) < 1 / 16 := hb 1
    simp only [ovalFun, zero_mul, sub_zero] at h1
    refine ⟨h0, lt_of_not_ge fun hy' => ?_, not_lt.1 fun hy' => ?_⟩
    · have := mul_le_mul_of_nonneg_left (show 1 / 4 - y ^ 2 ≤ -1 by nlinarith)
        (sub_nonneg.2 hp1)
      have := mul_le_mul_of_nonneg_left (show y + 1 / 2 ≤ -1 by linarith) hp0
      linarith [h1.1]
    · have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ 1 / 4 - y ^ 2 by nlinarith)
        (sub_nonneg.2 hp1)
      have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ y + 1 / 2 by linarith) hp0
      linarith [h1.2]
  have hdx : ∀ x y, deriv (fun x' => (1 - p) * ovalFun δ 0 x' y + p * (y + 1 / 2)) x = 0 :=
    fun x y => by simp [ovalFun]
  have hd : ∀ x y, y < 0 →
      deriv (fun y' => (1 - p) * ovalFun δ 0 x y' + p * (y' + 1 / 2)) y ≠ 0 := fun x y hy => by
    have hc : HasDerivAt (ovalFun δ 0 x) (-(2 * y)) y :=
      show HasDerivAt (fun y' : ℝ => (1 / 4 - 0 * endBump δ x) - y' ^ 2) _ y from
        (((hasDerivAt_id y).fun_pow 2).const_sub _).congr_deriv (by simp)
    have hD : deriv (fun y' => (1 - p) * ovalFun δ 0 x y' + p * (y' + 1 / 2)) y =
        (1 - p) * -(2 * y) + p * 1 :=
      ((hc.const_mul (1 - p)).add (((hasDerivAt_id y).add_const _).const_mul p)).deriv
    rw [hD]
    intro h0
    rcases eq_or_lt_of_le hp0 with hp | hp
    · subst hp
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hp1) (neg_nonneg.2 hy.le)]
  refine ⟨fun x y hy hb => ?_, fun x y hy hb j _ _ => Or.inl ⟨hdx x y, hd x y hy⟩,
    fun x y hy hb j hlo hhi => ⟨h.zone ?_, ?_⟩⟩
  · obtain ⟨h0, hy1, hy2⟩ := hin x y hy hb
    exact ⟨h.inBox (by linarith) (by linarith) hy1 (by linarith), hy2⟩
  · obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · have h1 : δ / 4 ≤ x := hlo
      have h2 : x ≤ δ / 2 := hhi
      exact Or.inl ⟨by linarith, by linarith⟩
    · have h1 : 1 - δ / 2 ≤ x := hlo
      have h2 : x ≤ 1 - δ / 4 := hhi
      exact Or.inr ⟨by linarith, by linarith⟩
  · rw [deriv_id'', deriv_const, zero_mul, sub_zero, one_mul]
    exact hd x y hy

/-- The upper copy fits. -/
theorem planeFits_ovalMiddle_upper (h : I.IsStrip δ) :
    I.PlaneFits {z | 0 < z 1} {z | 1 / 4 ≤ z 1} (fun x _ => x) (ovalFun δ 0)
      (ovalMiddle δ h.pos h.lt) := by
  have h' := planeFits_ovalMiddle h 0
  refine ⟨fun x y hy hb => ⟨(h'.inBox x y (mem_univ _) hb).1, ?_⟩,
    fun x y _ => h'.regular_one x y (mem_univ _), fun x y _ => h'.regular_zero x y (mem_univ _)⟩
  have h1 : ovalFun δ 0 x y < 1 / 16 := (hb 1).2
  simp only [ovalFun, zero_mul, sub_zero] at h1
  exact not_lt.1 fun hy' : y < 1 / 4 => by
    have hy0 : (0 : ℝ) < y := hy
    nlinarith

end Cuts

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

variable {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ} {I : Cuts 1 0} {δ : ℝ}

/-- Both ends of every 1-morphism have invertible values. -/
theorem invObj_horFace_cell (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q) (hf : ContDiff ℝ ∞ f)
    {J : Cuts 1 0} (h : N.Fits f J) (i : Fin 2) :
    InvObj C Z ((N.cell f hf J h).horFace i).toObj := by
  rw [Cell.horFace, N.reindex_cell hf h]
  exact invObj_cell_of_invVert hC hvert N hf _

/-- **The product of the 1-morphism and its reversal is invertible**, as the middle part of an
oval. -/
theorem invHor_cell_ovalMiddle (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q) (h : N.Fits f I)
    (hf : ContDiff ℝ ∞ f) (hI : I.IsStrip δ)
    (hM : N.Fits (planeMap (fun x _ => x) (ovalFun δ 0) ∘ f) (Cuts.ovalMiddle δ hI.pos hI.lt)) :
    InvHor C Z (N.cell _ ((contDiff_planeMap_ovalFun_apply 0).comp hf) _ hM) := by
  have hg : ContDiff ℝ ∞ (planeMap (fun x _ => x) (ovalFun δ 1) ∘ f) :=
    (contDiff_planeMap_ovalFun_apply 1).comp hf
  have hL := h.comp_planeMap hf (contDiff_planeMap_ovalFun_apply 1) (fun _ _ => mem_univ _)
    (Cuts.planeFits_ovalLeft hI)
  have hR := h.comp_planeMap hf (contDiff_planeMap_ovalFun_apply 1) (fun _ _ => mem_univ _)
    (Cuts.planeFits_ovalRight hI)
  have hM₁ := h.comp_planeMap hf (contDiff_planeMap_ovalFun_apply 1) (fun _ _ => mem_univ _)
    (Cuts.planeFits_ovalMiddle hI 1)
  -- the whole oval is closed
  have hclosed : InvHor C Z ((N.cell _ hg _ hL).horFace 1) := by
    rw [Cell.horFace, N.reindex_cell _ hL]
    refine invHor_cell_of_closed hC hvert N _ _ fun v _ hb hz => ?_
    have h1 : -1 / 16 < ovalFun δ 1 (f v 0) (f v 1) := (hb 1).1
    obtain ⟨j, hlo, hhi⟩ := hz
    have hx : f v 0 ≤ -δ ∨ 1 + δ ≤ f v 0 := by
      obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · exact Or.inl hhi
      · exact Or.inr hlo
    unfold ovalFun at h1
    nlinarith [one_le_endBump hI.pos hx, sq_nonneg (f v 1)]
  have hL₀ := (invHor_sides_of_invHor hC _ hclosed fun i => by
    rw [Cell.horFace, Cell.horFace, N.reindex_cell _ hL, N.reindex_cell]
    exact invObj_cell_of_invVert hC hvert N _ _).2
  have e₀ : (Cuts.ovalLeft δ hI.pos hI.lt).select (SimplexCategory.δ 0) (𝟙 _) =
      (Cuts.ovalRight δ hI.pos hI.lt).select (SimplexCategory.δ 1) (𝟙 _) :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_one.2 rfl⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        Fin.forall_fin_one.2 rfl⟩)
  have hR₁ : InvHor C Z ((N.cell _ hg _ hR).horFace 1) := by
    rw [Cell.horFace, N.reindex_cell _ hL,
      N.cell_congr (hf' := hg) (hL.select _ _) (hR.select _ _) rfl e₀] at hL₀
    rwa [Cell.horFace, N.reindex_cell _ hR]
  have hR₂ := (invHor_sides_of_invHor hC _ hR₁ fun i => by
    rw [Cell.horFace, Cell.horFace, N.reindex_cell _ hR, N.reindex_cell]
    exact invObj_cell_of_invVert hC hvert N _ _).1
  have e₂ : (Cuts.ovalRight δ hI.pos hI.lt).select (SimplexCategory.δ 2) (𝟙 _) =
      Cuts.ovalMiddle δ hI.pos hI.lt :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_one.2 rfl⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        Fin.forall_fin_one.2 rfl⟩)
  rw [Cell.horFace, N.reindex_cell _ hR,
    N.cell_congr (hf' := hg) (hR.select _ _) hM₁ rfl e₂] at hR₂
  exact (invHor_congr hC (piZero_mk_cell_eq_of_planeMap (S' := fun _ x _ => x) (T' := ovalFun δ) h
    hf contDiff_planeMap_ovalFun (fun _ _ => mem_univ _)
    (fun p => (Cuts.lerp_self (Cuts.ovalMiddle δ hI.pos hI.lt) p).symm ▸
      Cuts.planeFits_ovalMiddle hI p)
    (hf₀ := (contDiff_planeMap_ovalFun_apply 0).comp hf) (hf₁ := hg) hM hM₁)).2 hR₂

/-- The value at a 1-morphism is invertible when all 2-morphisms are: the case of normalised
intervals. -/
theorem invHor_cell_of_invVert_aux (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q) (h : N.Fits f I)
    (hf : ContDiff ℝ ∞ f) (hI : I.IsStrip δ) : InvHor C Z (N.cell f hf I h) := by
  have hd := hI.lt
  have hδ := hI.pos
  let M : Cuts 1 0 := Cuts.ovalMiddle δ hI.pos hI.lt
  have hg : ContDiff ℝ ∞ (planeMap (fun x _ => x) (ovalFun δ 0) ∘ f) :=
    (contDiff_planeMap_ovalFun_apply 0).comp hf
  have hM : N.Fits (planeMap (fun x _ => x) (ovalFun δ 0) ∘ f) M :=
    h.comp_planeMap hf (contDiff_planeMap_ovalFun_apply 0) (fun _ _ => mem_univ _)
      (Cuts.planeFits_ovalMiddle hI 0)
  let O₀ : Set V := {v | f v 1 < 0}
  let O₁ : Set V := {v | 0 < f v 1}
  have hf1 : Continuous fun v => f v 1 := ((continuous_apply 1).comp hf.continuous :)
  have hO₀ : IsOpen O₀ := isOpen_lt hf1 continuous_const
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const hf1
  have hR₀ : IsClosed {z : Fin (1 + 1) → ℝ | z 1 ≤ -1 / 4} :=
    isClosed_le (continuous_apply 1) continuous_const
  have hRO₀ : ∀ v ∈ N.carrier, f v ∈ {z : Fin (1 + 1) → ℝ | z 1 ≤ -1 / 4} → v ∈ O₀ :=
    fun v _ (hv : f v 1 ≤ -1 / 4) => show f v 1 < 0 by linarith
  let T' : ℝ → ℝ → ℝ → ℝ := fun p x y => (1 - p) * ovalFun δ 0 x y + p * (y + 1 / 2)
  have hT' : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      planeMap (fun x _ => x) (T' z.2) z.1 := by
    have h1 : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 1 :=
      (contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp contDiff_fst
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 0
      exact (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_fst
    show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      (1 - z.2) * ovalFun δ 0 (z.1 0) (z.1 1) + z.2 * (z.1 1 + 1 / 2)
    exact ((contDiff_const.sub contDiff_snd).mul
      ((contDiff_pi.1 (contDiff_planeMap_ovalFun_apply 0) 1).comp contDiff_fst)).add
      (contDiff_snd.mul (h1.add contDiff_const))
  have hT'p : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (fun x _ => x) (T' p)) := fun p =>
    hT'.comp (contDiff_id.prodMk contDiff_const)
  have hlow : ∀ p : Icc (0 : ℝ) 1, I.PlaneFits {z | z 1 < 0} {z | z 1 ≤ -1 / 4} (fun x _ => x)
      (T' p) (Cuts.lerp M M p) :=
    fun p => (Cuts.lerp_self M p).symm ▸ Cuts.planeFits_ovalMiddle_lower hI p
  have hfit₀ : ∀ p : Icc (0 : ℝ) 1,
      (N.restrict O₀ hO₀).Fits (planeMap (fun x _ => x) (T' p) ∘ f) M := fun p =>
    h.restrict_comp_planeMap hf (hT'p p) hO₀ hR₀ hRO₀ (fun v _ hv => hv)
      (Cuts.planeFits_ovalMiddle_lower hI p)
  have e0 : planeMap (fun x _ => x) (ovalFun δ 0) ∘ f = planeMap (fun x _ => x) (T' 0) ∘ f :=
    funext fun v => funext fun i => by fin_cases i <;> simp [T', planeMap]
  have hneg : (N.restrict O₀ hO₀).Fits (planeMap (fun x _ => x) (ovalFun δ 0) ∘ f) M :=
    e0 ▸ hfit₀ 0
  have hpos : (N.restrict O₁ hO₁).Fits (planeMap (fun x _ => x) (ovalFun δ 0) ∘ f) M :=
    h.restrict_comp_planeMap hf (contDiff_planeMap_ovalFun_apply 0) hO₁
      (isClosed_le continuous_const (continuous_apply 1))
      (fun v _ (hv : 1 / 4 ≤ f v 1) => show 0 < f v 1 by linarith) (fun v _ hv => hv)
      (Cuts.planeFits_ovalMiddle_upper hI)
  obtain ⟨q, hq0, hqn, hqp⟩ := N.exists_pair_cell hg hM hO₀ hO₁
    (Set.disjoint_left.2 fun v (h0 : f v 1 < 0) (h1 : 0 < f v 1) => absurd h1 h0.not_gt)
    hneg hpos fun v _ hb => by
      rcases lt_trichotomy (f v 1) 0 with hlt | heq | hgt
      · exact Or.inl hlt
      · have h1 : ovalFun δ 0 (f v 0) (f v 1) < 1 / 16 := (hb 1).2
        rw [ovalFun, heq] at h1
        norm_num at h1
      · exact Or.inr hgt
  have hhalf : InvHor C Z ((N.restrict O₀ hO₀).cell _ hg _ hneg) := by
    rw [← hqn]
    refine invHor_segalMorphism_of_fold hC q
      (by rw [hq0]; exact invHor_cell_ovalMiddle hC hvert h hf hI hM) ?_ 0
    exact Fin.forall_fin_two.2
      ⟨fun i => by rw [hqn]; exact invObj_horFace_cell hC hvert _ _ i,
        fun i => by rw [hqp]; exact invObj_horFace_cell hC hvert _ _ i⟩
  -- the lower copy is the 1-morphism
  let Jo : Cuts 1 0 := Cuts.mk
    (IntSimplex.constPair 0 (δ / 4) (δ / 2) (1 - δ / 2) (1 - δ / 4) (by linarith) (by linarith)
      (by linarith) (by linarith))
    (IntSimplex.const 0 0 (-9 / 16) (-7 / 16) (by norm_num))
  obtain ⟨hfo, eo⟩ := exists_cell_narrow h hf Jo
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨show I.left 0 (0 : Fin 2) ≤ δ / 4 by linarith [hI.left_zero],
        show I.left 0 (1 : Fin 2) ≤ 1 - δ / 2 by linarith [hI.left_last]⟩,
      Fin.forall_fin_one.2 (hI.left_one.trans_le (show (-3 : ℝ) ≤ -9 / 16 by norm_num))⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨show δ / 2 ≤ I.right 0 (0 : Fin 2) by linarith [hI.right_zero],
        show 1 - δ / 4 ≤ I.right 0 (1 : Fin 2) by linarith [hI.right_last]⟩,
      Fin.forall_fin_one.2 ((show (-7 / 16 : ℝ) ≤ 3 by norm_num).trans_eq hI.right_one.symm)⟩)
  obtain ⟨hfg, eg⟩ := N.piZero_mk_cell_eq_of_affine hf (I := Jo) (J := M)
    ![1, 1] ![0, 1 / 2] (Fin.forall_fin_two.2 ⟨one_pos, one_pos⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨show δ / 4 = 1 * (δ / 4) + 0 by ring, show 1 - δ / 2 = 1 * (1 - δ / 2) + 0 by ring⟩,
      Fin.forall_fin_one.2 (show (-1 / 16 : ℝ) = 1 * (-9 / 16) + 1 / 2 by norm_num)⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨show δ / 2 = 1 * (δ / 2) + 0 by ring, show 1 - δ / 4 = 1 * (1 - δ / 4) + 0 by ring⟩,
      Fin.forall_fin_one.2 (show (1 / 16 : ℝ) = 1 * (-7 / 16) + 1 / 2 by norm_num)⟩)
    (g := planeMap (fun x _ => x) (T' 1) ∘ f) ((hT'p 1).comp hf)
    (fun v => Fin.forall_fin_two.2 ⟨by simp [planeMap], by simp [planeMap, T']⟩) hfo
  have hbox : ∀ v ∈ N.carrier, M.InBox ((planeMap (fun x _ => x) (T' 1) ∘ f) v) → v ∈ O₀ :=
    fun v _ hb => by
      have h1 : (1 - (1 : ℝ)) * ovalFun δ 0 (f v 0) (f v 1) + 1 * (f v 1 + 1 / 2) < 1 / 16 :=
        (hb 1).2
      show f v 1 < 0
      linarith
  refine (invHor_congr hC ?_).2 hhalf
  refine (eo.trans (eg.trans (congrArg Cell.cls
    (N.cell_restrict _ hO₀ hfg (hfit₀ 1) hbox)).symm)).trans ?_
  exact ((congrArg Cell.cls ((N.restrict O₀ hO₀).cell_congr hneg (hfit₀ 0) e0 rfl)).trans
    (piZero_mk_cell_restrict_eq_of_planeMap (S' := fun _ x _ => x) h hf hT' hO₀ hR₀ hRO₀
      (fun v _ hv => hv) hlow (hf₀ := (hT'p 0).comp hf) (hf₁ := (hT'p 1).comp hf)
      (hfit₀ 0) (hfit₀ 1))).symm

/-- **1-morphisms are invertible when all 2-morphisms are.** -/
theorem invHor_cell_of_invVert (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 1 0} (h : N.Fits f I) : InvHor C Z (N.cell f hf I h) := by
  let l₀ := I.left 0 (0 : Fin 2)
  let r₀ := I.right 0 (0 : Fin 2)
  let l₁ := I.left 0 (1 : Fin 2)
  let r₁ := I.right 0 (1 : Fin 2)
  rcases le_or_gt l₁ r₀ with hov | hsep
  · refine invHor_cell_of_regular hC N hf h fun v hv hb w => ?_
    have hb0 : l₀ < f v 0 ∧ f v 0 < r₁ := hb 0
    obtain ⟨j, hlo, hhi⟩ : I.Zone (f v 0) := by
      rcases le_or_gt (f v 0) r₀ with hx | hx
      · exact ⟨(0 : Fin 2), hb0.1.le, hx⟩
      · exact ⟨(1 : Fin 2), hov.trans hx.le, hb0.2.le⟩
    obtain ⟨u, hu, hui⟩ := h.2 0 j v hv hb hlo hhi w
    exact ⟨u, hu, funext fun i => hui i (Fin.zero_le _)⟩
  have h00 : l₀ < r₀ := (I 0).lt _ _
  have h11 : l₁ < r₁ := (I 0).lt _ _
  let c₀ := (l₀ + r₀) / 2
  let c₁ := (l₁ + r₁) / 2
  have hc : 0 < c₁ - c₀ := by simp only [c₀, c₁]; linarith
  let κ := (c₁ - c₀)⁻¹
  have hκ : 0 < κ := inv_pos.2 hc
  let d₀ := κ * ((r₀ - l₀) / 2)
  let d₁ := κ * ((r₁ - l₁) / 2)
  have hd₀ : 0 < d₀ := mul_pos hκ (by linarith)
  have hd₁ : 0 < d₁ := mul_pos hκ (by linarith)
  have hκc : κ * (c₁ - c₀) = 1 := inv_mul_cancel₀ hc.ne'
  have hsum : d₀ + d₁ < 1 := by
    have h' : (r₀ - l₀) / 2 + (r₁ - l₁) / 2 < c₁ - c₀ := by simp only [c₀, c₁]; linarith
    calc d₀ + d₁ = κ * ((r₀ - l₀) / 2 + (r₁ - l₁) / 2) := by simp only [d₀, d₁]; ring
      _ < κ * (c₁ - c₀) := mul_lt_mul_of_pos_left h' hκ
      _ = 1 := hκc
  have hw : 0 < I.right 1 0 - I.left 1 0 := sub_pos.2 ((I 1).lt 0 _)
  let α : Fin (1 + 1) → ℝ := ![κ, 6 / (I.right 1 0 - I.left 1 0)]
  let β : Fin (1 + 1) → ℝ := ![-(κ * c₀), -3 - 6 / (I.right 1 0 - I.left 1 0) * I.left 1 0]
  let J : Cuts 1 0 := Cuts.mk (IntSimplex.constPair 0 (-d₀) d₀ (1 - d₁) (1 + d₁) (by linarith)
    (by linarith) (by linarith) (by linarith)) (IntSimplex.const 0 0 (-3) 3 (by norm_num))
  obtain ⟨h', e⟩ := N.piZero_mk_cell_eq_of_affine hf (I := I) (J := J) α β
    (Fin.forall_fin_two.2 ⟨hκ, div_pos (by norm_num) hw⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨show -d₀ = κ * l₀ + -(κ * c₀) by simp only [d₀, c₀]; ring,
        show 1 - d₁ = κ * l₁ + -(κ * c₀) by
          simp only [d₁, c₁] at hκc ⊢
          linear_combination -hκc⟩,
      Fin.forall_fin_one.2 (show (-3 : ℝ) = 6 / (I.right 1 0 - I.left 1 0) * I.left 1 0 +
        (-3 - 6 / (I.right 1 0 - I.left 1 0) * I.left 1 0) by ring)⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨show d₀ = κ * r₀ + -(κ * c₀) by simp only [d₀, c₀]; ring,
        show 1 + d₁ = κ * r₁ + -(κ * c₀) by
          simp only [d₁, c₁] at hκc ⊢
          linear_combination -hκc⟩,
      Fin.forall_fin_one.2 (show (3 : ℝ) = 6 / (I.right 1 0 - I.left 1 0) * I.right 1 0 +
        (-3 - 6 / (I.right 1 0 - I.left 1 0) * I.left 1 0) by field_simp; ring)⟩)
    (g := fun v i => α i * f v i + β i)
    (contDiff_pi.2 fun i => (contDiff_const.mul (contDiff_pi.1 hf i)).add contDiff_const)
    (fun _ _ => rfl) h
  refine (invHor_congr hC e).2
    (invHor_cell_of_invVert_aux hC hvert h' _ (δ := min d₀ d₁ / 4) ?_)
  have hm₀ := min_le_left d₀ d₁
  have hm₁ := min_le_right d₀ d₁
  exact
    { pos := by
        have := lt_min hd₀ hd₁
        linarith
      lt := by linarith
      left_one := rfl
      right_one := rfl
      left_zero := show -d₀ ≤ _ by linarith
      right_zero := show _ ≤ d₀ by linarith
      left_last := show 1 - d₁ ≤ _ by linarith
      right_last := show _ ≤ 1 + d₁ by linarith }

end StructuredSubset

end HigherBord

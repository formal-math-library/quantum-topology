/-
The back of the child handles of a stage is a ramified Bing double.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.RamifiedHandle
import Canon.Lemmas.DiscEmbedding.Endgame.Handle

/-!
# The back pattern of a stage

On the back of the handle the children of a stage are tori. Their circle coordinates follow the
square of level and width: along the removed curve at the level of the child, around in a window
of an eighth of a turn at each of the two ends. So they are folded over half turns and may be used
as a Bing stage of a tower, and each level `1 / 2 ≤ ‖b‖ ≤ 1` of the children is this pattern.
-/

open Set Metric Topology
open scoped Real

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock BingWhitehead

noncomputable section

/-! ### Angles -/

/-- The point of the unit circle of an angle in turns. -/
def unitPoint (t : ℝ) : ℂ := (AddCircle.toCircle (t : UnitAddCircle) : ℂ)

theorem norm_unitPoint (t : ℝ) : ‖unitPoint t‖ = 1 := Circle.norm_coe _

theorem unitPoint_eq (t : ℝ) : unitPoint t = Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
  rw [unitPoint, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]

theorem unitPoint_re (t : ℝ) : (unitPoint t).re = Real.cos (2 * π * t) := by
  rw [unitPoint_eq, Complex.exp_ofReal_mul_I_re]

theorem unitPoint_im (t : ℝ) : (unitPoint t).im = Real.sin (2 * π * t) := by
  rw [unitPoint_eq, Complex.exp_ofReal_mul_I_im]

theorem unitPoint_add_half (t : ℝ) : unitPoint (t + 1 / 2) = -unitPoint t := by
  apply Complex.ext <;>
    simp only [unitPoint_re, unitPoint_im, Complex.neg_re, Complex.neg_im, mul_add,
      show 2 * π * (1 / 2) = π by ring, Real.cos_add_pi, Real.sin_add_pi]

theorem unitPoint_add_int (t : ℝ) (k : ℤ) : unitPoint (t + k) = unitPoint t := by
  rw [unitPoint, unitPoint, AddCircle.coe_add, show ((k : ℝ) : UnitAddCircle) = 0 from
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, zsmul_one k⟩, add_zero]

theorem angleOf_unitPoint (t : ℝ) : angleOf (unitPoint t) = (t : UnitAddCircle) := by
  have h : unitPoint t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_unitPoint]; norm_num)
  refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
  rw [toCircle_angleOf h, norm_unitPoint, inv_one, one_smul]
  rfl

theorem angleOf_eq_arg {b : ℂ} (hb : b ≠ 0) :
    angleOf b = ((b.arg / (2 * π) : ℝ) : UnitAddCircle) := by
  refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
  rw [toCircle_angleOf hb]
  show _ = unitPoint _
  rw [unitPoint_eq, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Complex.real_smul,
    Complex.ofReal_inv]
  conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I b]
  rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb))]

theorem angleOf_eq_arg_neg {b : ℂ} (hb : b ≠ 0) :
    angleOf b = ((1 / 2 + (-b).arg / (2 * π) : ℝ) : UnitAddCircle) := by
  refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
  rw [toCircle_angleOf hb]
  show _ = unitPoint _
  rw [add_comm, unitPoint_add_half, unitPoint, ← angleOf_eq_arg (neg_ne_zero.2 hb),
    toCircle_angleOf (neg_ne_zero.2 hb), norm_neg, smul_neg, neg_neg]

theorem sqrt_two_ineq {c s : ℝ} (h : |s| ≤ c) (hc : 0 < c) :
    |s| / Real.sqrt (c ^ 2 + s ^ 2) ≤ Real.sqrt 2 / 2 := by
  have hd : 0 < Real.sqrt (c ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hd two_pos, ← Real.sqrt_mul two_pos.le]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_abs s, abs_nonneg s]

theorem abs_arg_le {b : ℂ} (hr : 0 < b.re) (hi : |b.im| ≤ b.re) : |b.arg| ≤ π / 4 := by
  have hn : ‖b‖ = Real.sqrt (b.re ^ 2 + b.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  have hpos : 0 < ‖b‖ := norm_pos_iff.2 fun h => by simp [h] at hr
  have hx : |b.im / ‖b‖| ≤ Real.sqrt 2 / 2 := by
    rw [abs_div, abs_norm, hn]
    exact sqrt_two_ineq hi hr
  have hs : Real.sqrt 2 / 2 ≤ 1 := Real.sin_pi_div_four ▸ Real.sin_le_one _
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hI : b.im / ‖b‖ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq : π / 4 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Complex.arg_of_re_nonneg hr.le, abs_le]
  refine ⟨?_, (Real.arcsin_le_iff_le_sin hI hq).2 (Real.sin_pi_div_four.symm ▸ h2)⟩
  rw [neg_le, ← Real.arcsin_neg]
  exact (Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ hq).2
    (Real.sin_pi_div_four.symm ▸ by linarith)

theorem abs_cos_le_sin {x : ℝ} (h : x ∈ Icc (π / 4) (3 * π / 4)) : |Real.cos x| ≤ Real.sin x := by
  have hpi := Real.pi_pos
  have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - π / 4) (by linarith [h.1])
    (by linarith [h.2])
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := x + π / 4) (by linarith [h.1])
    (by linarith [h.2])
  rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at h1
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at h2
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  rw [abs_le]
  constructor <;> nlinarith

/-- The quarters of the circle. -/
theorem unitPoint_quarters (t : ℝ) :
    (t ∈ Icc (1 / 8 : ℝ) (3 / 8) → |(unitPoint t).re| ≤ (unitPoint t).im) ∧
    (t ∈ Icc (5 / 8 : ℝ) (7 / 8) → |(unitPoint t).re| ≤ -(unitPoint t).im) ∧
    (t ∈ Icc (-(1 / 8) : ℝ) (1 / 8) → |(unitPoint t).im| ≤ (unitPoint t).re) ∧
    (t ∈ Icc (3 / 8 : ℝ) (5 / 8) → |(unitPoint t).im| ≤ -(unitPoint t).re) := by
  have hpi := Real.pi_pos
  simp only [unitPoint_re, unitPoint_im]
  refine ⟨fun h => abs_cos_le_sin ⟨?_, ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [h.1]
  · nlinarith [h.2]
  · have := abs_cos_le_sin (x := 2 * π * t - π) ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
    rwa [Real.cos_sub_pi, Real.sin_sub_pi, abs_neg] at this
  · have := abs_cos_le_sin (x := 2 * π * t + π / 2) ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
    rwa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg] at this
  · have := abs_cos_le_sin (x := 2 * π * t - π / 2) ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
    rwa [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at this

/-! ### The square -/

theorem exists_square_eq_smul (b : ℂ) : ∃ k : ℝ, 0 ≤ k ∧ square b = k • (b.im, b.re) :=
  ⟨_, div_nonneg (norm_nonneg _) (norm_nonneg _), rfl⟩

theorem exists_round_eq_smul (v : ℝ × ℝ) : ∃ k : ℝ, 0 ≤ k ∧ round v = k • (⟨v.2, v.1⟩ : ℂ) := by
  refine ⟨_, div_nonneg (norm_nonneg v) (norm_nonneg (imRe.symm v)), ?_⟩
  show _ • imRe.symm v = _ • _
  rw [imRe_symm_apply]

theorem square_of_abs_re_le {b : ℂ} (hb : ‖b‖ = 1) (h : |b.re| ≤ |b.im|) :
    |(square b).1| = 1 := by
  obtain ⟨k, hk, he⟩ := exists_square_eq_smul b
  have hn := (norm_square b).trans hb
  rw [he, Prod.norm_def] at hn
  simp only [Prod.smul_fst, Prod.smul_snd, Real.norm_eq_abs, smul_eq_mul, abs_mul,
    abs_of_nonneg hk] at hn
  rw [he, Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg hk, ← hn,
    max_eq_left (mul_le_mul_of_nonneg_left h hk)]

theorem square_of_abs_im_le {b : ℂ} (hb : ‖b‖ = 1) (h : |b.im| ≤ |b.re|) :
    |(square b).2| = 1 := by
  obtain ⟨k, hk, he⟩ := exists_square_eq_smul b
  have hn := (norm_square b).trans hb
  rw [he, Prod.norm_def] at hn
  simp only [Prod.smul_fst, Prod.smul_snd, Real.norm_eq_abs, smul_eq_mul, abs_mul,
    abs_of_nonneg hk] at hn
  rw [he, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hk, ← hn,
    max_eq_right (mul_le_mul_of_nonneg_left h hk)]

theorem round_neg_fst (v : ℝ × ℝ) : round (-v.1, v.2) = starRingEnd ℂ (round v) := by
  have h : imRe.symm (-v.1, v.2) = starRingEnd ℂ (imRe.symm v) := by
    rw [imRe_symm_apply, imRe_symm_apply]
    exact Complex.ext rfl rfl
  have h1 : ‖(-v.1, v.2)‖ = ‖v‖ := by
    simp [Prod.norm_def]
  rw [round, rescale, rescale, h, Complex.norm_conj, h1, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

/-! ### The pattern -/

/-- The start of the half turn of a child. -/
def halfStart : Bool → ℝ
  | false => 1 / 2
  | true => 0

theorem turn_unitPoint : ∀ ε t, turn ε (unitPoint t) = unitPoint (t + halfStart ε)
  | false, t => (unitPoint_add_half t).symm
  | true, t => by simp [turn, halfStart]

/-- The fibre coordinate of a child on the back. -/
def backFibre (ε : Bool) (c : ℂ) (t : ℝ) : ℂ := (childCore ε (c, unitPoint t)).2

theorem norm_backFibre (ε : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) (t : ℝ) : ‖backFibre ε c t‖ = 1 :=
  (norm_childCore_snd_eq_one_iff ε (z := (c, unitPoint t)) hc (norm_unitPoint t).le).2
    (norm_unitPoint t)

/-- Away from the windows the child runs along the removed curve at its level. -/
theorem backFibre_middle (ε : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ} :
    (t ∈ Icc (1 / 8 : ℝ) (3 / 8) → backFibre ε c t = unitPoint (t + halfStart ε)) ∧
    (t ∈ Icc (5 / 8 : ℝ) (7 / 8) → backFibre ε c t = unitPoint (1 - t + halfStart ε)) := by
  set q := holePoint (sectionPoint c) (square (turn ε (unitPoint t))).1
  have hmem : q ∈ holeA := by
    simpa [childPoint, sheet_sheet] using
      childPoint_fst_mem ε (z := (c, unitPoint t)) hc (norm_unitPoint t).le
  have hlev : |(square (turn ε (unitPoint t))).1| = 1 →
      backFibre ε c t = round (holeLevel ε, (square (turn ε (unitPoint t))).2) := by
    intro h
    have hbot : q ∈ bottom := Or.inr ⟨h, hmem.2⟩
    show round ((blockMap (sheet ε q)).2, _) = _
    cases ε
    · show round ((blockMap q).2, _) = _
      rw [blockMap_bottom hbot]
      rfl
    · show round ((blockMap (swap q)).2, _) = _
      rw [blockMap_top (show swap (swap q) ∈ bottom by rwa [swap_swap])]
      rfl
  obtain ⟨k, hk, he⟩ := exists_square_eq_smul (turn ε (unitPoint t))
  have hn : ‖turn ε (unitPoint t)‖ = 1 := (norm_turn ε _).trans (norm_unitPoint t)
  constructor <;> intro ht
  · have h := (unitPoint_quarters t).1 ht
    have habs : |(turn ε (unitPoint t)).re| ≤ |(turn ε (unitPoint t)).im| := by
      cases ε <;> simp only [turn, id_eq, Complex.neg_re, Complex.neg_im, abs_neg] <;>
        exact h.trans (le_abs_self _)
    have h1 := square_of_abs_re_le hn habs
    rw [hlev h1, ← turn_unitPoint]
    conv_rhs => rw [← round_square (turn ε (unitPoint t))]
    refine congrArg round (Prod.ext ?_ rfl)
    show holeLevel ε = _
    have him : 0 ≤ (unitPoint t).im := (abs_nonneg _).trans h
    rw [he, Prod.smul_fst, smul_eq_mul] at h1 ⊢
    cases ε
    · simp only [turn, Complex.neg_im, holeLevel] at h1 ⊢
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk (neg_nonpos.2 him))] at h1
      linarith
    · simp only [turn, id_eq, holeLevel] at h1 ⊢
      rw [abs_of_nonneg (mul_nonneg hk him)] at h1
      linarith
  · have h := (unitPoint_quarters t).2.1 ht
    have habs : |(turn ε (unitPoint t)).re| ≤ |(turn ε (unitPoint t)).im| := by
      cases ε <;> simp only [turn, id_eq, Complex.neg_re, Complex.neg_im, abs_neg] <;>
        exact h.trans (neg_le_abs _)
    have h1 := square_of_abs_re_le hn habs
    have hrhs : unitPoint (1 - t + halfStart ε) =
        starRingEnd ℂ (turn ε (unitPoint t)) := by
      have hu : unitPoint (1 - t) = starRingEnd ℂ (unitPoint t) := by
        rw [show 1 - t = -t + (1 : ℤ) by push_cast; ring, unitPoint_add_int]
        apply Complex.ext <;> simp [unitPoint_re, unitPoint_im]
      cases ε
      · rw [halfStart, unitPoint_add_half, hu, turn, map_neg]
      · rw [halfStart, add_zero, hu]
        rfl
    rw [hlev h1, hrhs, ← round_square (turn ε (unitPoint t)), ← round_neg_fst, round_square]
    refine congrArg round (Prod.ext ?_ rfl)
    show holeLevel ε = _
    have him : (unitPoint t).im ≤ 0 := by linarith [abs_nonneg (unitPoint t).re]
    rw [he, Prod.smul_fst, smul_eq_mul] at h1 ⊢
    cases ε
    · simp only [turn, Complex.neg_im, holeLevel] at h1 ⊢
      rw [abs_of_nonneg (mul_nonneg hk (neg_nonneg.2 him))] at h1
      linarith
    · simp only [turn, id_eq, holeLevel] at h1 ⊢
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hk him)] at h1
      linarith

/-- In the windows the child stays next to the ends of its half turn. -/
theorem backFibre_window (ε : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : |(unitPoint t).im| ≤ s * (unitPoint t).re) :
    0 < s * (turn ε (backFibre ε c t)).re ∧
      |(turn ε (backFibre ε c t)).im| ≤ s * (turn ε (backFibre ε c t)).re := by
  set e := turn ε (unitPoint t)
  have hn : ‖e‖ = 1 := (norm_turn ε _).trans (norm_unitPoint t)
  obtain ⟨k, hk, he⟩ := exists_square_eq_smul e
  have habs : |e.im| ≤ |e.re| := by
    have h' : |(unitPoint t).im| ≤ |(unitPoint t).re| :=
      ht.trans ((le_abs_self _).trans (by rw [abs_mul]; rcases hs with rfl | rfl <;> simp))
    cases ε <;> simpa [e, turn] using h'
  have h1 := square_of_abs_im_le hn habs
  have hpos : 0 ≤ s * (unitPoint t).re := (abs_nonneg _).trans ht
  set τ := (blockMap (sheet ε (holePoint (sectionPoint c) (square e).1))).2
  have hτ : |τ| ≤ 1 := (norm_snd_le _).trans ((norm_blockMap _).trans_le
    (childPoint_mem ε (z := (c, unitPoint t)) hc (norm_unitPoint t).le).1)
  obtain ⟨m, hm, hr⟩ := exists_round_eq_smul (τ, (square e).2)
  have hm0 : m ≠ 0 := fun h0 => by
    have := norm_backFibre ε hc t
    rw [show backFibre ε c t = round (τ, (square e).2) from rfl, hr, h0, zero_smul, norm_zero]
      at this
    exact zero_ne_one this
  have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  -- the width coordinate has the sign of the window, turned
  have hu : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → e.re = σ * (unitPoint t).re →
      σ * s * (square e).2 = 1 := by
    intro σ hσ hre
    rw [he, Prod.smul_snd, smul_eq_mul] at h1 ⊢
    have hp : 0 ≤ σ * s * (k * e.re) := by
      rw [hre, show σ * s * (k * (σ * (unitPoint t).re)) =
        σ * σ * (k * (s * (unitPoint t).re)) by ring]
      exact mul_nonneg (mul_self_nonneg σ) (mul_nonneg hk hpos)
    have hσs : |σ * s| = 1 := by rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> simp
    rw [← abs_of_nonneg hp, abs_mul, hσs, one_mul, h1]
  rw [show backFibre ε c t = round (τ, (square e).2) from rfl, hr]
  cases ε
  · have hσ := hu (-1) (Or.inr rfl) (by simp [e, turn])
    simp only [turn, Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      abs_neg, abs_mul, abs_of_nonneg hm]
    rw [show s * -(m * (square e).2) = m * (-1 * s * (square e).2) by ring, hσ, mul_one]
    exact ⟨hm', mul_le_of_le_one_right hm hτ⟩
  · have hσ := hu 1 (Or.inl rfl) (by simp [e, turn])
    simp only [turn, id_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_nonneg hm]
    rw [show s * (m * (square e).2) = m * (1 * s * (square e).2) by ring, hσ, mul_one]
    exact ⟨hm', mul_le_of_le_one_right hm hτ⟩

/-- The circle coordinate of a child lifted to the line. -/
def foldAngle (ε : Bool) (c : ℂ) (t : ℝ) : ℝ :=
  if t ∈ Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8) then
    tent (halfStart ε) (halfStart ε + 1 / 2) t
  else if t ∈ Ioo (3 / 8) (5 / 8) then
    halfStart ε + 1 / 2 + (-turn ε (backFibre ε c t)).arg / (2 * π)
  else halfStart ε + (turn ε (backFibre ε c t)).arg / (2 * π)

theorem angleOf_turn : ∀ (ε : Bool) {b : ℂ}, b ≠ 0 →
    angleOf b = ((halfStart ε + (turn ε b).arg / (2 * π) : ℝ) : UnitAddCircle)
  | false, _, hb => angleOf_eq_arg_neg hb
  | true, _, hb => by simp [halfStart, turn, angleOf_eq_arg hb]

theorem angleOf_turn_neg : ∀ (ε : Bool) {b : ℂ}, b ≠ 0 →
    angleOf b = ((halfStart ε + 1 / 2 + (-turn ε b).arg / (2 * π) : ℝ) : UnitAddCircle)
  | false, b, hb => by
    rw [show halfStart false + 1 / 2 = (1 : ℝ) by norm_num [halfStart], AddCircle.coe_add,
      AddCircle.coe_period, zero_add, show -turn false b = b from neg_neg b, angleOf_eq_arg hb]
  | true, b, hb => by
    rw [show halfStart true + 1 / 2 = (1 / 2 : ℝ) by norm_num [halfStart], angleOf_eq_arg_neg hb]
    rfl

theorem abs_div_two_pi_le {a : ℝ} (ha : |a| ≤ π / 4) : |a / (2 * π)| ≤ 1 / 8 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
  linarith [Real.pi_pos]

theorem foldAngle_spec (ε : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    angleOf (backFibre ε c t) = (foldAngle ε c t : UnitAddCircle) ∧
      foldAngle ε c t ∈ Icc (halfStart ε - 1 / 8) (halfStart ε + 1 / 2 + 1 / 8) ∧
      ∀ q ∈ Icc (halfStart ε + 1 / 8) (halfStart ε + 1 / 2 - 1 / 8),
        (tent (halfStart ε) (halfStart ε + 1 / 2) t ≤ q → foldAngle ε c t ≤ q) ∧
          (q ≤ tent (halfStart ε) (halfStart ε + 1 / 2) t → q ≤ foldAngle ε c t) := by
  have hne : backFibre ε c t ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_backFibre ε hc]; norm_num)
  by_cases hmid : t ∈ Icc (1 / 8 : ℝ) (3 / 8) ∪ Icc (5 / 8) (7 / 8)
  · rw [foldAngle, if_pos hmid]
    refine ⟨?_, ?_, fun q _ => ⟨id, id⟩⟩
    · rcases hmid with h | h
      · rw [(backFibre_middle ε hc).1 h, angleOf_unitPoint, tent_of_le (by linarith [h.2])]
        ring_nf
      · rw [(backFibre_middle ε hc).2 h, angleOf_unitPoint, tent_of_ge (by linarith [h.1])]
        ring_nf
    · rw [tent]
      have h1 : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      constructor <;> nlinarith [abs_nonneg (2 * t - 1)]
  simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hmid
  rw [foldAngle, if_neg (fun h => h.elim (fun h => (hmid.1 h.1).not_ge h.2)
    fun h => (hmid.2 h.1).not_ge h.2)]
  by_cases hw : t ∈ Ioo (3 / 8 : ℝ) (5 / 8)
  · rw [if_pos hw]
    obtain ⟨h1, h2⟩ := backFibre_window ε hc (s := -1) (Or.inr rfl)
      (by simpa using (unitPoint_quarters t).2.2.2 ⟨hw.1.le, hw.2.le⟩)
    obtain ⟨h3, h4⟩ := abs_le.1 (abs_div_two_pi_le (abs_arg_le
      (b := -turn ε (backFibre ε c t)) (by simpa using h1) (by simpa using h2)))
    refine ⟨angleOf_turn_neg ε hne, ⟨by linarith, by linarith⟩, fun q hq => ⟨fun h => ?_, ?_⟩⟩
    · have : halfStart ε + 3 / 8 < tent (halfStart ε) (halfStart ε + 1 / 2) t := by
        rcases le_total t (1 / 2) with h' | h'
        · rw [tent_of_le h']; linarith [hw.1]
        · rw [tent_of_ge h']; linarith [hw.2]
      linarith [hq.2]
    · intro _; linarith [hq.2]
  · rw [if_neg hw]
    simp only [mem_Ioo, not_and, not_lt] at hw
    have hcase : t < 1 / 8 ∨ 7 / 8 < t := by
      by_contra h
      push Not at h
      rcases lt_or_ge (3 / 8 : ℝ) t with h' | h'
      · exact absurd (hmid.2 (hw h')) (not_lt.2 h.2)
      · exact absurd (hmid.1 h.1) (not_lt.2 h')
    have hq : |(unitPoint t).im| ≤ 1 * (unitPoint t).re := by
      rw [one_mul]
      rcases hcase with h | h
      · exact (unitPoint_quarters t).2.2.1 ⟨by linarith [ht.1], h.le⟩
      · rw [← unitPoint_add_int t (-1)]
        exact (unitPoint_quarters _).2.2.1 ⟨by push_cast; linarith, by push_cast; linarith [ht.2]⟩
    obtain ⟨h1, h2⟩ := backFibre_window ε hc (s := 1) (Or.inl rfl) hq
    obtain ⟨h3, h4⟩ := abs_le.1 (abs_div_two_pi_le (abs_arg_le
      (b := turn ε (backFibre ε c t)) (by simpa using h1) (by simpa using h2)))
    refine ⟨angleOf_turn ε hne, ⟨by linarith, by linarith⟩, fun q hq => ⟨fun _ => ?_, fun h => ?_⟩⟩
    · linarith [hq.1]
    · have : tent (halfStart ε) (halfStart ε + 1 / 2) t < halfStart ε + 1 / 8 := by
        rcases hcase with h' | h'
        · rw [tent_of_le (by linarith)]; linarith
        · rw [tent_of_ge (by linarith)]; linarith
      linarith [hq.1]

variable {n : ℕ}

/-- The component of a child on the back. -/
def pattern (n : ℕ) (i : Fin n × Bool) : C(SolidTorus ℂ, SolidTorus ℂ) :=
  (parallel n i.1).comp
    { toFun := fun p => (⟨(childCore i.2 ((p.1 : ℂ), AddCircle.toCircle p.2)).1,
          mem_closedBall_zero_iff.2 ((_root_.norm_fst_le _).trans (mem_closedBall_zero_iff.1
            (childCore_mem i.2 (z := ((p.1 : ℂ), AddCircle.toCircle p.2)) (norm_fst_le p)
              (Circle.norm_coe _).le)))⟩,
        angleOf (childCore i.2 ((p.1 : ℂ), AddCircle.toCircle p.2)).2)
      continuous_toFun := by
        have h : Continuous fun p : SolidTorus ℂ =>
            childCore i.2 ((p.1 : ℂ), AddCircle.toCircle p.2) :=
          (continuous_childCore i.2).comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)))
        refine (Continuous.subtype_mk h.fst _).prodMk
          (continuousOn_angleOf.comp_continuous h.snd fun p => ?_)
        refine norm_ne_zero_iff.1 ?_
        rw [(norm_childCore_snd_eq_one_iff i.2 (z := ((p.1 : ℂ), AddCircle.toCircle p.2))
          (norm_fst_le p) (Circle.norm_coe _).le).2 (Circle.norm_coe _)]
        norm_num }

/-- At each level near the back a child is its component. -/
theorem child_level (i : Fin n × Bool) (p : SolidTorus ℂ) {r : ℝ} (hr : 1 / 2 ≤ r) :
    child n i ((p.1 : ℂ), r • (AddCircle.toCircle p.2 : ℂ)) =
      (((pattern n i p).1 : ℂ), r • (AddCircle.toCircle (pattern n i p).2 : ℂ)) := by
  rw [child_smul i _ (Circle.norm_coe _) hr]
  refine Prod.ext rfl ?_
  show r • _ = r • (AddCircle.toCircle (angleOf _) : ℂ)
  have h := (norm_childCore_snd_eq_one_iff i.2 (z := ((p.1 : ℂ), AddCircle.toCircle p.2))
    (norm_fst_le p) (Circle.norm_coe _).le).2 (Circle.norm_coe _)
  rw [toCircle_angleOf (norm_ne_zero_iff.1 (by rw [h]; norm_num)), h, inv_one, one_smul]

theorem child_one (i : Fin n × Bool) (p : SolidTorus ℂ) :
    child n i ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)) =
      (((pattern n i p).1 : ℂ), (AddCircle.toCircle (pattern n i p).2 : ℂ)) := by
  simpa using child_level i p (r := 1) (by norm_num)

theorem allows_pattern (i : Fin n × Bool) : StageKind.bing.Allows (pattern n i) := by
  refine StageKind.Allows.parallel (K := .bing) ?_ i.1
  refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
  obtain ⟨j, ε⟩ := i
  have key : IsFolded (fun p : SolidTorus ℂ =>
      ((⟨(childCore ε ((p.1 : ℂ), AddCircle.toCircle p.2)).1, mem_closedBall_zero_iff.2
          ((_root_.norm_fst_le _).trans (mem_closedBall_zero_iff.1 (childCore_mem ε
            (z := ((p.1 : ℂ), AddCircle.toCircle p.2)) (norm_fst_le p)
              (Circle.norm_coe _).le)))⟩ : closedBall (0 : ℂ) 1),
        angleOf (childCore ε ((p.1 : ℂ), AddCircle.toCircle p.2)).2))
      (halfStart ε) (halfStart ε + 1 / 2) (1 / 8) :=
    ⟨fun x => foldAngle ε x, fun x t ht => foldAngle_spec ε (mem_closedBall_zero_iff.1 x.2) ht⟩
  cases ε
  · exact Or.inr (by norm_num [halfStart] at key ⊢; exact key)
  · exact Or.inl (by norm_num [halfStart] at key ⊢; exact key)

theorem pattern_injective (i : Fin n × Bool) : Function.Injective (pattern n i) := by
  intro p q h
  have := injOn_child i (x₁ := ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)))
    (x₂ := ((q.1 : ℂ), (AddCircle.toCircle q.2 : ℂ)))
    ⟨p.1.2, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
    ⟨q.1.2, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
    (by rw [child_one, child_one, h])
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1)
    (AddCircle.injective_toCircle one_ne_zero (Subtype.ext this.2))

theorem disjoint_pattern :
    Pairwise fun i i' => Disjoint (range (pattern n i)) (range (pattern n i')) := by
  intro i i' h
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine disjoint_left.1 (disjoint_child h) ⟨_, ⟨p.1.2, mem_closedBall_zero_iff.2
    (Circle.norm_coe _).le⟩, child_one i p⟩ ⟨_, ⟨q.1.2, mem_closedBall_zero_iff.2
      (Circle.norm_coe _).le⟩, (child_one i' q).trans ?_⟩
  rw [hq]

end

end StageHandle

end DiscEmbedding

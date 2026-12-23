/-
A bowl with a plain side, and a disc beside this side.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarCuts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The heights of a bowl

A bowl is a planar surface `t₁ = h (x, t₀)` whose upper part has, between two lines `t₀ = const`,
two sides that are plain sheets: one falls along `x`, the other one rises. Beside the falling side
there is a small disc. On its way the falling side passes a pit over this disc. All this lies inside
the bounding circle.

## Main definitions

* `AdditionalLemmas.CircleCore.Bowl.bowl`, `AdditionalLemmas.CircleCore.Bowl.fall`,
  `AdditionalLemmas.CircleCore.Bowl.rise`: the bowl and its sides.
* `AdditionalLemmas.CircleCore.Bowl.pit`: the pit over the disc.
* `AdditionalLemmas.CircleCore.Bowl.whole`, `AdditionalLemmas.CircleCore.Bowl.side`: the bowl and its falling
  side with the pit.
* `AdditionalLemmas.CircleCore.Bowl.top`: the bowl with a deeper pit, up to the bounding circle.
-/

open HigherFusion Set Real

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Bowl

/-- The coordinate `x` on the scale of the bowl. -/
def across (q : ℝ × ℝ) : ℝ := 256 * q.1

/-- The coordinate `t₀` on the scale of the bowl. -/
def along (q : ℝ × ℝ) : ℝ := 256 * (q.2 - 1 / 2)

/-- The falling side. -/
def fall (q : ℝ × ℝ) : ℝ := -200 - 4 * across q

/-- The rising side. -/
def rise (q : ℝ × ℝ) : ℝ := -200 + 4 * across q

/-- A smooth function that is `|x|` for `1 ≤ |x|`. -/
def valley (x : ℝ) : ℝ := x * (2 * smoothTransition ((x + 1) / 2) - 1)

theorem valley_of_le {x : ℝ} (hx : x ≤ -1) : valley x = -x := by
  rw [valley, smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem valley_of_ge {x : ℝ} (hx : 1 ≤ x) : valley x = x := by
  rw [valley, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem abs_valley_le (x : ℝ) : |valley x| ≤ |x| := by
  rw [valley, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg x) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [smoothTransition.nonneg ((x + 1) / 2)]
  · linarith [smoothTransition.le_one ((x + 1) / 2)]

/-- Above the height `1` there are only the two sides. -/
theorem valley_eq_iff {x t : ℝ} (ht : 1 < t) : valley x = t ↔ -x = t ∨ x = t := by
  rcases le_or_gt x (-1) with h | h
  · rw [valley_of_le h]
    exact ⟨Or.inl, fun e => e.elim id fun e => by linarith⟩
  rcases le_or_gt 1 x with h' | h'
  · rw [valley_of_ge h']
    exact ⟨Or.inr, fun e => e.elim (fun e => by linarith) id⟩
  · have h1 := (le_abs_self _).trans ((abs_valley_le x).trans_lt (abs_lt.2 ⟨h, h'⟩)).le
    refine iff_of_false (by linarith) ?_
    rintro (e | e) <;> linarith

/-- **The bowl.** -/
def bowl (q : ℝ × ℝ) : ℝ := -200 + 4 * valley (across q) + 64 * expNegInvGlue (along q ^ 2 - 16)

theorem contDiff_valley : ContDiff ℝ ∞ valley :=
  contDiff_id.mul ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub
    contDiff_const)

theorem contDiff_bowl : ContDiff ℝ ∞ bowl := by
  have h₁ : ContDiff ℝ ∞ across := by unfold across; fun_prop
  have h₂ : ContDiff ℝ ∞ fun q => along q ^ 2 - 16 := by unfold along; fun_prop
  exact (contDiff_const.add (contDiff_const.mul (contDiff_valley.comp h₁))).add
    (contDiff_const.mul (expNegInvGlue.contDiff.comp h₂))

theorem fderiv_apply_fst {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f q)
    (h : HasDerivAt (fun x => f (x, q.2)) d q.1) : fderiv ℝ f q (1, 0) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun x => (x, q.2)) q.1 hf.hasFDerivAt
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique h

theorem fderiv_apply_snd {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f q)
    (h : HasDerivAt (fun t => f (q.1, t)) d q.2) : fderiv ℝ f q (0, 1) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (q.1, t)) q.2 hf.hasFDerivAt
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).unique h

/-- On its sides the bowl is steep. -/
theorem fderiv_bowl_ne_zero {q : ℝ × ℝ} (h : 1 < |across q|) : fderiv ℝ bowl q (1, 0) ≠ 0 := by
  have hb := contDiff_bowl.differentiable (by simp) q
  have hd : HasDerivAt (fun x : ℝ => 256 * x) 256 q.1 := by
    simpa using (hasDerivAt_id q.1).const_mul (256 : ℝ)
  have hc : Continuous fun x : ℝ => 256 * x := by fun_prop
  rcases lt_abs.1 h with h | h
  · rw [fderiv_apply_fst (d := 4 * 256) hb]
    · norm_num
    · refine (((hd.const_mul 4).const_add (-200)).add_const
        (64 * expNegInvGlue (along q ^ 2 - 16))).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with x hx
      exact congrArg (-200 + 4 * · + _) (valley_of_ge (le_of_lt hx))
  · rw [fderiv_apply_fst (d := 4 * -256) hb]
    · norm_num
    · refine (((hd.neg.const_mul 4).const_add (-200)).add_const
        (64 * expNegInvGlue (along q ^ 2 - 16))).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (lt_neg_of_lt_neg h))] with x hx
      exact congrArg (-200 + 4 * · + _) (valley_of_le (le_of_lt hx))

theorem hasDerivAt_expNegInvGlue (y : ℝ) :
    HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y

/-- The bowl is regular except at the bottom. -/
theorem exists_fderiv_bowl_ne_zero {q : ℝ × ℝ} (h : -192 ≤ bowl q) :
    ∃ v, fderiv ℝ bowl q v ≠ 0 := by
  by_cases hq : 1 < |across q|
  · exact ⟨_, fderiv_bowl_ne_zero hq⟩
  have h₁ := (le_abs_self _).trans ((abs_valley_le (across q)).trans (not_lt.1 hq))
  have h₂ : 0 < along q ^ 2 - 16 := by
    by_contra! h₂
    rw [bowl, expNegInvGlue.zero_of_nonpos h₂] at h
    linarith
  have h₃ : HasDerivAt (fun t => along (q.1, t)) 256 q.2 :=
    (((hasDerivAt_id q.2).sub_const (1 / 2)).const_mul (256 : ℝ)).congr_deriv (mul_one _)
  have h₄ : HasDerivAt (fun t => bowl (q.1, t)) (64 * ((along q ^ 2 - 16)⁻¹ ^ 2 *
      expNegInvGlue (along q ^ 2 - 16) * (2 * along q * 256))) q.2 :=
    (((hasDerivAt_expNegInvGlue _).comp q.2 (((h₃.pow 2).sub_const 16).congr_deriv (by
      norm_num))).const_mul 64).const_add (-200 + 4 * valley (across q))
  have h₅ : along q ≠ 0 := fun h => by norm_num [h] at h₂
  have h₆ := expNegInvGlue.pos_of_pos h₂
  refine ⟨(0, 1), ?_⟩
  rw [fderiv_apply_snd (contDiff_bowl.differentiable (by simp) q) h₄]
  positivity

theorem neg_one_le_valley (x : ℝ) : -1 ≤ valley x := by
  rcases le_or_gt |x| 1 with h | h
  · exact (neg_le_neg h).trans ((neg_le_neg (abs_valley_le x)).trans (neg_abs_le _))
  · rcases lt_abs.1 h with h | h
    · linarith [valley_of_ge h.le]
    · linarith [valley_of_le (x := x) (by linarith)]

theorem le_bowl (q : ℝ × ℝ) : -204 ≤ bowl q := by
  have h₁ := neg_one_le_valley (across q)
  have h₂ := expNegInvGlue.nonneg (along q ^ 2 - 16)
  unfold bowl
  linarith

/-- The bowl up to its highest level. -/
theorem abs_le_of_bowl_le {q : ℝ × ℝ} (h : bowl q ≤ -171) :
    |across q| ≤ 15 / 2 ∧ |along q| ≤ 8 := by
  have h₁ := neg_one_le_valley (across q)
  have h₂ := expNegInvGlue.nonneg (along q ^ 2 - 16)
  rw [bowl] at h
  constructor
  · by_contra! h₃
    rcases lt_abs.1 h₃ with h₄ | h₄
    · linarith [valley_of_ge (x := across q) (by linarith)]
    · linarith [valley_of_le (x := across q) (by linarith)]
  · by_contra! h₃
    have h₄ : 48 ≤ along q ^ 2 - 16 := by
      rw [← sq_abs]
      nlinarith
    have h₅ : 3 / 4 ≤ expNegInvGlue (along q ^ 2 - 16) := by
      refine le_trans ?_ (expNegInvGlue.monotone (le_trans (by norm_num : (4 : ℝ) ≤ 48) h₄))
      rw [expNegInvGlue, if_neg (by norm_num)]
      exact le_trans (by norm_num) (add_one_le_exp _)
    linarith

/-- The disc beside the falling side. -/
def disc : (ℝ × ℝ) × ℝ × ℝ := ((131072, 131072), -5 / 256, 1 / 2)

theorem discHeight_disc (q : ℝ × ℝ) :
    discHeight disc q = 2 * ((across q + 5) ^ 2 + along q ^ 2) - 1 / 2 := by
  simp only [discHeight, disc, across, along]
  ring

/-- The pit over this disc. -/
def pit (q : ℝ × ℝ) : ℝ :=
  (1 - smoothTransition (discHeight disc q - 3 / 2)) * (discHeight disc q - 189 - fall q)

theorem pit_of_le {q : ℝ × ℝ} (h : discHeight disc q ≤ 3 / 2) :
    pit q = discHeight disc q - 189 - fall q := by
  rw [pit, smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul]

theorem pit_of_ge {q : ℝ × ℝ} (h : 5 / 2 ≤ discHeight disc q) : pit q = 0 := by
  rw [pit, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

section

variable {q : ℝ × ℝ} (h : discHeight disc q ≤ 5 / 2)

include h

theorem mem_of_discHeight_le : across q ∈ Ioo (-7) (-3) ∧ along q ∈ Ioo (-2) 2 := by
  rw [discHeight_disc] at h
  have h₁ := sq_nonneg (along q)
  have h₂ := sq_nonneg (across q + 5)
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

theorem fall_mem : fall q ∈ Ioo (-188) (-172) := by
  have h₁ := (mem_of_discHeight_le h).1
  exact ⟨by unfold fall; linarith [h₁.2], by unfold fall; linarith [h₁.1]⟩

theorem bowl_eq_fall : bowl q = fall q := by
  obtain ⟨h₁, h₂⟩ := mem_of_discHeight_le h
  rw [bowl, fall, valley_of_le (by linarith [h₁.2]), expNegInvGlue.zero_of_nonpos (by
    nlinarith [h₂.1, h₂.2])]
  ring

end

/-- Between the inner lines there are only the two sides. -/
theorem one_lt_abs_across {q : ℝ × ℝ} (h : -192 ≤ bowl q) (h' : |along q| ≤ 4) :
    1 < |across q| := by
  have h₁ : along q ^ 2 - 16 ≤ 0 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (along q)]
  rw [bowl, expNegInvGlue.zero_of_nonpos h₁] at h
  have h₂ := (le_abs_self _).trans (abs_valley_le (across q))
  linarith

/-- Heights that are those of the falling side near the disc. -/
structure IsBase (B : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ B
  eq_fall {q} : discHeight disc q ≤ 5 / 2 → B q = fall q

theorem isBase_fall : IsBase fall :=
  ⟨by unfold fall across; fun_prop, fun _ => rfl⟩

theorem isBase_bowl : IsBase bowl :=
  ⟨contDiff_bowl, bowl_eq_fall⟩

theorem continuous_discHeight (D : (ℝ × ℝ) × ℝ × ℝ) : Continuous (discHeight D) :=
  (contDiff_discHeight D).continuous

theorem contDiff_pit : ContDiff ℝ ∞ pit := by
  have h₁ := contDiff_discHeight disc
  exact (contDiff_const.sub (smoothTransition.contDiff.comp (h₁.sub contDiff_const))).mul
    ((h₁.sub contDiff_const).sub isBase_fall.contDiff)

namespace IsBase

variable {B : ℝ × ℝ → ℝ} (hB : IsBase B) {q : ℝ × ℝ}

include hB

theorem add_pit_of_le (h : discHeight disc q ≤ 3 / 2) : B q + pit q = discHeight disc q - 189 := by
  rw [hB.eq_fall (by linarith), pit_of_le h]
  ring

theorem add_pit_mem (h : 3 / 2 ≤ discHeight disc q) (h' : discHeight disc q ≤ 5 / 2) :
    B q + pit q ∈ Ioo (-188) (-172) := by
  rw [hB.eq_fall h']
  have hc : Convex ℝ (Ioo (-188 : ℝ) (-172)) := convex_Ioo _ _
  refine hc.add_smul_sub_mem (fall_mem h') (y := discHeight disc q - 189)
    ⟨by linarith, by linarith⟩ ⟨?_, ?_⟩
  · linarith [smoothTransition.le_one (discHeight disc q - 3 / 2)]
  · linarith [smoothTransition.nonneg (discHeight disc q - 3 / 2)]

omit hB in
/-- Outside the pit. -/
theorem add_pit_eventuallyEq (h : 5 / 2 < discHeight disc q) :
    (fun p => B p + pit p) =ᶠ[𝓝 q] B := by
  filter_upwards [(continuous_discHeight disc).continuousAt.eventually (lt_mem_nhds h)] with p hp
  rw [pit_of_ge hp.le, add_zero]

omit hB in
theorem fderiv_add_pit (h : 5 / 2 < discHeight disc q) :
    fderiv ℝ (fun p => B p + pit p) q = fderiv ℝ B q :=
  (add_pit_eventuallyEq h).fderiv_eq

/-- The levels are regular. -/
theorem exists_fderiv_ne_zero (hr : -192 ≤ B q → ∃ v, fderiv ℝ B q v ≠ 0)
    (h : B q + pit q ∈ Icc (-192) (-191) ∪ Icc (-189) (-188) ∪ Ici (-172)) :
    ∃ v, fderiv ℝ (fun p => B p + pit p) q v ≠ 0 := by
  have h₁ : -192 ≤ B q + pit q := by
    rcases h with (h | h) | h
    · exact h.1
    · linarith [h.1]
    · linarith [mem_Ici.1 h]
  rcases lt_or_ge (discHeight disc q) (3 / 2) with h₂ | h₂
  · have h₃ : -1 / 2 < discHeight disc q := by
      have h₄ := hB.add_pit_of_le h₂.le
      have h₅ : -1 / 2 ≤ discHeight disc q := by
        rw [discHeight_disc]
        nlinarith [sq_nonneg (across q + 5), sq_nonneg (along q)]
      rcases h with (h | h) | h
      · linarith [h.2]
      · linarith [h.1]
      · linarith [mem_Ici.1 h]
    have h₄ : (fun p => B p + pit p) =ᶠ[𝓝 q] fun p => discHeight disc p - 189 := by
      filter_upwards [(continuous_discHeight disc).continuousAt.eventually (gt_mem_nhds h₂)]
        with p hp
      exact hB.add_pit_of_le hp.le
    rw [h₄.fderiv_eq, fderiv_sub_const]
    exact exists_fderiv_discHeight_ne_zero h₃
  rcases le_or_gt (discHeight disc q) (5 / 2) with h₃ | h₃
  · obtain ⟨h₄, h₅⟩ := hB.add_pit_mem h₂ h₃
    rcases h with (h | h) | h
    · exact absurd h₄ (by linarith [h.2])
    · exact absurd h₄ h.2.not_gt
    · exact absurd h₅ (not_lt.2 h)
  · rw [fderiv_add_pit h₃]
    refine hr (h₁.trans_eq ?_)
    rw [pit_of_ge h₃.le, add_zero]

end IsBase

/-- The falling side that passes the disc. -/
def side (q : ℝ × ℝ) : ℝ := fall q + pit q

/-- The bowl whose falling side passes the disc. -/
def whole (q : ℝ × ℝ) : ℝ := bowl q + pit q

/-- The surface in the pit. -/
def cap (q : ℝ × ℝ) : ℝ := discHeight disc q - 189

/-- A smaller disc. -/
def core : (ℝ × ℝ) × ℝ × ℝ := ((2097152, 2097152), -5 / 256, 1 / 2)

theorem discHeight_core (q : ℝ × ℝ) : discHeight core q = 16 * discHeight disc q + 15 / 2 := by
  simp only [discHeight, disc, core]
  ring

/-- What makes the surface in the pit deeper. -/
def well (q : ℝ × ℝ) : ℝ :=
  (1 - smoothTransition (8 * discHeight disc q + 3)) * (15 * discHeight disc q - 19 / 2)

theorem well_of_le {q : ℝ × ℝ} (h : discHeight disc q ≤ -3 / 8) :
    well q = 15 * discHeight disc q - 19 / 2 := by
  rw [well, smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul]

theorem well_of_ge {q : ℝ × ℝ} (h : -1 / 4 ≤ discHeight disc q) : well q = 0 := by
  rw [well, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

theorem well_mem {q : ℝ × ℝ} (h : discHeight disc q ≤ -1 / 4) :
    well q ∈ Icc (15 * discHeight disc q - 19 / 2) 0 := by
  have h₁ := smoothTransition.le_one (8 * discHeight disc q + 3)
  have h₂ := smoothTransition.nonneg (8 * discHeight disc q + 3)
  constructor <;> unfold well <;> nlinarith

theorem well_nonpos (q : ℝ × ℝ) : well q ≤ 0 := by
  rcases le_total (discHeight disc q) (-1 / 4) with h | h
  · exact (well_mem h).2
  · exact (well_of_ge h).le

theorem circleHeight_eq (q : ℝ × ℝ) :
    circleHeight q = (across q ^ 2 + along q ^ 2) / 1024 - 1 / 2 := by
  rw [circleHeight_eq_discHeight]
  simp only [discHeight, across, along]
  ring

/-- The bowl with the deeper surface in its pit, up to the bounding circle. -/
def top (q : ℝ × ℝ) : ℝ :=
  whole q + well q + smoothTransition (8 * circleHeight q + 3) *
    (circleHeight q - (whole q + well q))

theorem circleHeight_lt {q : ℝ × ℝ} (h : whole q + well q ≤ -171) : circleHeight q < -3 / 8 := by
  rw [circleHeight_eq]
  rcases le_or_gt (discHeight disc q) (5 / 2) with h₁ | h₁
  · obtain ⟨h₂, h₃⟩ := mem_of_discHeight_le h₁
    nlinarith [h₂.1, h₂.2, h₃.1, h₃.2]
  · rw [whole, pit_of_ge h₁.le, well_of_ge (by linarith)] at h
    obtain ⟨h₂, h₃⟩ := abs_le_of_bowl_le (q := q) (by linarith)
    have h₄ := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
    have h₅ := sq_le_sq' (abs_le.1 h₃).1 (abs_le.1 h₃).2
    norm_num at h₄ h₅
    linarith

/-- Up to the highest level of the bowl. -/
theorem top_eq_iff {q : ℝ × ℝ} {t : ℝ} (ht : t ≤ -171) : top q = t ↔ whole q + well q = t := by
  rcases le_or_gt (circleHeight q) (-3 / 8) with h | h
  · rw [top, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
  · have h₁ : -171 < whole q + well q := by
      by_contra! h₁
      exact (circleHeight_lt h₁).not_gt h
    refine iff_of_false (fun e => ?_) (by linarith)
    have hc : Convex ℝ (Ioi (-171 : ℝ)) := convex_Ioi _
    have h₂ : top q ∈ Ioi (-171) := hc.add_smul_sub_mem h₁ (y := circleHeight q)
      (mem_Ioi.2 (by linarith)) ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    exact (mem_Ioi.1 h₂).not_ge (e.trans_le ht)

end AdditionalLemmas.CircleCore.Bowl

end

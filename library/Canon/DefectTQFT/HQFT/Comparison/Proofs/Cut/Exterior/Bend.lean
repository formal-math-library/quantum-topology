/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Complex.Basic

/-!
# Bends of a line and moves glued along disjoint sets

A bend of the line at three knots is linear on the two intervals between them, takes the middle
knot to another number and fixes the rest.  Homeomorphisms of a topological group, each the
identity off a set of its own, make one homeomorphism when these sets are disjoint.

## Main definitions

* `FieldTheoryResults.CutExterior.bend`, `oddBend`, `timeBend`: bends of the line, of the line oddly about
  `0`, and of the line oddly about every integer.
* `FieldTheoryResults.CutExterior.glueMoves`: homeomorphisms glued along disjoint sets.

## Main results

* `FieldTheoryResults.CutExterior.bend_bend`, `oddBend_oddBend`, `timeBend_timeBend`: the inverse exchanges
  the middle knots.
* `FieldTheoryResults.CutExterior.bend_le_knot_iff`, `abs_oddBend_le_knot_iff`: the middle knot is carried.
-/

open Set Filter Topology

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {l a b h x p : ℝ}

/-- The piecewise linear map that fixes `(-∞, l]` and `[h, ∞)` and takes `a` to `b`. -/
def bend (l a b h x : ℝ) : ℝ :=
  x + (b - a) * max 0 (min ((x - l) / (a - l)) ((h - x) / (h - a)))

theorem bend_self (l a h x : ℝ) : bend l a a h x = x := by simp [bend]

theorem bend_of_le (hla : l < a) (hx : x ≤ l) : bend l a b h x = x := by
  rw [bend, max_eq_left ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, add_zero]

theorem bend_of_ge (hah : a < h) (hx : h ≤ x) : bend l a b h x = x := by
  rw [bend, max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, add_zero]

theorem bend_of_mem_left (hla : l < a) (hah : a < h) (hlx : l ≤ x) (hxa : x ≤ a) :
    bend l a b h x = l + (x - l) * ((b - l) / (a - l)) := by
  have h₁ : (x - l) / (a - l) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h₂ : 1 ≤ (h - x) / (h - a) := (one_le_div (by linarith)).2 (by linarith)
  rw [bend, min_eq_left (h₁.trans h₂), max_eq_right (div_nonneg (by linarith) (by linarith))]
  field_simp [(by linarith : a - l ≠ 0)]
  ring

theorem bend_of_mem_right (hla : l < a) (hah : a < h) (hax : a ≤ x) (hxh : x ≤ h) :
    bend l a b h x = h - (h - x) * ((h - b) / (h - a)) := by
  have h₁ : 1 ≤ (x - l) / (a - l) := (one_le_div (by linarith)).2 (by linarith)
  have h₂ : (h - x) / (h - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [bend, min_eq_right (h₂.trans h₁), max_eq_right (div_nonneg (by linarith) (by linarith))]
  field_simp [(by linarith : h - a ≠ 0)]
  ring

theorem bend_knot (hla : l < a) (hah : a < h) : bend l a b h a = b := by
  rw [bend_of_mem_left hla hah hla.le le_rfl, mul_div_cancel₀ _ (by linarith : a - l ≠ 0)]
  ring

theorem bend_mem_left (hla : l < a) (hah : a < h) (hlb : l < b) (hlx : l ≤ x) (hxa : x ≤ a) :
    bend l a b h x ∈ Icc l b := by
  rw [bend_of_mem_left hla hah hlx hxa]
  have h₁ : 0 ≤ (b - l) / (a - l) := div_nonneg (by linarith) (by linarith)
  have h₂ : (a - l) * ((b - l) / (a - l)) = b - l := mul_div_cancel₀ _ (by linarith)
  constructor <;> nlinarith

theorem bend_mem_right (hla : l < a) (hah : a < h) (hbh : b < h) (hax : a ≤ x) (hxh : x ≤ h) :
    bend l a b h x ∈ Icc b h := by
  rw [bend_of_mem_right hla hah hax hxh]
  have h₁ : 0 ≤ (h - b) / (h - a) := div_nonneg (by linarith) (by linarith)
  have h₂ : (h - a) * ((h - b) / (h - a)) = h - b := mul_div_cancel₀ _ (by linarith)
  constructor <;> nlinarith

/-- **The inverse of a bend exchanges the middle knots.** -/
theorem bend_bend (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h) (x : ℝ) :
    bend l b a h (bend l a b h x) = x := by
  rcases le_total x l with hx | hlx
  · rw [bend_of_le hla hx, bend_of_le hlb hx]
  rcases le_total h x with hx | hxh
  · rw [bend_of_ge hah hx, bend_of_ge hbh hx]
  rcases le_total x a with hxa | hax
  · obtain ⟨h₁, h₂⟩ := bend_mem_left hla hah hlb hlx hxa
    rw [bend_of_mem_left hlb hbh h₁ h₂, bend_of_mem_left hla hah hlx hxa]
    field_simp [(by linarith : a - l ≠ 0), (by linarith : b - l ≠ 0)]
    ring
  · obtain ⟨h₁, h₂⟩ := bend_mem_right hla hah hbh hax hxh
    rw [bend_of_mem_right hlb hbh h₁ h₂, bend_of_mem_right hla hah hax hxh]
    field_simp [(by linarith : h - a ≠ 0), (by linarith : h - b ≠ 0)]
    ring

theorem bend_strictMono (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h) :
    StrictMono (bend l a b h) := by
  refine Monotone.strictMono_of_injective (fun x y hxy => ?_)
    (Function.LeftInverse.injective (bend_bend hla hah hlb hbh))
  by_contra hlt
  rw [not_le] at hlt
  have hL : 0 < (b - l) / (a - l) := div_pos (by linarith) (by linarith)
  have hR : 0 < (h - b) / (h - a) := div_pos (by linarith) (by linarith)
  rcases le_total y a with hya | hay
  · rcases le_total x l with hx | hx
    · rw [bend_of_le hla hx] at hlt
      rcases le_total y l with hy | hy
      · rw [bend_of_le hla hy] at hlt; linarith
      · linarith [(bend_mem_left (b := b) hla hah hlb hy hya).1]
    · rw [bend_of_mem_left hla hah hx (hxy.trans hya),
        bend_of_mem_left hla hah (hx.trans hxy) hya] at hlt
      nlinarith
  · rcases le_total h y with hy | hy
    · rw [bend_of_ge hah hy] at hlt
      rcases le_total x l with hx | hx
      · rw [bend_of_le hla hx] at hlt; linarith
      rcases le_total h x with hx' | hx'
      · rw [bend_of_ge hah hx'] at hlt; linarith
      rcases le_total x a with hx'' | hx''
      · linarith [(bend_mem_left (b := b) hla hah hlb hx hx'').2]
      · linarith [(bend_mem_right (b := b) hla hah hbh hx'' hx').2]
    · have hy' := bend_mem_right (b := b) hla hah hbh hay hy
      rcases le_total x l with hx | hx
      · rw [bend_of_le hla hx] at hlt; linarith [hy'.1]
      rcases le_total x a with hx' | hx'
      · linarith [(bend_mem_left (b := b) hla hah hlb hx hx').2, hy'.1]
      · rw [bend_of_mem_right hla hah hx' (hxy.trans hy),
          bend_of_mem_right hla hah hay hy] at hlt
        nlinarith

theorem bend_le_knot_iff (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h) :
    bend l a b h x ≤ b ↔ x ≤ a := by
  simpa only [bend_knot hla hah] using
    (bend_strictMono hla hah hlb hbh).le_iff_le (a := x) (b := a)

theorem knot_le_bend_iff (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h) :
    b ≤ bend l a b h x ↔ a ≤ x := by
  simpa only [bend_knot hla hah] using
    (bend_strictMono hla hah hlb hbh).le_iff_le (a := a) (b := x)

theorem bend_le_iff (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h)
    (hp : p ≤ l ∨ h ≤ p) : bend l a b h x ≤ p ↔ x ≤ p := by
  have e : bend l a b h p = p := hp.elim (bend_of_le hla) (bend_of_ge hah)
  conv_lhs => rw [← e]
  exact (bend_strictMono hla hah hlb hbh).le_iff_le

theorem le_bend_iff (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h)
    (hp : p ≤ l ∨ h ≤ p) : p ≤ bend l a b h x ↔ p ≤ x := by
  have e : bend l a b h p = p := hp.elim (bend_of_le hla) (bend_of_ge hah)
  conv_lhs => rw [← e]
  exact (bend_strictMono hla hah hlb hbh).le_iff_le

/-- The bend of `[l, h]` and its mirror image, the line between fixed. -/
def oddBend (l a b h x : ℝ) : ℝ :=
  bend l a b h x - bend l a b h (-x) - x

theorem oddBend_self (l a h x : ℝ) : oddBend l a a h x = x := by simp [oddBend, bend_self]

theorem oddBend_neg (l a b h x : ℝ) : oddBend l a b h (-x) = -oddBend l a b h x := by
  simp only [oddBend, neg_neg]; ring

theorem oddBend_of_nonneg (hla : l < a) (hl : 0 ≤ l) (hx : 0 ≤ x) :
    oddBend l a b h x = bend l a b h x := by
  rw [oddBend, bend_of_le hla (by linarith : -x ≤ l)]
  ring

theorem oddBend_of_abs_le (hla : l < a) (hx : |x| ≤ l) : oddBend l a b h x = x := by
  rw [oddBend, bend_of_le hla ((le_abs_self x).trans hx),
    bend_of_le hla ((neg_le_abs x).trans hx)]
  ring

theorem oddBend_of_le_abs (hla : l < a) (hah : a < h) (hl : 0 ≤ l) (hx : h ≤ |x|) :
    oddBend l a b h x = x := by
  rcases le_total 0 x with h0 | h0
  · rw [oddBend_of_nonneg hla hl h0, bend_of_ge hah (by rwa [abs_of_nonneg h0] at hx)]
  · have := oddBend_neg l a b h (-x)
    rw [neg_neg, oddBend_of_nonneg hla hl (neg_nonneg.2 h0),
      bend_of_ge hah (by rwa [abs_of_nonpos h0] at hx), neg_neg] at this
    exact this

theorem abs_oddBend (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h) (hl : 0 ≤ l) :
    |oddBend l a b h x| = bend l a b h |x| := by
  have hpos : ∀ {y}, 0 ≤ y → |oddBend l a b h y| = bend l a b h y := fun {y} hy => by
    rw [oddBend_of_nonneg hla hl hy, abs_of_nonneg
      ((le_bend_iff hla hah hlb hbh (Or.inl hl)).2 hy)]
  rcases le_total 0 x with h0 | h0
  · rw [hpos h0, abs_of_nonneg h0]
  · rw [← abs_neg, ← oddBend_neg, hpos (neg_nonneg.2 h0), abs_of_nonpos h0]

/-- **The inverse of an odd bend exchanges the middle knots.** -/
theorem oddBend_oddBend (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h) (hl : 0 ≤ l)
    (x : ℝ) : oddBend l b a h (oddBend l a b h x) = x := by
  have hpos : ∀ {y}, 0 ≤ y → oddBend l b a h (oddBend l a b h y) = y := fun {y} hy => by
    rw [oddBend_of_nonneg hla hl hy,
      oddBend_of_nonneg hlb hl ((le_bend_iff hla hah hlb hbh (Or.inl hl)).2 hy),
      bend_bend hla hah hlb hbh]
  rcases le_total 0 x with h0 | h0
  · exact hpos h0
  · have := hpos (neg_nonneg.2 h0)
    rwa [oddBend_neg, oddBend_neg, neg_inj] at this

theorem abs_oddBend_le_knot_iff (hla : l < a) (hah : a < h) (hlb : l < b) (hbh : b < h)
    (hl : 0 ≤ l) : |oddBend l a b h x| ≤ b ↔ |x| ≤ a := by
  rw [abs_oddBend hla hah hlb hbh hl, bend_le_knot_iff hla hah hlb hbh]

section Continuity

variable {Z : Type*} [TopologicalSpace Z] {L A B H X : Z → ℝ}

theorem continuous_bend (hL : Continuous L) (hA : Continuous A) (hB : Continuous B)
    (hH : Continuous H) (hX : Continuous X) (h₁ : ∀ z, A z - L z ≠ 0) (h₂ : ∀ z, H z - A z ≠ 0) :
    Continuous fun z => bend (L z) (A z) (B z) (H z) (X z) := by
  unfold bend
  fun_prop (disch := assumption)

theorem continuous_oddBend (hL : Continuous L) (hA : Continuous A) (hB : Continuous B)
    (hH : Continuous H) (hX : Continuous X) (h₁ : ∀ z, A z - L z ≠ 0) (h₂ : ∀ z, H z - A z ≠ 0) :
    Continuous fun z => oddBend (L z) (A z) (B z) (H z) (X z) :=
  ((continuous_bend hL hA hB hH hX h₁ h₂).sub
    (continuous_bend hL hA hB hH hX.neg h₁ h₂)).sub hX

end Continuity

/-- The bend of `[0, 1/4]` about every integer, oddly. -/
def timeBend (a b T : ℝ) : ℝ :=
  round T + oddBend 0 a b (1 / 4) (T - round T)

theorem timeBend_self (a T : ℝ) : timeBend a a T = T := by simp [timeBend, oddBend_self]

theorem timeBend_add_one (a b T : ℝ) : timeBend a b (T + 1) = timeBend a b T + 1 := by
  rw [timeBend, timeBend, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  ring

section Time

variable (ha : 0 < a) (ha' : a < 1 / 4) (hb : 0 < b) (hb' : b < 1 / 4)

include ha ha' hb hb'

theorem abs_oddBend_offset_lt (T : ℝ) :
    |oddBend 0 a b (1 / 4) (T - round T)| < 1 / 2 ∨
      oddBend 0 a b (1 / 4) (T - round T) = T - round T := by
  rcases le_or_gt (1 / 4) |T - round T| with hu | hu
  · exact Or.inr (oddBend_of_le_abs ha ha' le_rfl hu)
  · left
    rw [abs_oddBend ha ha' hb hb' le_rfl]
    have := (bend_le_iff ha ha' hb hb' (Or.inr le_rfl)).2 hu.le
    linarith

theorem round_timeBend (T : ℝ) : round (timeBend a b T) = round T := by
  rcases abs_oddBend_offset_lt ha ha' hb hb' T with hu | hu
  · rw [timeBend, round_intCast_add, round_eq_zero_iff.2 ⟨(abs_lt.1 hu).1.le, (abs_lt.1 hu).2⟩,
      add_zero]
  · rw [timeBend, hu, add_sub_cancel]

theorem timeBend_timeBend (T : ℝ) : timeBend b a (timeBend a b T) = T := by
  conv_lhs => unfold timeBend
  have e := round_timeBend ha ha' hb hb' T
  rw [timeBend] at e
  rw [e, add_sub_cancel_left, oddBend_oddBend ha ha' hb hb' le_rfl, add_sub_cancel]

theorem abs_timeBend_sub_round (T : ℝ) :
    |timeBend a b T - round (timeBend a b T)| = bend 0 a b (1 / 4) |T - round T| := by
  rw [round_timeBend ha ha' hb hb', timeBend, add_sub_cancel_left,
    abs_oddBend ha ha' hb hb' le_rfl]

end Time

theorem timeBend_of_le_abs (ha : 0 < a) (ha' : a < 1 / 4) {T : ℝ}
    (hT : 1 / 4 ≤ |T - round T|) : timeBend a b T = T := by
  rw [timeBend, oddBend_of_le_abs ha ha' le_rfl hT, add_sub_cancel]

theorem continuous_timeBend {Z : Type*} [TopologicalSpace Z] {A B T : Z → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hT : Continuous T) (h₁ : ∀ z, 0 < A z) (h₂ : ∀ z, A z < 1 / 4) :
    Continuous fun z => timeBend (A z) (B z) (T z) := by
  let f : Z → ℝ → ℝ := fun z t => oddBend 0 (A z) (B z) (1 / 4) (t - 1 / 2) - (t - 1 / 2)
  have hf : Continuous (Function.uncurry f) := by
    refine (continuous_oddBend continuous_const (hA.comp continuous_fst) (hB.comp continuous_fst)
      continuous_const (continuous_snd.sub continuous_const)
      (fun z => (by simpa using (h₁ z.1).ne')) fun z => ne_of_gt (by simpa using h₂ z.1)).sub ?_
    exact continuous_snd.sub continuous_const
  have e : ∀ z, timeBend (A z) (B z) (T z) = T z + f z (Int.fract (T z + 1 / 2)) := fun z => by
    have hr : Int.fract (T z + 1 / 2) - 1 / 2 = T z - round (T z) := by
      rw [round_eq, Int.fract]; ring
    simp only [f, hr, timeBend]
    ring
  simp only [e]
  refine hT.add (ContinuousOn.comp_fract hf.continuousOn (hT.add continuous_const) fun z => ?_)
  simp only [f]
  rw [oddBend_of_le_abs (h₁ z) (h₂ z) le_rfl (by norm_num),
    oddBend_of_le_abs (h₁ z) (h₂ z) le_rfl (by norm_num)]
  ring

section Glue

variable {E ι : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] [Fintype ι]
  (e : ι → E ≃ₜ E) (U : ι → Set E)

/-- The displacements of several maps added. -/
def glueFun (f : ι → E → E) (x : E) : E :=
  x + ∑ i, (f i x - x)

omit [TopologicalSpace E] [IsTopologicalAddGroup E] in
theorem glueFun_eq {f : ι → E → E} (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hf : ∀ i, ∀ x ∉ U i, f i x = x) {i : ι} {x : E} (hx : x ∈ U i) : glueFun f x = f i x := by
  rw [glueFun, Fintype.sum_eq_single i fun j hj => ?_, add_sub_cancel]
  rw [hf j x fun hxj => Set.disjoint_left.1 (hd hj) hxj hx, sub_self]

omit [TopologicalSpace E] [IsTopologicalAddGroup E] in
theorem glueFun_eq_self {f : ι → E → E} (hf : ∀ i, ∀ x ∉ U i, f i x = x) {x : E}
    (hx : ∀ i, x ∉ U i) : glueFun f x = x := by
  rw [glueFun, Finset.sum_eq_zero fun i _ => by rw [hf i x (hx i), sub_self], add_zero]

omit [IsTopologicalAddGroup E] [Fintype ι] [AddCommGroup E] in
theorem apply_mem_of_fix (hf : ∀ i, ∀ x ∉ U i, e i x = x) {i : ι} {x : E} (hx : x ∈ U i) :
    e i x ∈ U i := by
  by_contra hx'
  exact hx' ((congrArg (· ∈ U i) ((e i).injective (hf i _ hx'))).mpr hx)

/-- **Homeomorphisms that are the identity off disjoint sets, glued.** -/
def glueMoves (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hf : ∀ i, ∀ x ∉ U i, e i x = x) : E ≃ₜ E where
  toFun := glueFun fun i => e i
  invFun := glueFun fun i => (e i).symm
  left_inv x := by
    have hf' : ∀ i, ∀ x ∉ U i, (e i).symm x = x := fun i x hx => by
      conv_lhs => rw [← hf i x hx]
      exact (e i).symm_apply_apply x
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [glueFun_eq U hd hf hi, glueFun_eq U hd hf' (apply_mem_of_fix e U hf hi)]
      exact (e i).symm_apply_apply x
    · push Not at hx
      rw [glueFun_eq_self U hf hx, glueFun_eq_self U hf' hx]
  right_inv x := by
    have hf' : ∀ i, ∀ x ∉ U i, (e i).symm x = x := fun i x hx => by
      conv_lhs => rw [← hf i x hx]
      exact (e i).symm_apply_apply x
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [glueFun_eq U hd hf' hi,
        glueFun_eq U hd hf (apply_mem_of_fix (fun i => (e i).symm) U hf' hi)]
      exact (e i).apply_symm_apply x
    · push Not at hx
      rw [glueFun_eq_self U hf' hx, glueFun_eq_self U hf hx]
  continuous_toFun := by unfold glueFun; fun_prop
  continuous_invFun := by unfold glueFun; fun_prop

variable {e U} {hd : Pairwise fun i j => Disjoint (U i) (U j)}
  {hf : ∀ i, ∀ x ∉ U i, e i x = x}

theorem glueMoves_apply {i : ι} {x : E} (hx : x ∈ U i) : glueMoves e U hd hf x = e i x :=
  glueFun_eq U hd hf hx

theorem glueMoves_apply_self {x : E} (hx : ∀ i, e i x = x) : glueMoves e U hd hf x = x := by
  show glueFun _ x = x
  rw [glueFun, Finset.sum_eq_zero fun i _ => by rw [hx i, sub_self], add_zero]

theorem glueMoves_mem_iff {i : ι} {x : E} : glueMoves e U hd hf x ∈ U i ↔ x ∈ U i := by
  refine ⟨fun hx => ?_, fun hx => by
    rw [glueMoves_apply hx]; exact apply_mem_of_fix e U hf hx⟩
  by_cases h' : ∃ j, x ∈ U j
  · obtain ⟨j, hj⟩ := h'
    rw [glueMoves_apply hj] at hx
    rcases eq_or_ne j i with rfl | hne
    · exact hj
    · exact (Set.disjoint_left.1 (hd hne) (apply_mem_of_fix e U hf hj) hx).elim
  · push Not at h'
    rwa [glueMoves_apply_self fun j => hf j x (h' j)] at hx

end Glue

end FieldTheoryResults.CutExterior

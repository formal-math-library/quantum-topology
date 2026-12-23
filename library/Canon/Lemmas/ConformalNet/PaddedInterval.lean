/-
Padding of bicoloured intervals at the colour change.
-/
import Canon.ConformalNet.Interval
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.NNReal.Defs

/-!
# Padded intervals

A bicoloured interval is padded by a white segment of length `a` and a black segment of length `b`
at the colour change, and an embedding by the identity of this segment.

## Main definitions

* `ConformalNet.BiInterval.pad`, `ConformalNet.BiInterval.Emb.pad`: the padding.
* `ConformalNet.BiInterval.WhiteEmb.pad`, `ConformalNet.BiInterval.BlackEmb.pad`: the intervals of
  one colour in the padded interval.
-/

open Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace ConformalNet

namespace BiInterval

variable {I J K : BiInterval} {L : Interval} {a b : ℝ≥0}

/-- The interval with a white segment of length `a` and a black one of length `b` put in. -/
def pad (I : BiInterval) (a b : ℝ≥0) : BiInterval :=
  ⟨⟨I.lo - a, I.hi + b, by linarith [I.lt, a.coe_nonneg, b.coe_nonneg]⟩,
    by linarith [I.lo_neg, a.coe_nonneg], by linarith [I.hi_pos, b.coe_nonneg], I.positive⟩

/-- The point of an interval that a point of the padded one comes from. -/
def unpad (a b : ℝ≥0) (x : ℝ) : ℝ :=
  if x ≤ -(a : ℝ) then x + a else if x ≤ b then 0 else x - b

theorem unpad_mem {x : ℝ} (hx : x ∈ (I.pad a b).toInterval.carrier) :
    unpad a b x ∈ I.toInterval.carrier := by
  obtain ⟨h₁, h₂⟩ : I.lo - a ≤ x ∧ x ≤ I.hi + b := hx
  unfold unpad
  split_ifs with h h'
  · exact ⟨by linarith, by linarith [I.hi_pos]⟩
  · exact ⟨I.lo_neg.le, I.hi_pos.le⟩
  · exact ⟨by linarith [I.lo_neg], by linarith⟩

namespace Emb

/-- The value at the colour change. -/
theorem apply_zero (f : Emb I J) : (f.toFun ⟨0, zero_mem_carrier I⟩ : ℝ) = 0 := by
  obtain ⟨ε, hε, hf⟩ := f.eq_self_near
  exact hf ⟨0, zero_mem_carrier I⟩ (by simpa using hε)

/-- A point that is not black goes to one that is not black. -/
theorem apply_nonpos (f : Emb I J) {x : I.toInterval.carrier} (hx : (x : ℝ) ≤ 0) :
    (f.toFun x : ℝ) ≤ 0 := by
  rcases hx.lt_or_eq with h | h
  · exact (f.apply_neg h).le
  · rw [show x = ⟨0, zero_mem_carrier I⟩ from Subtype.ext h]
    exact f.apply_zero.le

/-- A point that is not white goes to one that is not white. -/
theorem apply_nonneg (f : Emb I J) {x : I.toInterval.carrier} (hx : 0 ≤ (x : ℝ)) :
    0 ≤ (f.toFun x : ℝ) := by
  rcases hx.lt_or_eq with h | h
  · exact (f.apply_pos h).le
  · rw [show x = ⟨0, zero_mem_carrier I⟩ from Subtype.ext h.symm]
    exact f.apply_zero.ge

variable (a b) in
/-- The embedding with the identity of the segment put in. -/
def pad (f : Emb I J) : Emb (I.pad a b) (J.pad a b) where
  toFun x :=
    ⟨if (x : ℝ) ≤ -(a : ℝ) then (f.toFun ⟨unpad a b x, unpad_mem x.2⟩ : ℝ) - a
      else if (x : ℝ) ≤ b then (x : ℝ)
      else (f.toFun ⟨unpad a b x, unpad_mem x.2⟩ : ℝ) + b, by
      have h := (f.toFun ⟨unpad a b x, unpad_mem x.2⟩).2
      show _ ∈ Icc (J.lo - a) (J.hi + b)
      split_ifs with h0 h2
      · exact ⟨by linarith [h.1], by linarith [h.2, a.coe_nonneg, b.coe_nonneg]⟩
      · exact ⟨by linarith [J.lo_neg, not_le.1 h0], by linarith [J.hi_pos]⟩
      · exact ⟨by linarith [h.1, a.coe_nonneg, b.coe_nonneg], by linarith [h.2]⟩⟩
  exists_extension := by
    have ha : (0 : ℝ) ≤ a := a.coe_nonneg
    have hb : (0 : ℝ) ≤ b := b.coe_nonneg
    obtain ⟨F, hF, hf⟩ := f.toEmb.exists_extension
    obtain ⟨ε, hε, hε'⟩ := f.eq_self_near
    have h0 : ∀ᶠ x in 𝓝 (0 : ℝ), F x = x := by
      filter_upwards [Icc_mem_nhds I.lo_neg I.hi_pos, Metric.ball_mem_nhds (0 : ℝ) hε] with x hx hx'
      exact ((hf ⟨x, hx⟩).1).trans
        (hε' ⟨x, hx⟩ (by simpa [Metric.mem_ball, Real.dist_eq] using hx'))
    let G : ℝ → ℝ := fun x => if x ≤ -(a : ℝ) then F (x + a) - a else
      if x ≤ b then x else F (x - b) + b
    have hlo : ∀ t : ℝ, t < -(a : ℝ) → G =ᶠ[𝓝 t] fun x => F (x + a) - a := fun t ht => by
      filter_upwards [eventually_lt_nhds ht] with x hx
      simp [G, hx.le]
    have hhi : ∀ t : ℝ, (b : ℝ) < t → G =ᶠ[𝓝 t] fun x => F (x - b) + b := fun t ht => by
      filter_upwards [eventually_gt_nhds ht] with x hx
      simp [G, not_le.2 hx, show ¬ x ≤ -(a : ℝ) by linarith]
    have hmid : ∀ t : ℝ, -(a : ℝ) ≤ t → t ≤ b → G =ᶠ[𝓝 t] fun x => x := fun t ht ht' => by
      have hA : ∀ᶠ x in 𝓝 (-(a : ℝ)), F (x + a) = x + a :=
        ((continuous_id.add continuous_const).tendsto' (-(a : ℝ)) 0
          (neg_add_cancel _)).eventually h0
      have hB : ∀ᶠ x in 𝓝 (b : ℝ), F (x - b) = x - b :=
        ((continuous_id.sub continuous_const).tendsto' (b : ℝ) 0 (sub_self _)).eventually h0
      have ha' : ∀ᶠ x in 𝓝 t, x ≤ -(a : ℝ) → F (x + a) = x + a := by
        rcases ht.lt_or_eq with h | h
        · filter_upwards [eventually_gt_nhds h] with x hx hx0
          exact absurd hx0 (not_le.2 hx)
        · subst h
          filter_upwards [hA] with x hx _
          exact hx
      have hb' : ∀ᶠ x in 𝓝 t, (b : ℝ) < x → F (x - b) = x - b := by
        rcases ht'.lt_or_eq with h | h
        · filter_upwards [eventually_lt_nhds h] with x hx hx0
          exact absurd hx0 (not_lt.2 hx.le)
        · subst h
          filter_upwards [hB] with x hx _
          exact hx
      filter_upwards [ha', hb'] with x hx hx'
      simp only [G]
      split_ifs with h₁ h₂
      · rw [hx h₁]; ring
      · rfl
      · rw [hx' (not_le.1 h₂)]; ring
    have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun t => by
      rcases lt_or_ge t (-(a : ℝ)) with ht | ht
      · exact ((hF.comp (contDiff_id.add contDiff_const)).sub contDiff_const).contDiffAt
          |>.congr_of_eventuallyEq (hlo t ht)
      rcases le_or_gt t b with ht' | ht'
      · exact contDiff_id.contDiffAt.congr_of_eventuallyEq (hmid t ht ht')
      · exact ((hF.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
          |>.congr_of_eventuallyEq (hhi t ht')
    refine ⟨G, hG, fun x => ⟨?_, ?_⟩⟩
    · show G x = ite _ _ _
      rw [← (hf ⟨unpad a b x, unpad_mem x.2⟩).1]
      simp only [G, unpad]
      split_ifs <;> rfl
    · have hd := (hf ⟨unpad a b x, unpad_mem x.2⟩).2
      rcases lt_or_ge (x : ℝ) (-(a : ℝ)) with ht | ht
      · rw [(hlo _ ht).deriv_eq, deriv_sub_const, deriv_comp_add_const]
        simpa [unpad, ht.le] using hd
      rcases le_or_gt (x : ℝ) b with ht' | ht'
      · rw [(hmid _ ht ht').deriv_eq, deriv_id'']
        exact one_ne_zero
      · rw [(hhi _ ht').deriv_eq, deriv_add_const, deriv_comp_sub_const]
        simpa [unpad, not_le.2 ht', show ¬ (x : ℝ) ≤ -(a : ℝ) by linarith] using hd
  colours := by
    obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    refine ⟨ε, hε, fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    show ite _ _ _ = (x : ℝ)
    split_ifs with h0 h2
    · rw [hf _ (by
        simp only [unpad, if_pos h0]
        exact abs_lt.2 ⟨by linarith [a.coe_nonneg], by linarith⟩)]
      simp [unpad, h0]
    · rfl
    · rw [hf _ (by
        simp only [unpad, if_neg h0, if_neg h2]
        exact abs_lt.2 ⟨by linarith [not_le.1 h2], by linarith [b.coe_nonneg]⟩)]
      simp [unpad, h0, h2]

variable (f : Emb I J)

/-- On the white part the padded embedding is the embedding, translated. -/
theorem pad_apply_nonpos (x : (I.pad a b).toInterval.carrier) (u : I.toInterval.carrier)
    (hu : (u : ℝ) ≤ 0) (hxu : (x : ℝ) = u - a) :
    ((f.pad a b).toFun x : ℝ) = f.toFun u - a := by
  show ite _ _ _ = _
  have h : (x : ℝ) ≤ -(a : ℝ) := by linarith
  rw [if_pos h, show (⟨unpad a b x, unpad_mem x.2⟩ : I.toInterval.carrier) = u from
    Subtype.ext (by simp only [unpad, if_pos h]; linarith)]

/-- On the segment put in the padded embedding is the identity. -/
theorem pad_apply_mid (x : (I.pad a b).toInterval.carrier) (h₀ : -(a : ℝ) ≤ x)
    (h₂ : (x : ℝ) ≤ b) : ((f.pad a b).toFun x : ℝ) = x := by
  show ite _ _ _ = _
  split_ifs with h
  · rw [show (⟨unpad a b x, unpad_mem x.2⟩ : I.toInterval.carrier) = ⟨0, zero_mem_carrier I⟩
      from Subtype.ext (by simp only [unpad, if_pos h]; linarith [le_antisymm h h₀]), f.apply_zero]
    linarith [le_antisymm h h₀]
  · rfl

/-- On the black part the padded embedding is the embedding, translated. -/
theorem pad_apply_nonneg (x : (I.pad a b).toInterval.carrier) (u : I.toInterval.carrier)
    (hu : 0 ≤ (u : ℝ)) (hxu : (x : ℝ) = u + b) :
    ((f.pad a b).toFun x : ℝ) = f.toFun u + b := by
  rcases hu.lt_or_eq with h | h
  · show ite _ _ _ = _
    have h' : ¬ (x : ℝ) ≤ -(a : ℝ) := by linarith [a.coe_nonneg, b.coe_nonneg]
    have h'' : ¬ (x : ℝ) ≤ b := by linarith
    rw [if_neg h', if_neg h'',
      show (⟨unpad a b x, unpad_mem x.2⟩ : I.toInterval.carrier) = u from
        Subtype.ext (by simp only [unpad, if_neg h', if_neg h'']; linarith)]
  · rw [pad_apply_mid f x (by linarith [a.coe_nonneg, b.coe_nonneg]) (by linarith),
      show u = ⟨0, zero_mem_carrier I⟩ from Subtype.ext h.symm, f.apply_zero, hxu, ← h]

/-- The padded identity. -/
theorem pad_id : (Emb.id I).pad a b = Emb.id (I.pad a b) := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  show ite _ _ _ = (x : ℝ)
  change (if (x : ℝ) ≤ -(a : ℝ) then unpad a b x - a
    else if (x : ℝ) ≤ b then (x : ℝ) else unpad a b x + b) = x
  unfold unpad
  split_ifs <;> ring

/-- The padded composite. -/
theorem pad_comp (g : Emb J K) (f : Emb I J) :
    (g.comp f).pad a b = (g.pad a b).comp (f.pad a b) := by
  refine Emb.ext (funext fun x => Subtype.ext ?_)
  show (((g.comp f).pad a b).toFun x : ℝ) = (g.pad a b).toFun ((f.pad a b).toFun x)
  obtain ⟨h₁, h₂⟩ : I.lo - a ≤ (x : ℝ) ∧ (x : ℝ) ≤ I.hi + b := x.2
  rcases le_or_gt (x : ℝ) (-(a : ℝ)) with hx | hx
  · let u : I.toInterval.carrier :=
      ⟨(x : ℝ) + a, by linarith, by linarith [I.hi_pos]⟩
    have hu : (u : ℝ) ≤ 0 := show (x : ℝ) + a ≤ 0 by linarith
    have hxu : (x : ℝ) = u - a := show (x : ℝ) = x + a - a by ring
    rw [pad_apply_nonpos _ x u hu hxu, pad_apply_nonpos g _ (f.toFun u)
      (f.apply_nonpos (x := u) hu) (pad_apply_nonpos f x u hu hxu)]
    rfl
  rcases le_or_gt (x : ℝ) b with hx' | hx'
  · rw [pad_apply_mid _ x hx.le hx', pad_apply_mid g _
      (by rw [pad_apply_mid f x hx.le hx']; exact hx.le)
      (by rw [pad_apply_mid f x hx.le hx']; exact hx'), pad_apply_mid f x hx.le hx']
  · let u : I.toInterval.carrier :=
      ⟨(x : ℝ) - b, by linarith [I.lo_neg], by linarith⟩
    have hu : 0 ≤ (u : ℝ) := show (0 : ℝ) ≤ (x : ℝ) - b by linarith
    have hxu : (x : ℝ) = (u : ℝ) + b := show (x : ℝ) = (x : ℝ) - b + b by ring
    rw [pad_apply_nonneg _ x u hu hxu, pad_apply_nonneg g _ (f.toFun u)
      (f.apply_nonneg (x := u) hu) (pad_apply_nonneg f x u hu hxu)]
    rfl

end Emb

variable (a b) in
/-- A white interval inside the padded interval, translated by `a`. -/
def WhiteEmb.pad (g : WhiteEmb L I) : WhiteEmb L (I.pad a b) :=
  ⟨⟨fun u => ⟨(g.toFun u : ℝ) - a,
      show I.lo - a ≤ (g.toFun u : ℝ) - a by linarith [(g.toFun u).2.1],
      show (g.toFun u : ℝ) - a ≤ I.hi + b by
        linarith [(g.toFun u).2.2, a.coe_nonneg, b.coe_nonneg]⟩, by
    obtain ⟨F, hF, hf⟩ := g.toEmb.exists_extension
    refine ⟨fun t => F t - a, hF.sub contDiff_const, fun u => ⟨?_, ?_⟩⟩
    · show F u - a = _
      rw [(hf u).1]
    · rw [deriv_sub_const]
      exact (hf u).2⟩, fun u => show (g.toFun u : ℝ) - a < 0 by linarith [g.neg u, a.coe_nonneg]⟩

variable (a b) in
/-- A black interval inside the padded interval, translated by `b`. -/
def BlackEmb.pad (g : BlackEmb L I) : BlackEmb L (I.pad a b) :=
  ⟨⟨fun u => ⟨(g.toFun u : ℝ) + b,
      show I.lo - a ≤ (g.toFun u : ℝ) + b by
        linarith [(g.toFun u).2.1, a.coe_nonneg, b.coe_nonneg],
      show (g.toFun u : ℝ) + b ≤ I.hi + b by linarith [(g.toFun u).2.2]⟩, by
    obtain ⟨F, hF, hf⟩ := g.toEmb.exists_extension
    refine ⟨fun t => F t + b, hF.add contDiff_const, fun u => ⟨?_, ?_⟩⟩
    · show F u + b = _
      rw [(hf u).1]
    · rw [deriv_add_const]
      exact (hf u).2⟩, fun u => show 0 < (g.toFun u : ℝ) + b by linarith [g.pos u, b.coe_nonneg]⟩

/-- A padded white interval keeps its orientation. -/
theorem WhiteEmb.isPreserving_pad {g : WhiteEmb L I} :
    (g.pad a b).IsPreserving ↔ g.IsPreserving :=
  iff_congr
    ⟨fun h u v huv => show (g.toFun u : ℝ) < g.toFun v from
        sub_lt_sub_iff_right (a : ℝ) |>.1 (show (g.toFun u : ℝ) - a < g.toFun v - a from h huv),
      fun h u v huv => show (g.toFun u : ℝ) - a < g.toFun v - a from
        sub_lt_sub_right (show (g.toFun u : ℝ) < g.toFun v from h huv) _⟩ Iff.rfl

/-- A padded black interval keeps its orientation. -/
theorem BlackEmb.isPreserving_pad {g : BlackEmb L I} :
    (g.pad a b).IsPreserving ↔ g.IsPreserving :=
  iff_congr
    ⟨fun h u v huv => show (g.toFun u : ℝ) < g.toFun v from
        lt_of_add_lt_add_right (show (g.toFun u : ℝ) + b < g.toFun v + b from h huv),
      fun h u v huv => show (g.toFun u : ℝ) + b < g.toFun v + b from
        (add_lt_add_iff_right _).2 (h huv)⟩ Iff.rfl

/-- A white interval carried along a padded embedding. -/
theorem Emb.compWhite_pad (f : Emb I J) (g : WhiteEmb L I) :
    (f.compWhite g).pad a b = (f.pad a b).compWhite (g.pad a b) :=
  WhiteEmb.ext (funext fun u => Subtype.ext
    (Emb.pad_apply_nonpos f ((g.pad a b).toFun u) (g.toFun u) (g.neg u).le rfl).symm)

/-- A black interval carried along a padded embedding. -/
theorem Emb.compBlack_pad (f : Emb I J) (g : BlackEmb L I) :
    (f.compBlack g).pad a b = (f.pad a b).compBlack (g.pad a b) :=
  BlackEmb.ext (funext fun u => Subtype.ext
    (Emb.pad_apply_nonneg f ((g.pad a b).toFun u) (g.toFun u) (g.pos u).le rfl).symm)

end BiInterval

end ConformalNet

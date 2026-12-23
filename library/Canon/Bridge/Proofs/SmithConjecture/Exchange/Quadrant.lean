/-
The quadrant of two crossing arcs that start on one side.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Crossings

/-!
# The quadrant at a common side

Let arcs of two patterns start at two places of one side of a triangle and cross. An arc of the
second pattern crosses the first one before that crossing exactly when it starts on that side
between the two places: the quadrant between the two arcs at the side meets the rim only there.

## Main results

* `SmithConjecture.Exchange.Setting.exists_between_of_crossing`,
  `SmithConjecture.Exchange.Setting.crossing_of_between`: the two directions.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {F : Finset V} {p p' w : Finset V × ℤ}

/-- Turning an arc round exchanges its two ends. -/
theorem Setting.separates_partner_left (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') :
    Separates P t Q s (F, P.partner F p, p') ↔ Separates P t Q s (F, p, p') := by
  rw [h.separates_iff hx hz, h.separates_iff hx.partner hz]
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;>
    refine ⟨1 - a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, b, hb, fun v hv => ?_⟩
  · rw [← e v hv, onArc_partner hx]
  · rw [← e v hv, onArc_partner hx, sub_sub_cancel]

/-- Turning the second arc round keeps the separation. -/
theorem Setting.separates_partner_right (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') :
    Separates P t Q s (F, p, Q.partner F p') ↔ Separates P t Q s (F, p, p') := by
  rw [← h.separates_flip hx hz, ← h.separates_flip hx hz.partner,
    h.symm.separates_partner_left hz hx]

/-- Turning the first arc round reverses the parameter of the crossing. -/
theorem Setting.meetParam_partner_left (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') (hs : Separates P t Q s (F, p, p')) :
    meetParam P t Q s (F, P.partner F p, p') = 1 - meetParam P t Q s (F, p, p') := by
  obtain ⟨a, -, b, -, e⟩ := (h.separates_iff hx hz).1 hs
  rw [← h.eq_meetParam hx hz e]
  refine (h.eq_meetParam hx.partner hz (b := b) fun v hv => ?_).symm
  rw [onArc_partner hx, sub_sub_cancel]
  exact e v hv

/-- Turning the second arc round keeps the parameter on the first. -/
theorem Setting.meetParam_partner_right (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') (hs : Separates P t Q s (F, p, p')) :
    meetParam P t Q s (F, p, Q.partner F p') = meetParam P t Q s (F, p, p') := by
  obtain ⟨a, -, b, -, e⟩ := (h.separates_iff hx hz).1 hs
  rw [← h.eq_meetParam hx hz e]
  refine (h.eq_meetParam hx hz.partner (b := 1 - b) fun v hv => ?_).symm
  rw [onArc_partner hz, sub_sub_cancel]
  exact e v hv

/-- A place with the same sides as the opposite starting places lies between them. -/
theorem Setting.between_of_bits (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') (he : p.1 = p'.1) (hs : Separates P t Q s (F, p, p'))
    {g : Finset V} (hg : g ⊆ F) (hg2 : g.card = 2) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hoff : ¬ (g = p'.1 ∧ τ = s p') ∧ ¬ (g = p.1 ∧ τ = t p))
    (b₁ : sideBit P t F p (location g τ) = sideBit P t F p (location p'.1 (s p')))
    (b₂ : sideBit Q s F p' (location g τ) = sideBit Q s F p' (location p.1 (t p))) :
    g = p.1 ∧ τ ∈ Set.Ioo (min (t p) (s p')) (max (t p) (s p')) := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hpe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  have hpe' : p'.1 = {lo, hi} := he.symm.trans hpe
  have hne := hpe ▸ h.left_reduced.partner_fst_ne hx
  have hne' := hpe' ▸ h.right_reduced.partner_fst_ne hz
  have a₀ := h.left_placing.pos p hx.2.1
  have a₁ := h.left_placing.lt_one p hx.2.1
  have c₀ := h.right_placing.pos p' hz.2.1
  have c₁ := h.right_placing.lt_one p' hz.2.1
  have hab : t p ≠ s p' := h.noCommon p hx.2.1 p' hz.2.1 he
  have hA : IsArc lo hi r (P.partner {lo, hi, r} p).1 (t p) (t (P.partner {lo, hi, r} p)) :=
    ⟨hx.partner.2.2, P.card_fst hx.partner.2.1, hne, a₀, a₁, h.left_placing.pos _ hx.partner.2.1,
      h.left_placing.lt_one _ hx.partner.2.1⟩
  have hB : IsArc lo hi r (Q.partner {lo, hi, r} p').1 (s p') (s (Q.partner {lo, hi, r} p')) :=
    ⟨hz.partner.2.2, Q.card_fst hz.partner.2.1, hne', c₀, c₁,
      h.right_placing.pos _ hz.partner.2.1, h.right_placing.lt_one _ hz.partner.2.1⟩
  have sA := hA.isSidePoint h₁ h₂ h₃
  have sB := hB.isSidePoint h₁ h₂ h₃
  set X := location (P.partner {lo, hi, r} p).1 (t (P.partner {lo, hi, r} p)) with hX
  set Z := location (Q.partner {lo, hi, r} p').1 (s (Q.partner {lo, hi, r} p')) with hZ
  obtain ⟨ea, fa, -⟩ := base_coords h₁ h₂ h₃ (t p)
  obtain ⟨eb, fb, -⟩ := base_coords h₁ h₂ h₃ (s p')
  simp only [sideBit, arcSide, hpe, hpe', chart h₁ h₂ h₃, ← hX, ← hZ, ea, eb, fa, fb, zero_mul,
    sub_zero] at b₁ b₂
  by_cases hbase : g = {lo, hi}
  · subst hbase
    refine ⟨hpe.symm, ?_⟩
    obtain ⟨eτ, fτ, -⟩ := base_coords h₁ h₂ h₃ τ
    simp only [eτ, fτ, zero_mul, sub_zero] at b₁ b₂
    have n₁ : τ ≠ t p := fun e => hoff.2 ⟨hpe.symm, e⟩
    have n₂ : τ ≠ s p' := fun e => hoff.1 ⟨hpe'.symm, e⟩
    simp only [signBit, mul_pos_iff_of_pos_right sA.pos, mul_pos_iff_of_pos_right sB.pos,
      sub_pos] at b₁ b₂
    rcases hab.lt_or_gt with hl | hl
    · rw [if_pos hl] at b₁
      rw [if_neg hl.not_gt] at b₂
      rw [min_eq_left hl.le, max_eq_right hl.le]
      refine ⟨not_le.1 fun e => ?_, n₂.lt_or_gt.resolve_right fun e => ?_⟩
      · simp [e.not_gt] at b₁
      · simp [e] at b₂
    · rw [if_neg hl.not_gt] at b₁
      rw [if_pos hl] at b₂
      rw [min_eq_right hl.le, max_eq_left hl.le]
      refine ⟨not_le.1 fun e => ?_, n₁.lt_or_gt.resolve_right fun e => ?_⟩
      · simp [e.not_gt] at b₂
      · simp [e] at b₁
  exfalso
  have sG := isSidePoint_location h₁.ne h₂ h₃ hg hg2 hbase hτ.1 hτ.2
  have far : ∀ {a : ℝ} {Y : V → ℝ}, 0 < a → a < 1 → IsSidePoint (abscissa hi r Y) (Y r) →
      (0 < (abscissa hi r (location g τ) - a) * Y r - location g τ r * (abscissa hi r Y - a) ↔
        farHeight hi r Y < farHeight hi r (location g τ)) := by
    intro a Y ha ha' sY
    rw [farHeight, farHeight, ← slope_lt_slope_iff ha ha' sY sG, slope, slope,
      div_lt_div_iff₀ sY.pos sG.pos]
    constructor <;> intro hh <;> linarith
  simp only [signBit, mul_pos_iff_of_pos_right sA.pos, mul_pos_iff_of_pos_right sB.pos, sub_pos,
    far a₀ a₁ sA, far c₀ c₁ sB] at b₁ b₂
  obtain ⟨a, ha, b, hb, e⟩ := (h.separates_iff hx hz).1 hs
  have cross : IsCrossing {lo, hi, r} (location {lo, hi} (t p)) X (location {lo, hi} (s p')) Z
      (onArc P t {lo, hi, r} p a) := ⟨⟨a, ha.1, ha.2, fun v _ => by rw [onArc, hpe, ← hX]⟩,
    ⟨b, hb.1, hb.2, fun v hv => by rw [e v hv, onArc, hpe', ← hZ]⟩⟩
  rcases hab.lt_or_gt with hl | hl
  · have hh : farHeight hi r Z < farHeight hi r X :=
      not_le.1 fun hh => not_isCrossing h₁ h₂ h₃ hA hB hl hh cross
    rw [if_pos hl] at b₁
    rw [if_neg hl.not_gt] at b₂
    have g₁ : farHeight hi r X < farHeight hi r (location g τ) := by
      by_contra g₁
      simp [g₁] at b₁
    simp [hh.trans g₁] at b₂
  · have hh : farHeight hi r X < farHeight hi r Z :=
      not_le.1 fun hh => not_isCrossing h₁ h₂ h₃ hB hA hl hh ⟨cross.mem_snd, cross.mem_fst⟩
    rw [if_neg hl.not_gt] at b₁
    rw [if_pos hl] at b₂
    have g₂ : farHeight hi r Z < farHeight hi r (location g τ) := by
      by_contra g₂
      simp [g₂] at b₂
    simp [hh.trans g₂] at b₁

/-- An arc that crosses before the crossing starts between the two places. -/
theorem Setting.exists_between_of_crossing (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') (he : p.1 = p'.1) (hs : Separates P t Q s (F, p, p'))
    (hw : Q.IsIncidence F w) (hne : w ≠ p') (hne' : w ≠ Q.partner F p')
    (hsw : Separates P t Q s (F, p, w))
    (hlt : meetParam P t Q s (F, p, w) < meetParam P t Q s (F, p, p')) :
    (w.1 = p.1 ∧ s w ∈ Set.Ioo (min (t p) (s p')) (max (t p) (s p'))) ∨
      ((Q.partner F w).1 = p.1 ∧
        s (Q.partner F w) ∈ Set.Ioo (min (t p) (s p')) (max (t p) (s p'))) := by
  obtain ⟨a, ha, b, hb, e⟩ := (h.separates_iff hx hw).1 hsw
  have hpar := h.eq_meetParam hx hw e
  have hside : sideBit Q s F p' (location w.1 (s w)) = sideBit Q s F p' (location p.1 (t p)) := by
    rw [← sideBit_onArc_self h.right_reduced h.right_placing hz hw hne hne'
      (Set.Ioo_subset_Icc_self hb), show sideBit Q s F p' (onArc Q s F w b) =
        sideBit Q s F p' (onArc P t F p a) from
          congrArg signBit (arcSide_congr hz fun v hv => (e v hv).symm),
      h.sideBit_onArc hx hz (Set.Ioo_subset_Icc_self ha) (by rw [hpar]; exact hlt.ne)]
    simp [hpar, hlt.not_gt]
  have hend : sideBit Q s F p' (location (Q.partner F w).1 (s (Q.partner F w))) =
      sideBit Q s F p' (location p.1 (t p)) := by
    rw [← hside, ← sideBit_onArc_self h.right_reduced h.right_placing hz hw hne hne' (a := 1)
      ⟨zero_le_one, le_rfl⟩]
    exact congrArg signBit (arcSide_congr hz fun v _ => by simp [onArc])
  have off : ∀ {z}, Q.IsIncidence F z → z ≠ p' →
      ¬ (z.1 = p'.1 ∧ s z = s p') ∧ ¬ (z.1 = p.1 ∧ s z = t p) := fun hz' n =>
    ⟨fun e => n (h.right_placing.eq_of_eq hz'.2.1 hz.2.1 e.1 e.2),
      fun e => h.noCommon p hx.2.1 _ hz'.2.1 e.1.symm e.2.symm⟩
  have hone : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c := by decide
  rcases hone _ _ (sideBit P t F p (location p'.1 (s p'))) hsw with b₁ | b₁
  · exact Or.inl (h.between_of_bits hx hz he hs hw.2.2 (Q.card_fst hw.2.1)
      ⟨h.right_placing.pos w hw.2.1, h.right_placing.lt_one w hw.2.1⟩ (off hw hne) b₁ hside)
  · exact Or.inr (h.between_of_bits hx hz he hs hw.partner.2.2 (Q.card_fst hw.partner.2.1)
      ⟨h.right_placing.pos _ hw.partner.2.1, h.right_placing.lt_one _ hw.partner.2.1⟩
      (off hw.partner fun e => hne' (by rw [← e, hw.partner_partner])) b₁ hend)

/-- An arc that starts between the two places crosses before the crossing. -/
theorem Setting.crossing_of_between (h : Setting P t Q s) (hx : P.IsIncidence F p)
    (hz : Q.IsIncidence F p') (he : p.1 = p'.1) (hs : Separates P t Q s (F, p, p'))
    (hw : Q.IsIncidence F w) (hwe : w.1 = p.1)
    (hbet : s w ∈ Set.Ioo (min (t p) (s p')) (max (t p) (s p'))) :
    Separates P t Q s (F, p, w) ∧
      meetParam P t Q s (F, p, w) < meetParam P t Q s (F, p, p') := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hpe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles hx.1) hx.2.2 (P.card_fst hx.2.1)
  have hpe' : p'.1 = {lo, hi} := he.symm.trans hpe
  have hwe' : w.1 = {lo, hi} := hwe.trans hpe
  have hne := hpe ▸ h.left_reduced.partner_fst_ne hx
  have hnz := hpe' ▸ h.right_reduced.partner_fst_ne hz
  have hnew := hwe ▸ h.right_reduced.partner_fst_ne hw
  have nwp : w ≠ p' := fun e => by
    rw [e] at hbet
    rcases le_total (t p) (s p') with hl | hl
    · exact hbet.2.ne (max_eq_right hl).symm
    · exact hbet.1.ne (min_eq_right hl)
  have nwp' : w ≠ Q.partner {lo, hi, r} p' := fun e => hnz (by rw [← e, hwe'])
  have nwp'' : Q.partner {lo, hi, r} w ≠ p' := fun e => hnew (by rw [e, ← he])
  have ncut : ∀ {t₀ b₀ : ℝ}, t₀ ≠ b₀ → s w ∈ Set.Ioo (min t₀ b₀) (max t₀ b₀) →
      ((t₀ < s w ↔ t₀ < b₀) ∧ (b₀ < s w ↔ b₀ < t₀)) := by
    intro t₀ b₀ hn hm
    rcases hn.lt_or_gt with hl | hl
    · rw [min_eq_left hl.le, max_eq_right hl.le] at hm
      exact ⟨iff_of_true hm.1 hl, iff_of_false hm.2.not_gt hl.not_gt⟩
    · rw [min_eq_right hl.le, max_eq_left hl.le] at hm
      exact ⟨iff_of_false hm.2.not_gt hl.not_gt, iff_of_true hm.1 hl⟩
  obtain ⟨k₁, k₂⟩ := ncut (h.noCommon p hx.2.1 p' hz.2.1 he) hbet
  obtain ⟨ea, fa, -⟩ := base_coords h₁ h₂ h₃ (t p)
  obtain ⟨eb, fb, -⟩ := base_coords h₁ h₂ h₃ (s p')
  obtain ⟨ew, fw, -⟩ := base_coords h₁ h₂ h₃ (s w)
  have sA := isSidePoint_location h₁.ne h₂ h₃ hx.partner.2.2 (P.card_fst hx.partner.2.1) hne
    (h.left_placing.pos _ hx.partner.2.1) (h.left_placing.lt_one _ hx.partner.2.1)
  have sB := isSidePoint_location h₁.ne h₂ h₃ hz.partner.2.2 (Q.card_fst hz.partner.2.1) hnz
    (h.right_placing.pos _ hz.partner.2.1) (h.right_placing.lt_one _ hz.partner.2.1)
  have b₁ : sideBit P t {lo, hi, r} p (location w.1 (s w)) =
      sideBit P t {lo, hi, r} p (location p'.1 (s p')) := by
    simp only [sideBit, arcSide, hpe, hpe', hwe', chart h₁ h₂ h₃, ew, fw, eb, fb, zero_mul,
      sub_zero, signBit, mul_pos_iff_of_pos_right sA.pos, sub_pos, k₁]
  have b₂ : sideBit Q s {lo, hi, r} p' (location w.1 (s w)) =
      sideBit Q s {lo, hi, r} p' (location p.1 (t p)) := by
    simp only [sideBit, arcSide, hpe, hpe', hwe', chart h₁ h₂ h₃, ew, fw, ea, fa, zero_mul,
      sub_zero, signBit, mul_pos_iff_of_pos_right sB.pos, sub_pos, k₂]
  have b₂' : sideBit Q s {lo, hi, r} p'
      (location (Q.partner {lo, hi, r} w).1 (s (Q.partner {lo, hi, r} w))) =
      sideBit Q s {lo, hi, r} p' (location p.1 (t p)) := by
    rw [← b₂, ← sideBit_onArc_self h.right_reduced h.right_placing hz hw nwp nwp' (a := 1)
      ⟨zero_le_one, le_rfl⟩]
    exact congrArg signBit (arcSide_congr hz fun v _ => by simp [onArc])
  have hsep : Separates P t Q s ({lo, hi, r}, p, w) := by
    intro e
    have hb := h.between_of_bits hx hz he hs hw.partner.2.2 (Q.card_fst hw.partner.2.1)
      ⟨h.right_placing.pos _ hw.partner.2.1, h.right_placing.lt_one _ hw.partner.2.1⟩
      ⟨fun e => nwp'' (h.right_placing.eq_of_eq hw.partner.2.1 hz.2.1 e.1 e.2),
        fun e => h.noCommon p hx.2.1 _ hw.partner.2.1 e.1.symm e.2.symm⟩
      (e.symm.trans b₁) b₂'
    exact hnew hb.1
  refine ⟨hsep, ?_⟩
  obtain ⟨a, ha, b, hb, e⟩ := (h.separates_iff hx hw).1 hsep
  have hpar := h.eq_meetParam hx hw e
  obtain ⟨a', ha', b', hb', e'⟩ := (h.separates_iff hx hz).1 hs
  have hpar' := h.eq_meetParam hx hz e'
  have hne_par : a ≠ a' := fun ee => by
    obtain ⟨v, hv, hv'⟩ := onArc_ne h.right_reduced.hasNoReturn h.right_placing hz hw nwp nwp'
      (Set.Ioo_subset_Icc_self hb') (Set.Ioo_subset_Icc_self hb)
    exact hv' (by rw [← e' v hv, ← ee, e v hv])
  rw [← hpar, ← hpar']
  refine hne_par.lt_or_gt.resolve_right fun hgt => ?_
  have h1 := h.sideBit_onArc hx hz (Set.Ioo_subset_Icc_self ha) (by rw [← hpar']; exact hne_par)
  rw [show sideBit Q s {lo, hi, r} p' (onArc P t {lo, hi, r} p a) =
      sideBit Q s {lo, hi, r} p' (onArc Q s {lo, hi, r} w b) from
        congrArg signBit (arcSide_congr hz e),
    sideBit_onArc_self h.right_reduced h.right_placing hz hw nwp nwp'
      (Set.Ioo_subset_Icc_self hb), b₂,
    if_pos ((h.separates_flip hx hz).2 hs), ← hpar', if_pos hgt] at h1
  exact (by decide : ∀ a : ZMod 2, a ≠ a + 1) _ h1

end SmithConjecture.Exchange

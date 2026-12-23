/-
The field and the pair of a bulk insertion around the bottom of the loop of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.FieldArc

/-!
# The fragment at the bottom of the loop

The bulk insertion of a cap is drawn in its window: the square of the pair around the bottom of
the loop, the loop up to the square of the field, and two short straight ribbons arriving at this
square from below, all upright.

## Main definitions

* `DefectTQFT.FRS.CapPiece.fieldPart`: the fragment.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_time_of_mem_fieldPart`: where it meets the figure.
* `DefectTQFT.FRS.CapPiece.loop_mem_fieldPart`: the loop on it.
-/

open CategoryTheory Set Real RibbonGraphB
open scoped ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CapPiece

open Net (Plane)
open BulkPiece (plainLegs)

/-- A short straight ribbon arriving from below at the place `slot` of the field. -/
def fieldStub (slot s : ℝ) : Plane :=
  !₂[slot * (9 / 10 + s / 10) / 2 - 5 / 2, 29 / 10 + s / 10]

/-- The time on the loop of a point of the link. -/
def linkTime (s : ℝ) : ℝ :=
  linkStart + s * (linkEnd - linkStart)

/-- The inner ribbons. -/
def fieldCore : Fin 3 → ℝ → Plane :=
  ![fieldStub 1, fun s => loop (linkTime s), fieldStub 3]

/-- The velocities of the inner ribbons. -/
def fieldCoreVel : Fin 3 → ℝ → Plane :=
  ![fun _ => !₂[1 / 20, 1 / 10], fun s => (linkEnd - linkStart) • loopVel (linkTime s),
    fun _ => !₂[3 / 20, 1 / 10]]

theorem hasDerivAt_fieldCore (r : Fin 3) (s : ℝ) :
    HasDerivAt (fieldCore r) (fieldCoreVel r s) s := by
  have hstub : ∀ slot : ℝ, HasDerivAt (fieldStub slot) !₂[slot / 20, 1 / 10] s := fun slot => by
    have h : HasDerivAt (fun u => (u / 10) • (!₂[slot / 2, 1] : Plane) +
        !₂[slot * (9 / 10) / 2 - 5 / 2, 29 / 10]) ((1 / 10 : ℝ) • !₂[slot / 2, 1]) s :=
      (((hasDerivAt_id' s).div_const 10).smul_const _).add_const _
    have e : fieldStub slot = fun u => (u / 10) • (!₂[slot / 2, 1] : Plane) +
        !₂[slot * (9 / 10) / 2 - 5 / 2, 29 / 10] := funext fun u => by
      ext k
      fin_cases k <;> simp [fieldStub] <;> ring
    rw [e]
    refine h.congr_deriv ?_
    ext k
    fin_cases k <;> simp
    ring
  fin_cases r
  · exact hstub 1
  · exact (hasDerivAt_loop _).scomp s
      ((((hasDerivAt_id' s).mul_const (linkEnd - linkStart)).const_add linkStart).congr_deriv
        (one_mul _))
  · exact hstub 3

theorem contDiff_fieldCore (r : Fin 3) : ContDiff ℝ ∞ (fieldCore r) := by
  fin_cases r
  · refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k <;> simp [fieldCore, fieldStub] <;> fun_prop
  · exact contDiff_loop.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  · refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k <;> simp [fieldCore, fieldStub] <;> fun_prop

theorem linkTime_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    linkTime s ∈ Icc linkEnd linkStart := by
  have h := field_times.2.1
  unfold linkTime
  constructor <;> nlinarith [hs.1, hs.2]

/-- The height of the link in its range. -/
theorem height_link {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    height (sin (linkTime s)) ∈ Icc (773 / 625) 3 ∧ cos (linkTime s) ≤ 0 := by
  obtain ⟨⟨h1, h2⟩, hc⟩ := sin_mem_link (linkTime_mem hs)
  obtain ⟨hb, hb'⟩ := fieldBottom_mem
  refine ⟨⟨?_, ?_⟩, hc⟩
  · rw [← height_neg_slot]
    exact height_le_height h1 (by linarith)
  · rw [← height_fieldBottom]
    exact height_le_height h2 (by linarith)

/-- The short ribbons lie beside the loop. -/
theorem fieldStub_not_net {slot s : ℝ} (hslot : slot = 1 ∨ slot = 3) (hs : s ∈ Icc (0 : ℝ) 1) :
    fieldStub slot s ∉ net := fun h => by
  rcases mem_net_iff.1 h with ⟨t, ht⟩ | ⟨h0, -⟩
  · have e0 := congrArg (fun z : Plane => z 0) ht
    have e1 := congrArg (fun z : Plane => z 1) ht
    simp only [fieldStub, loop_zero_apply, loop_one_apply, height] at e0 e1
    have hsq := sin_sq_add_cos_sq t
    obtain ⟨h0, h1⟩ := hs
    rcases hslot with rfl | rfl <;> simp at e0 e1
    · have hc : cos t ^ 2 ≥ 1 := by nlinarith
      nlinarith [sin_le_one t, neg_one_le_sin t]
    · have hc : cos t ^ 2 ≤ 5 / 14 := by nlinarith
      nlinarith [sin_le_one t, neg_one_le_sin t]
  · obtain ⟨h0', h1⟩ := hs
    rcases hslot with rfl | rfl <;> simp [fieldStub] at h0 <;> linarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **The fragment of the bulk insertion `p`.** -/
def fieldPart (p : X.Bulk) :
    PlanePart X box 1 2 (fun j : Fin 2 => loop (slotTime false 0 j))
      (fun j : Fin 2 => raySign j • loopVel (slotTime false 0 j)) (fun _ => true) (fun _ => A) where
  Coupon := Bool
  Inner := Fin 3
  colour := ![X.bulkLeft p, A, X.bulkRight p]
  kind field := if field then .bulkField p else .pair p
  corner := fieldCorner
  base := fieldBase
  height := fieldSide
  core := fieldCore
  legs := plainLegs
  morph field := if field then (CouponKind.bulkField p : CouponKind X).morphism
    else (CouponKind.pair p : CouponKind X).morphism
  morph_left field := by cases field <;> rfl
  morph_right field := by cases field <;> rfl
  positive field := by cases field <;> norm_num [area, fieldBase, fieldSide]
  square_mem field q hq := by
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
    rw [fieldSquare_apply]
    cases field <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  square_disjoint c c' hne := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    have e1 := congrArg (fun z : Plane => z 1) e
    obtain ⟨-, h2, h3⟩ := hq
    obtain ⟨-, h2', h3'⟩ := hq'
    cases c <;> cases c' <;> first | exact hne rfl | skip
    all_goals simp [fieldSquare_apply] at e1
    all_goals linarith
  core_smooth r := (contDiff_fieldCore r).contDiffOn
  core_mem r s hs := by
    fin_cases r
    iterate 2
      first
        | exact loop_mem_box _
        | (obtain ⟨h0, h1⟩ := hs
           refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [fieldCore, fieldStub] <;> linarith)
    obtain ⟨h0, h1⟩ := hs
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [fieldCore, fieldStub] <;> linarith
  core_regular r s hs := by
    rw [(hasDerivAt_fieldCore r s).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
    intro e
    fin_cases r
    · simpa [fieldCoreVel] using congrArg (fun z : Plane => z 1) e
    · exact (smul_eq_zero.1 e).elim (sub_ne_zero.2 field_times.2.1.ne) (loopVel_ne_zero _)
    · simpa [fieldCoreVel] using congrArg (fun z : Plane => z 1) e
  core_injective r r' s hs s' hs' e := by
    have hlink : ∀ {slot u u' : ℝ}, (slot = 1 ∨ slot = 3) → u ∈ Icc (0 : ℝ) 1 →
        fieldStub slot u ≠ loop (linkTime u') := fun hslot hu h =>
      fieldStub_not_net hslot hu (h ▸ loop_mem_net _)
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    have h11 : r = 1 → r' = 1 → r = r' ∧ s = s' := by
      rintro rfl rfl
      refine ⟨rfl, ?_⟩
      have hlt := field_times
      have ht := linkTime_mem hs
      have ht' := linkTime_mem hs'
      have := injOn_loop (slotTime false 0 0) (x₁ := linkTime s) ⟨by linarith [ht.1], by
        linarith [ht.2, pi_pos]⟩ (x₂ := linkTime s')
        ⟨by linarith [ht'.1], by linarith [ht'.2, pi_pos]⟩ e
      simp only [linkTime, add_right_inj] at this
      exact mul_right_cancel₀ (sub_ne_zero.2 hlt.2.1.ne) this
    by_cases h : r = 1 ∧ r' = 1
    · exact h11 h.1 h.2
    fin_cases r <;> fin_cases r' <;> simp [fieldCore] at e e0 e1 h
    all_goals first
      | exact absurd e (hlink (Or.inl rfl) hs)
      | exact absurd e.symm (hlink (Or.inl rfl) hs')
      | exact absurd e (hlink (Or.inr rfl) hs)
      | exact absurd e.symm (hlink (Or.inr rfl) hs')
      | (obtain ⟨h0, h1⟩ := hs
         obtain ⟨h0', h1'⟩ := hs'
         simp [fieldStub] at e0 e1 ⊢
         linarith)
  core_square r c s hs q hq e := by
    have e1 := congrArg (fun z : Plane => z 1) e
    obtain ⟨-, h2, h3⟩ := hq
    obtain ⟨hs0, hs1⟩ := hs
    have hl := height_link ⟨hs0, hs1⟩
    fin_cases r <;> cases c <;> simp [fieldCore, fieldStub, fieldSquare_apply,
      loop_one_apply] at e1
    · linarith
    · refine ⟨false, by simp [plainLegs], ?_, ?_⟩ <;> simp [level] <;> linarith
    · refine ⟨true, by simp [plainLegs], ?_, ?_⟩ <;> simp [level]
      · by_contra hne
        have hpos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
        have ht := linkTime_mem ⟨hs0, hs1⟩
        have hlt : linkTime s < linkStart := by
          simp only [linkTime]
          nlinarith [field_times.2.1]
        have h96 : -(24 / 25) < sin (linkTime s) := by
          obtain ⟨-, -, hL, -, -, -⟩ := field_times
          have ha := arcsin_nonneg.2 (show (0 : ℝ) ≤ 24 / 25 by norm_num)
          rw [← sin_neg_pi_sub, ← sin_arcsin (x := -(24 / 25 : ℝ)) (by norm_num) (by norm_num)]
          refine sin_lt_sin_of_lt_of_le_pi_div_two (neg_pi_div_two_le_arcsin _) ?_ ?_
          · linarith [ht.1, field_times.1, field_times.2.2.2.2.1, pi_pos]
          · rw [arcsin_neg]
            linarith [show linkStart = -π + arcsin (24 / 25) from rfl]
        have := height_lt_height h96 (by
          linarith [(sin_mem_link ht).1.2, fieldBottom_mem.2])
        rw [height_neg_slot] at this
        linarith
      · linarith [hl.1.1]
    · refine ⟨false, by simp [plainLegs], ?_, ?_⟩ <;> simp [level]
      · by_contra hne
        have hlt1 : s < 1 := lt_of_le_of_ne hs1 hne
        have ht := linkTime_mem ⟨hs0, hs1⟩
        have hlt : linkEnd < linkTime s := by
          simp only [linkTime]
          nlinarith [field_times.2.1]
        obtain ⟨hb, hb'⟩ := fieldBottom_mem
        have h96 : sin (linkTime s) < fieldBottom := by
          rw [← sin_neg_pi_sub, ← sin_arcsin (x := fieldBottom) (by linarith) (by linarith)]
          refine sin_lt_sin_of_lt_of_le_pi_div_two ?_ (arcsin_le_pi_div_two _) ?_
          · linarith [ht.2, field_times.2.2.1]
          · linarith [show linkEnd = -π - arcsin fieldBottom from rfl]
        have := height_lt_height h96 (by linarith)
        rw [height_fieldBottom] at this
        linarith
      · linarith [hl.1.2]
    · linarith
    · refine ⟨false, by simp [plainLegs], ?_, ?_⟩ <;> simp [level] <;> linarith
  pt_mem j := loop_mem_box _
  core_pt r j s hs e := by
    obtain ⟨hs0, hs1⟩ := hs
    fin_cases r
    · exact fieldStub_not_net (Or.inl rfl) ⟨hs0, hs1⟩
        ((show fieldStub 1 s = loop (slotTime false 0 j) from e) ▸ loop_mem_net _)
    · have hlt := field_times
      have ht := linkTime_mem ⟨hs0, hs1⟩
      have := injOn_loop (slotTime false 0 0) (x₁ := linkTime s)
        ⟨by linarith [ht.1], by linarith [ht.2, pi_pos]⟩ (x₂ := slotTime false 0 j)
        (by fin_cases j <;> constructor <;> simp <;> linarith [pi_pos])
        (show loop (linkTime s) = loop (slotTime false 0 j) from e)
      fin_cases j <;> simp at this <;> linarith [ht.1, ht.2]
    · exact fieldStub_not_net (Or.inr rfl) ⟨hs0, hs1⟩
        ((show fieldStub 3 s = loop (slotTime false 0 j) from e) ▸ loop_mem_net _)
  legs_nodup c top := by cases c <;> cases top <;> simp [plainLegs]
  legs_unique c c' top x hx hx' := by
    cases c <;> cases c' <;> cases top <;> first | rfl | skip
    all_goals
      simp only [plainLegs, List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    all_goals
      rcases hx with rfl | rfl <;> simp at hx'
  legs_out c top j hj := by cases c <;> cases top <;> simp [plainLegs] at hj ⊢
  slot_leg j := ⟨if j = 0 then true else false, by fin_cases j <;> simp [plainLegs]⟩
  legs_attached c top := by
    have hside : ∀ (b : ℝ), 0 < b → ∀ (top : Bool) (w : Plane), 0 < outward top * w 1 →
        LeavesSide !₂[2, 0] !₂[0, b] top w := fun b hb top w hw => by
      refine ⟨w 0 / 2, outward top * w 1 / b, div_pos hw hb, ?_⟩
      ext k
      fin_cases k <;> simp
      field_simp
      cases top <;> simp [outward]
    have hd : ∀ r s, s ∈ Icc (0 : ℝ) 1 →
        derivWithin (fieldCore r) (Icc 0 1) s = fieldCoreVel r s := fun r s hs =>
      (hasDerivAt_fieldCore r s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    obtain ⟨hb, hb'⟩ := fieldBottom_mem
    obtain ⟨ht, ht'⟩ := fieldTop_mem
    have hsb := sin_arcsin (x := fieldBottom) (by linarith) (by linarith)
    have hst := sin_arcsin (x := fieldTop) (by linarith) (by linarith)
    have hs24 := sin_arcsin (x := (24 / 25 : ℝ)) (by norm_num) (by norm_num)
    have hc24 : cos (arcsin (24 / 25 : ℝ)) = 7 / 25 := by
      rw [cos_arcsin, show (1 - (24 / 25 : ℝ) ^ 2) = (7 / 25) ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
    have hcb : cos (arcsin fieldBottom) ∈ Ioo (1 / 2 : ℝ) 1 := by
      rw [cos_arcsin]
      exact ⟨(lt_sqrt (by norm_num)).2 (by nlinarith), (sqrt_lt' one_pos).2 (by nlinarith)⟩
    have hct : cos (arcsin fieldTop) ∈ Ioo (1 / 2 : ℝ) 1 := by
      rw [cos_arcsin]
      exact ⟨(lt_sqrt (by norm_num)).2 (by nlinarith), (sqrt_lt' one_pos).2 (by nlinarith)⟩
    have elink : linkTime 0 = linkStart ∧ linkTime 1 = linkEnd := by simp [linkTime]
    have hneg : linkEnd - linkStart < 0 := sub_neg.2 field_times.2.1
    cases c <;> cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · refine ⟨[11 / 50, 39 / 50], by simp [List.sortedLT_iff_pairwise]; norm_num, by norm_num,
        .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil)⟩
      · rw [fieldSquare_apply]
        ext k
        fin_cases k <;> simp [fieldCore, elink.1, linkStart, loop_one_apply, level, cos_add,
          sin_add, hs24, hc24] <;> norm_num [height]
      · rw [hd _ _ (by simp [level])]
        refine hside _ (by norm_num) _ _ ?_
        simp [fieldCoreVel, level, outward, elink.1, linkStart, loopVel, cos_add, sin_add, hs24,
          hc24]
        exact mul_neg_of_neg_of_pos hneg (by norm_num)
      · rw [fieldSquare_apply]
        ext k
        fin_cases k <;> simp [slotTime_zero.2, loop_one_apply, level, hs24, hc24] <;>
          norm_num [height]
      · refine hside _ (by norm_num) _ _ ?_
        simp [slotTime_zero.2, raySign, loopVel, outward, hs24, hc24]
        norm_num
    · refine ⟨[1 / 4, 5 / 4 - cos (arcsin fieldBottom), 3 / 4],
        by simp [List.sortedLT_iff_pairwise]; exact ⟨⟨by linarith [hcb.2], by norm_num⟩,
          by linarith [hcb.1]⟩, ?_, .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil))⟩
      · simp
        exact ⟨by norm_num, ⟨by linarith [hcb.2], by linarith [hcb.1]⟩, by norm_num⟩
      · rw [fieldSquare_apply]
        ext k
        fin_cases k <;> simp [fieldCore, fieldStub, level] <;> norm_num
      · rw [hd _ _ (by simp [level])]
        refine hside _ one_pos _ _ ?_
        simp [fieldCoreVel, outward]
      · rw [fieldSquare_apply]
        ext k
        fin_cases k <;> simp [fieldCore, elink.2, linkEnd, loop_one_apply, level, cos_sub,
          sin_sub, hsb, height_fieldBottom]
        ring
      · rw [hd _ _ (by simp [level])]
        refine hside _ one_pos _ _ ?_
        simp [fieldCoreVel, level, outward, elink.2, linkEnd, loopVel, cos_sub, sin_sub, hsb]
        exact mul_neg_of_neg_of_pos hneg (mul_pos (by linarith) (by linarith [hcb.1]))
      · rw [fieldSquare_apply]
        ext k
        fin_cases k <;> simp [fieldCore, fieldStub, level] <;> norm_num
      · rw [hd _ _ (by simp [level])]
        refine hside _ one_pos _ _ ?_
        simp [fieldCoreVel, outward]
    · refine ⟨[5 / 4 - cos (arcsin fieldTop)], by simp [List.sortedLT_iff_pairwise],
        by simp; exact ⟨by linarith [hct.2], by linarith [hct.1]⟩, .cons ⟨?_, ?_⟩ .nil⟩
      · rw [fieldSquare_apply]
        ext k
        fin_cases k <;> simp [slotTime_zero.1, loop_one_apply, level, cos_sub, sin_sub, hst,
          height_fieldTop] <;> ring
      · refine hside _ one_pos _ _ ?_
        simp [slotTime_zero.1, raySign, loopVel, outward, cos_sub, sin_sub, hst]
        exact mul_pos (by linarith) (by linarith [hct.1])

omit [RightRigidCategory C] in
/-- **Where the fragment meets the figure.** -/
theorem exists_time_of_mem_fieldPart (p : X.Bulk) {z : Plane} (hz : z ∈ (fieldPart p).image)
    (hnet : z ∈ net) : ∃ t ∈ Icc (slotTime false 0 0) (slotTime false 0 1), loop t = z := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := field_times
  rcases hz with hz | hz
  · obtain ⟨field, q, hq, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨t, ht, e, -⟩ := exists_time_of_mem_square field hq hnet
    refine ⟨t, ?_, e⟩
    cases field <;> simp [squareTimes] at ht <;> constructor <;> linarith
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hz
    fin_cases r
    · exact absurd hnet (fieldStub_not_net (Or.inl rfl) hs)
    · have ht := linkTime_mem hs
      exact ⟨linkTime s, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · exact absurd hnet (fieldStub_not_net (Or.inr rfl) hs)

omit [RightRigidCategory C] in
/-- **The loop on the fragment.** -/
theorem loop_mem_fieldPart (p : X.Bulk) {t : ℝ}
    (ht : t ∈ Icc (slotTime false 0 0) (slotTime false 0 1)) :
    (∃ c, loop t ∈ (fieldPart p).square c '' unitSquare) ∨
      loop t ∈ (fieldPart p).core (1 : Fin 3) '' Icc 0 1 := by
  rcases le_total t linkEnd with h | h
  · exact Or.inl ⟨true, loop_mem_square true ⟨ht.1, h⟩⟩
  rcases le_total t linkStart with h' | h'
  · refine Or.inr ⟨(linkStart - t) / (linkStart - linkEnd), ?_, ?_⟩
    · have hpos : 0 < linkStart - linkEnd := sub_pos.2 field_times.2.1
      rw [mem_Icc, div_le_one hpos]
      exact ⟨div_nonneg (by linarith) hpos.le, by linarith⟩
    · show loop (linkTime _) = loop t
      congr 1
      have : linkStart - linkEnd ≠ 0 := (sub_pos.2 field_times.2.1).ne'
      rw [linkTime]
      field_simp
      ring
  · exact Or.inl ⟨false, loop_mem_square false ⟨h', ht.2⟩⟩

end DefectTQFT.FRS.CapPiece

end

import Canon.Lemmas.Blob.Markings

/-! # Merging the arrows in a window

For a window `[a, b]` shorter than the circle with unmarked ends, `Marking.merge` replaces the
marked points inside it by its midpoint, carrying the composite of their arrows. It preserves the
composites over intervals whose ends lie outside the window, absorbs merges of smaller windows and
commutes with merges of disjoint windows.
-/

namespace BlobComplex

open CategoryTheory Set

universe w v

variable {C : Type w} [Category.{v} C]

/-- A point of the circle outside the open window `(a, b)`. -/
def IsOutside (a b : ℝ) (x : UnitAddCircle) : Prop := ∀ y ∈ Ioo a b, (y : UnitAddCircle) ≠ x

/-- Either a point lies in the open window or it is outside it. -/
theorem isOutside_or_exists (a b : ℝ) (x : UnitAddCircle) :
    IsOutside a b x ∨ ∃ y ∈ Ioo a b, (y : UnitAddCircle) = x := by
  rw [or_iff_not_imp_right]
  exact fun h y hy he ↦ h ⟨y, hy, he⟩

/-- A number in `(a, a+1]` represents an outside point exactly when it is at least `b`. -/
theorem isOutside_coe_iff {a b y : ℝ} (hb : b ≤ a + 1) (hy : y ∈ Ioc a (a + 1)) :
    IsOutside a b (y : UnitAddCircle) ↔ b ≤ y := by
  refine ⟨fun h ↦ not_lt.1 fun hlt ↦ h y ⟨hy.1, hlt⟩ rfl, fun h z hz he ↦ ?_⟩
  have h' := congrArg (fun x ↦ (AddCircle.equivIoc (1 : ℝ) a x : ℝ)) he
  simp only [AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := a) ⟨hz.1, hz.2.le.trans hb⟩,
    AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) hy] at h'
  linarith [hz.2]

/-- The left end of a window is outside it. -/
theorem isOutside_left {a b : ℝ} (hb : b ≤ a + 1) : IsOutside a b (a : UnitAddCircle) := by
  rw [← AddCircle.coe_add_period (1 : ℝ) a]
  exact (isOutside_coe_iff hb ⟨by linarith, le_rfl⟩).2 hb

/-- The right end of a window is outside it. -/
theorem isOutside_right {a b : ℝ} (hab : a < b) (hb : b ≤ a + 1) : IsOutside a b (b : UnitAddCircle) :=
  (isOutside_coe_iff hb ⟨hab, hb⟩).2 le_rfl

namespace Marking

variable (X : Marking C)

/-- A window: an interval shorter than the circle whose ends are unmarked. -/
structure IsWindow (a b : ℝ) : Prop where
  lt : a < b
  lt_add_one : b < a + 1
  left_notMem : (a : UnitAddCircle) ∉ X.pts
  right_notMem : (b : UnitAddCircle) ∉ X.pts

open Classical in
/-- The arrow at a point after merging the window `(a, b)`. -/
noncomputable def mergedArr (a b : ℝ) (x : UnitAddCircle) : Arrow C :=
  if (AddCircle.equivIoc (1 : ℝ) a x : ℝ) < b then
    if (AddCircle.equivIoc (1 : ℝ) a x : ℝ) < (a + b) / 2 then Arrow.mk (𝟙 (X.arr a).right)
    else if (AddCircle.equivIoc (1 : ℝ) a x : ℝ) = (a + b) / 2 then X.composite a b
    else Arrow.mk (𝟙 (X.arr b).right)
  else X.arr x

/-- Outside the window the arrows are unchanged. -/
theorem mergedArr_of_isOutside {a b : ℝ} {x : UnitAddCircle} (hx : IsOutside a b x) :
    X.mergedArr a b x = X.arr x := by
  refine if_neg fun h ↦ hx _ ⟨(AddCircle.equivIoc (1 : ℝ) a x).2.1, h⟩ ?_
  exact (AddCircle.equivIoc (1 : ℝ) a).symm_apply_apply x

/-- The arrows inside the window after merging. -/
theorem mergedArr_coe {a b y : ℝ} (hb : b < a + 1) (hy : y ∈ Ioo a b) :
    X.mergedArr a b (y : UnitAddCircle) = if y < (a + b) / 2 then Arrow.mk (𝟙 (X.arr a).right)
      else if y = (a + b) / 2 then X.composite a b else Arrow.mk (𝟙 (X.arr b).right) := by
  have h : (AddCircle.equivIoc (1 : ℝ) a (y : UnitAddCircle) : ℝ) = y := by
    rw [AddCircle.equivIoc_coe_eq ⟨hy.1, (hy.2.trans hb).le⟩]
  rw [mergedArr, h, if_pos hy.2]

open Classical in
/-- The marking with the window `(a, b)` merged into its midpoint. -/
noncomputable def merge (a b : ℝ) : Marking C :=
  if h : X.IsWindow a b then
    { pts := insert (((a + b) / 2 : ℝ) : UnitAddCircle) (X.pts.filter fun x ↦ IsOutside a b x)
      arr := X.mergedArr a b
      arr_eq := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_filter, not_or, not_and] at hx
        rcases isOutside_or_exists a b x with ho | ⟨y, hy, rfl⟩
        · rw [X.mergedArr_of_isOutside ho]
          exact X.arr_eq x fun hp ↦ hx.2 hp ho
        · rw [X.mergedArr_coe h.lt_add_one hy]
          have hym : y ≠ (a + b) / 2 := fun he ↦ hx.1 (by rw [he])
          by_cases hlt : y < (a + b) / 2
          · rw [if_pos hlt]
            rfl
          · rw [if_neg hlt, if_neg hym]
            rfl
      adjacent := by
        intro u v huv hno
        have hper : ∀ (r : ℝ) (n : ℤ), ((r + n : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
          intro r n
          rw [AddCircle.coe_add]
          have : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
          rw [this, add_zero]
        obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 1) u a
        rw [zsmul_one] at hn
        rw [← hper u n, ← hper v n]
        set u' := u + (n : ℝ) with hu'
        set v' := v + (n : ℝ) with hv'
        have huv' : u' < v' := by rw [hu', hv']; linarith
        have hno' : ∀ w ∈ Ioo u' v',
            (w : UnitAddCircle) ∉ insert (((a + b) / 2 : ℝ) : UnitAddCircle) (X.pts.filter fun x ↦ IsOutside a b x) := by
          intro w hw hp
          refine hno (w - n) ⟨by linarith [hw.1], by linarith [hw.2]⟩ ?_
          rwa [← hper (w - n) n, sub_add_cancel]
        have hlt := h.lt
        have hb := h.lt_add_one
        have hra : X.mergedArr a b (a : UnitAddCircle) = X.arr a :=
          X.mergedArr_of_isOutside (isOutside_left hb.le)
        have hla : (X.arr (a : UnitAddCircle)).left = (X.arr (a : UnitAddCircle)).right :=
          (X.right_eq_left h.left_notMem).symm
        by_cases hum : u' < (a + b) / 2
        · have hvm : v' ≤ (a + b) / 2 := not_lt.1 fun hgt ↦
            hno' _ ⟨hum, hgt⟩ (Finset.mem_insert_self _ _)
          have hR : (X.mergedArr a b (u' : UnitAddCircle)).right = (X.arr a).right := by
            rcases hn.1.eq_or_lt with he | hgt
            · rw [← he, hra]
            · rw [X.mergedArr_coe hb ⟨hgt, by linarith⟩, if_pos hum]
              rfl
          rw [hR, X.mergedArr_coe hb ⟨by linarith [hn.1], by linarith⟩]
          rcases hvm.eq_or_lt with he | hlt'
          · rw [if_neg he.ge.not_gt, if_pos he, X.composite_left h.lt.le hb.le]
          · rw [if_pos hlt']
            rfl
        · rw [not_lt] at hum
          have hvm : v' ≤ (a + b) / 2 + 1 := not_lt.1 fun hgt ↦
            hno' _ ⟨by linarith [hn.2], hgt⟩ (by
              rw [AddCircle.coe_add_period]
              exact Finset.mem_insert_self _ _)
          set M := max u' b with hM
          have hR : (X.mergedArr a b (u' : UnitAddCircle)).right = (X.arr M).right := by
            rcases lt_or_ge u' b with hub | hub
            · rw [X.mergedArr_coe hb ⟨by linarith, hub⟩, if_neg hum.not_gt, hM,
                max_eq_right hub.le]
              split_ifs
              · exact X.composite_right h.lt.le hb.le
              · rfl
            · rw [X.mergedArr_of_isOutside ((isOutside_coe_iff hb.le ⟨by linarith, hn.2.le⟩).2
                hub), hM, max_eq_left hub]
          rw [hR]
          by_cases hvb : v' ≤ b
          · have hMb : M = b := max_eq_right (by linarith)
            rw [hMb]
            rcases hvb.eq_or_lt with he | hlt'
            · rw [he, X.mergedArr_of_isOutside (isOutside_right h.lt hb.le)]
              exact X.right_eq_left h.right_notMem
            · rw [X.mergedArr_coe hb ⟨by linarith, hlt'⟩, if_neg (by linarith),
                if_neg (by linarith)]
              rfl
          · rw [not_le] at hvb
            have hMlt : M < min v' (a + 1) :=
              max_lt (lt_min huv' hn.2) (lt_min hvb hb)
            have hfree : ∀ w ∈ Ioo M (min v' (a + 1)), (w : UnitAddCircle) ∉ X.pts := by
              intro w hw hp
              refine hno' w ⟨(le_max_left _ _).trans_lt hw.1, hw.2.trans_le (min_le_left _ _)⟩
                (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp, ?_⟩))
              exact (isOutside_coe_iff hb.le ⟨by linarith [(le_max_right u' b).trans_lt hw.1],
                hw.2.le.trans (min_le_right _ _)⟩).2 ((le_max_right u' b).trans hw.1.le)
            rw [X.adjacent M _ hMlt hfree]
            by_cases hva : v' ≤ a + 1
            · rw [min_eq_left hva, X.mergedArr_of_isOutside ((isOutside_coe_iff hb.le
                ⟨by linarith, hva⟩).2 hvb.le)]
            · rw [not_le] at hva
              have hshift : ((v' : ℝ) : UnitAddCircle) = ((v' - 1 : ℝ) : UnitAddCircle) := by
                conv_lhs => rw [← sub_add_cancel v' 1]
                exact AddCircle.coe_add_period 1 _
              rw [min_eq_right hva.le, AddCircle.coe_add_period, hla, hshift,
                X.mergedArr_coe hb ⟨by linarith, by linarith⟩]
              rcases (show v' - 1 ≤ (a + b) / 2 by linarith).eq_or_lt with he | hlt'
              · rw [if_neg he.ge.not_gt, if_pos he, X.composite_left h.lt.le hb.le]
              · rw [if_pos hlt']
                rfl }
  else X

/-- Merging leaves the arrows outside the window unchanged. -/
theorem merge_arr_of_isOutside {a b : ℝ} {x : UnitAddCircle} (hx : IsOutside a b x) :
    (X.merge a b).arr x = X.arr x := by
  rw [merge]
  split_ifs
  · exact X.mergedArr_of_isOutside hx
  · rfl

/-- The marked points of a merged marking. -/
theorem mem_merge_pts {a b : ℝ} (h : X.IsWindow a b) {x : UnitAddCircle} :
    x ∈ (X.merge a b).pts ↔ x = (((a + b) / 2 : ℝ) : UnitAddCircle) ∨ x ∈ X.pts ∧ IsOutside a b x := by
  classical
  rw [merge, dif_pos h]
  simp

/-- Outside the window merging keeps the marked points. -/
theorem mem_merge_pts_of_isOutside {a b : ℝ} {x : UnitAddCircle} (hx : IsOutside a b x) :
    x ∈ (X.merge a b).pts ↔ x ∈ X.pts := by
  by_cases h : X.IsWindow a b
  · rw [X.mem_merge_pts h]
    refine ⟨?_, fun hp ↦ Or.inr ⟨hp, hx⟩⟩
    rintro (rfl | hp)
    · exact absurd rfl (hx _ ⟨by linarith [h.lt], by linarith [h.lt]⟩)
    · exact hp.1
  · rw [merge, dif_neg h]

/-- The arrows of a merged marking inside the window. -/
theorem merge_arr_coe {a b y : ℝ} (h : X.IsWindow a b) (hy : y ∈ Ioo a b) :
    (X.merge a b).arr y = if y < (a + b) / 2 then Arrow.mk (𝟙 (X.arr a).right)
      else if y = (a + b) / 2 then X.composite a b else Arrow.mk (𝟙 (X.arr b).right) := by
  rw [merge, dif_pos h]
  exact X.mergedArr_coe h.lt_add_one hy

/-- Merging keeps the composite over the window. -/
theorem composite_merge {a b : ℝ} (h : X.IsWindow a b) :
    (X.merge a b).composite a b = X.composite a b := by
  have hlt := h.lt
  have hb := h.lt_add_one
  have hmid : ∀ w ∈ Ioc a b, w ≠ (a + b) / 2 → (w : UnitAddCircle) ∉ (X.merge a b).pts := by
    intro w hw hne hp
    rcases (X.mem_merge_pts h).1 hp with he | ⟨hp, ho⟩
    · exact hne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
        ⟨hw.1.le, by linarith [hw.2]⟩ ⟨by linarith, by linarith⟩).1 he)
    · rw [isOutside_coe_iff hb.le ⟨hw.1, by linarith [hw.2]⟩] at ho
      exact h.right_notMem (by rwa [le_antisymm hw.2 ho] at hp)
  rw [(X.merge a b).composite_add (v := (a + b) / 2) (by linarith) (by linarith) hb.le,
    (X.merge a b).composite_of_right_only (by linarith) (by linarith)
      fun w hw ↦ hmid w ⟨hw.1, by linarith [hw.2]⟩ hw.2.ne,
    (X.merge a b).composite_of_no_pts (by linarith)
      fun w hw ↦ hmid w ⟨by linarith [hw.1], hw.2⟩ hw.1.ne',
    X.merge_arr_coe h ⟨by linarith, by linarith⟩, if_neg (lt_irrefl _), if_pos rfl]
  exact arrowComp_id_right rfl

/-- Merging keeps composites over intervals outside the window. -/
theorem composite_merge_of_isOutside {a b u v : ℝ} (huv : u ≤ v) (hv : v ≤ u + 1)
    (ho : ∀ w ∈ Icc u v, IsOutside a b (w : UnitAddCircle)) :
    (X.merge a b).composite u v = X.composite u v :=
  (X.merge a b).composite_congr X hv
    (by rw [X.merge_arr_of_isOutside (ho u ⟨le_rfl, huv⟩)])
    (fun w hw ↦ X.mem_merge_pts_of_isOutside (ho w ⟨hw.1.le, hw.2⟩))
    fun w hw _ ↦ X.merge_arr_of_isOutside (ho w ⟨hw.1.le, hw.2⟩)

/-- Markings that agree outside a window and have the same composite there merge to the same
marking. -/
theorem merge_congr {Y : Marking C} {a b : ℝ} (hX : X.IsWindow a b) (hY : Y.IsWindow a b)
    (hp : ∀ x, IsOutside a b x → (x ∈ X.pts ↔ x ∈ Y.pts))
    (ha : ∀ x, IsOutside a b x → X.arr x = Y.arr x)
    (hc : X.composite a b = Y.composite a b) : X.merge a b = Y.merge a b := by
  refine ext' _ ?_ fun x ↦ ?_
  · ext x
    rw [X.mem_merge_pts hX, Y.mem_merge_pts hY]
    exact or_congr_right (and_congr_left fun ho ↦ hp x ho)
  · rcases isOutside_or_exists a b x with ho | ⟨y, hy, rfl⟩
    · rw [X.merge_arr_of_isOutside ho, Y.merge_arr_of_isOutside ho, ha x ho]
    · rw [X.merge_arr_coe hX hy, Y.merge_arr_coe hY hy, hc,
        ha _ (isOutside_left hX.lt_add_one.le), ha _ (isOutside_right hX.lt hX.lt_add_one.le)]

/-- A window of the marking stays one after merging a window it is outside of. -/
theorem IsWindow.merge {a b c d : ℝ} (h : X.IsWindow c d) (hc : IsOutside a b (c : UnitAddCircle))
    (hd : IsOutside a b (d : UnitAddCircle)) : (X.merge a b).IsWindow c d :=
  ⟨h.lt, h.lt_add_one, fun hp ↦ h.left_notMem ((X.mem_merge_pts_of_isOutside hc).1 hp),
    fun hp ↦ h.right_notMem ((X.mem_merge_pts_of_isOutside hd).1 hp)⟩

/-- Merging a smaller window first does not change the merge of the larger one. -/
theorem merge_merge_of_subset {a b c d : ℝ} (hs : X.IsWindow a b) (h : X.IsWindow c d)
    (hca : c ≤ a) (hbd : b ≤ d) : (X.merge a b).merge c d = X.merge c d := by
  have hlt := hs.lt
  have hd1 := h.lt_add_one
  have hsub : ∀ x, IsOutside c d x → IsOutside a b x := fun x ho y hy ↦
    ho y ⟨hca.trans_lt hy.1, hy.2.trans_le hbd⟩
  have hout : ∀ w, a - 1 < w → w ≤ a → b - 1 ≤ w → IsOutside a b (w : UnitAddCircle) := by
    intro w h1 h2 h3
    rw [← AddCircle.coe_add_period (1 : ℝ) w]
    exact (isOutside_coe_iff hs.lt_add_one.le ⟨by linarith, by linarith⟩).2 (by linarith)
  refine (X.merge a b).merge_congr
    (h.merge _ (hsub _ (isOutside_left hd1.le)) (hsub _ (isOutside_right h.lt hd1.le))) h
    (fun x ho ↦ X.mem_merge_pts_of_isOutside (hsub x ho))
    (fun x ho ↦ X.merge_arr_of_isOutside (hsub x ho)) ?_
  rw [(X.merge a b).composite_add (v := a) hca (by linarith) hd1.le,
    (X.merge a b).composite_add (v := b) hlt.le hbd (by linarith),
    X.composite_add (v := a) hca (by linarith) hd1.le,
    X.composite_add (v := b) hlt.le hbd (by linarith), X.composite_merge hs,
    X.composite_merge_of_isOutside hca (by linarith) fun w hw ↦
      hout w (by linarith [hw.1]) hw.2 (by linarith [hw.1]),
    X.composite_merge_of_isOutside hbd (by linarith) fun w hw ↦
      (isOutside_coe_iff hs.lt_add_one.le ⟨by linarith [hw.1], by linarith [hw.2]⟩).2 hw.1]

/-- Merges of disjoint windows commute. -/
theorem merge_comm {a b c d : ℝ} (h : X.IsWindow a b) (h' : X.IsWindow c d)
    (hdisj : ∀ y ∈ Icc a b, ∀ z ∈ Icc c d, (y : UnitAddCircle) ≠ z) :
    (X.merge a b).merge c d = (X.merge c d).merge a b := by
  have ho : ∀ y ∈ Icc a b, IsOutside c d (y : UnitAddCircle) := fun y hy z hz ↦
    (hdisj y hy z (Ioo_subset_Icc_self hz)).symm
  have ho' : ∀ z ∈ Icc c d, IsOutside a b (z : UnitAddCircle) := fun z hz y hy ↦
    hdisj y (Ioo_subset_Icc_self hy) z hz
  have hA : (X.merge c d).IsWindow a b :=
    h.merge _ (ho a (left_mem_Icc.2 h.lt.le)) (ho b (right_mem_Icc.2 h.lt.le))
  have hB : (X.merge a b).IsWindow c d :=
    h'.merge _ (ho' c (left_mem_Icc.2 h'.lt.le)) (ho' d (right_mem_Icc.2 h'.lt.le))
  refine ext' _ ?_ fun x ↦ ?_
  · ext x
    rw [(X.merge a b).mem_merge_pts hB, (X.merge c d).mem_merge_pts hA, X.mem_merge_pts h,
      X.mem_merge_pts h']
    constructor
    · rintro (rfl | ⟨rfl | ⟨hp, h1⟩, h2⟩)
      exacts [Or.inr ⟨Or.inl rfl, ho' _ ⟨by linarith [h'.lt], by linarith [h'.lt]⟩⟩, Or.inl rfl,
        Or.inr ⟨Or.inr ⟨hp, h2⟩, h1⟩]
    · rintro (rfl | ⟨rfl | ⟨hp, h1⟩, h2⟩)
      exacts [Or.inr ⟨Or.inl rfl, ho _ ⟨by linarith [h.lt], by linarith [h.lt]⟩⟩, Or.inl rfl,
        Or.inr ⟨Or.inr ⟨hp, h2⟩, h1⟩]
  · rcases isOutside_or_exists a b x with hxa | ⟨y, hy, rfl⟩
    · rw [(X.merge c d).merge_arr_of_isOutside hxa]
      rcases isOutside_or_exists c d x with hxc | ⟨z, hz, rfl⟩
      · rw [(X.merge a b).merge_arr_of_isOutside hxc, X.merge_arr_of_isOutside hxa,
          X.merge_arr_of_isOutside hxc]
      · rw [(X.merge a b).merge_arr_coe hB hz, X.merge_arr_coe h' hz,
          X.composite_merge_of_isOutside h'.lt.le h'.lt_add_one.le ho',
          X.merge_arr_of_isOutside (ho' c (left_mem_Icc.2 h'.lt.le)),
          X.merge_arr_of_isOutside (ho' d (right_mem_Icc.2 h'.lt.le))]
    · rw [(X.merge a b).merge_arr_of_isOutside (ho y (Ioo_subset_Icc_self hy)),
        (X.merge c d).merge_arr_coe hA hy, X.merge_arr_coe h hy,
        X.composite_merge_of_isOutside h.lt.le h.lt_add_one.le ho,
        X.merge_arr_of_isOutside (ho a (left_mem_Icc.2 h.lt.le)),
        X.merge_arr_of_isOutside (ho b (right_mem_Icc.2 h.lt.le))]

end Marking

end BlobComplex

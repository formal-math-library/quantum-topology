import Canon.Lemmas.Blob.Shift
import Canon.Lemmas.BlobComplex.CircleEvaluation

/-! # Fields on the circle as the module of markings

The fields of the blob complex of the circle are linearly equivalent to the module of markings,
evaluation along an arc corresponding to the merge of a window lying over the arc.

## Main results

* `BlobComplex.fieldsEquiv`: the equivalence.
* `BlobComplex.fieldsEquiv_evaluateWithin`: evaluation becomes merging.
-/

namespace BlobComplex

open CategoryTheory Set Function

universe u v w

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]

/-- Conjugating by equalities of objects gives the same arrow. -/
theorem mk_eqToHom_conj {a a' b b' : C} (f : a ⟶ b) (h : a' = a) (h' : b = b') :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

/-- The word of the composite of a path is the product of the words. -/
theorem of_listComposite : ∀ {c d : C} {l : List (Arrow C)}, IsPath c l d →
    ArrowWord.of (listComposite c l) =
      ArrowWord.mk (𝟙 c) * (l.map ArrowWord.of).prod
  | _, _, [], _ => by simp [listComposite, ArrowWord.mk]
  | c, d, a :: l, h => by
    obtain ⟨rfl, h2⟩ := h
    have hm : ∀ f g : Arrow C, f.right = g.left →
        ArrowWord.of f * ArrowWord.of g = ArrowWord.of (arrowComp f g) := by
      intro f g hfg
      show ArrowWord.mul _ _ = _
      simp [ArrowWord.mul, arrowComp, hfg]
    have hid : ArrowWord.mk (𝟙 a.left) * ArrowWord.of a = ArrowWord.of a :=
      (hm (Arrow.mk (𝟙 a.left)) a rfl).trans (congrArg _ (arrowComp_id_left rfl))
    have hid' : ArrowWord.of a * ArrowWord.mk (𝟙 a.right) = ArrowWord.of a :=
      (hm a (Arrow.mk (𝟙 a.right)) rfl).trans (congrArg _ (arrowComp_id_right rfl))
    rw [listComposite, ← hm a _ h2.composite_ends.1.symm, of_listComposite h2, List.map_cons,
      List.prod_cons, ← mul_assoc, ← mul_assoc, hid, hid']

open Classical in
/-- A labelled marking as a marking by arrows. -/
noncomputable def ofLabels (M : Circle.Marking C) (f : M.Labels) : Marking C where
  pts := M.points
  arr x := if h : x ∈ M.points then Arrow.mk (f ⟨x, h⟩) else Arrow.mk (𝟙 (M.at' x h))
  arr_eq x hx := by
    rw [dif_neg hx]
    rfl
  adjacent u v huv hno := by
    have hl : ∀ x : UnitAddCircle, (if h : x ∈ M.points then Arrow.mk (f ⟨x, h⟩)
        else Arrow.mk (𝟙 (M.at' x h))).right = M.after x := fun x ↦ by
      split_ifs with h
      · rfl
      · exact (M.after_of_notMem h).symm
    have hr : ∀ x : UnitAddCircle, (if h : x ∈ M.points then Arrow.mk (f ⟨x, h⟩)
        else Arrow.mk (𝟙 (M.at' x h))).left = M.before x := fun x ↦ by
      split_ifs with h
      · rfl
      · exact (M.before_of_notMem h).symm
    rw [hl, hr]
    have h := M.after_eq_before (x := 0) huv fun w hw ↦ by simpa using hno w hw
    simpa using h

variable {M : Circle.Marking C} {f : M.Labels}

/-- The marked arrows of a labelled marking. -/
theorem ofLabels_arr_of_mem {x : UnitAddCircle} (h : x ∈ M.points) :
    (ofLabels M f).arr x = Arrow.mk (f ⟨x, h⟩) := by
  classical
  exact dif_pos h

/-- The arrows of a labelled marking away from the marked points. -/
theorem ofLabels_arr_of_notMem {x : UnitAddCircle} (h : x ∉ M.points) :
    (ofLabels M f).arr x = Arrow.mk (𝟙 (M.at' x h)) := by
  classical
  exact dif_neg h

/-- The object after a point of a labelled marking. -/
theorem ofLabels_right (x : UnitAddCircle) : ((ofLabels M f).arr x).right = M.after x := by
  by_cases h : x ∈ M.points
  · rw [ofLabels_arr_of_mem h]
    rfl
  · rw [ofLabels_arr_of_notMem h, M.after_of_notMem h]
    rfl

/-- The object after a point of a marking of arrows, seen from a nearby number. -/
theorem Marking.left_eq_of_no_pts (X : Marking C) {u v : ℝ} (hu : (u : UnitAddCircle) ∉ X.pts)
    (hv : (v : UnitAddCircle) ∉ X.pts) (h : ∀ w ∈ Ioo (min u v) (max u v), (w : UnitAddCircle) ∉ X.pts) :
    (X.arr u).left = (X.arr v).left := by
  rcases lt_trichotomy u v with hlt | rfl | hlt
  · rw [← X.right_eq_left hu]
    exact X.adjacent u v hlt (by simpa [hlt.le] using h)
  · rfl
  · rw [← X.right_eq_left hv]
    exact (X.adjacent v u hlt (by simpa [hlt.le] using h)).symm

/-- The marking underlying a marking of arrows. -/
noncomputable def Marking.toCircle (X : Marking C) : Circle.Marking C where
  points := X.pts
  label := ⟨fun x ↦ (X.arr x.1).left, (IsLocallyConstant.iff_eventually_eq _).2 (by
    rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hopen : IsOpen {w : ℝ | (w : UnitAddCircle) ∉ X.pts} :=
      (X.pts.finite_toSet.isClosed.isOpen_compl).preimage (AddCircle.continuous_mk' 1)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen u (by simpa using hx)
    have himg : IsOpen (((↑) : ℝ → UnitAddCircle) '' Metric.ball u δ) :=
      QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
    filter_upwards [continuous_subtype_val.continuousAt
      (himg.mem_nhds ⟨u, Metric.mem_ball_self hδ, rfl⟩)] with y hy
    obtain ⟨w, hw, hwy⟩ := hy
    rw [← hwy]
    refine X.left_eq_of_no_pts (hball hw) (hball (Metric.mem_ball_self hδ)) fun z hz ↦ hball ?_
    rw [Real.ball_eq_Ioo] at hw ⊢
    exact ⟨(lt_min hw.1 (by linarith)).trans hz.1, hz.2.trans (max_lt hw.2 (by linarith))⟩)⟩

/-- Away from the marked points the underlying marking has the object of the arrow. -/
theorem Marking.toCircle_at' (X : Marking C) (x : UnitAddCircle) (h : x ∉ X.toCircle.points) :
    X.toCircle.at' x h = (X.arr x).left :=
  rfl

/-- The object after a point of the underlying marking. -/
theorem Marking.toCircle_after (X : Marking C) (x : UnitAddCircle) :
    X.toCircle.after x = (X.arr x).right := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hg := X.toCircle.gapAfter_pos (u : UnitAddCircle)
  rw [Circle.Marking.after, X.toCircle_at', ← AddCircle.coe_add]
  refine (X.adjacent u _ (by linarith) fun w hw ↦ ?_).symm
  have := X.toCircle.free_gapAfter (u : UnitAddCircle) (w - u)
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rwa [← AddCircle.coe_add, add_sub_cancel] at this

/-- The object before a point of the underlying marking. -/
theorem Marking.toCircle_before (X : Marking C) (x : UnitAddCircle) :
    X.toCircle.before x = (X.arr x).left := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hg := X.toCircle.gapBefore_pos (u : UnitAddCircle)
  have hne : ((u + -(X.toCircle.gapBefore (u : UnitAddCircle) / 2) : ℝ) : UnitAddCircle) ∉ X.pts := by
    have := X.toCircle.free_gapBefore (u : UnitAddCircle) (-(X.toCircle.gapBefore (u : UnitAddCircle) / 2))
      ⟨by linarith, by linarith⟩
    rwa [← AddCircle.coe_add] at this
  rw [Circle.Marking.before, X.toCircle_at', ← AddCircle.coe_add, ← X.right_eq_left hne]
  refine X.adjacent _ u (by linarith) fun w hw ↦ ?_
  have := X.toCircle.free_gapBefore (u : UnitAddCircle) (w - u)
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rwa [← AddCircle.coe_add, add_sub_cancel] at this

/-- The labels of a marking of arrows. -/
noncomputable def Marking.toLabels (X : Marking C) : X.toCircle.Labels := fun p ↦
  eqToHom (X.toCircle_before p) ≫ (X.arr p).hom ≫ eqToHom (X.toCircle_after p).symm

/-- A marking of arrows is its underlying marking with its labels. -/
theorem Marking.ofLabels_toLabels (X : Marking C) : ofLabels X.toCircle X.toLabels = X := by
  refine Marking.ext' _ rfl fun x ↦ ?_
  by_cases h : x ∈ X.pts
  · rw [ofLabels_arr_of_mem (M := X.toCircle) h, Marking.toLabels]
    exact (mk_eqToHom_conj _ _ _).trans (Arrow.mk_eq _)
  · rw [ofLabels_arr_of_notMem (M := X.toCircle) h]
    exact (X.arr_eq x h).symm

/-- The composite over a segment with unmarked ends. -/
theorem composite_ofLabels {x : UnitAddCircle} {a ℓ : ℝ} (ha : (a : UnitAddCircle) = x) (hx : x ∉ M.points) (h0 : 0 ≤ ℓ)
    (hℓ : ℓ < 1) (hy : x + (ℓ : UnitAddCircle) ∉ M.points) :
    (ofLabels M f).composite a (a + ℓ) = Arrow.mk (M.segment x ℓ hx h0 hℓ hy f) := by
  subst ha
  refine ArrowWord.of.inj (?_ : _ = ArrowWord.mk (M.segment (a : UnitAddCircle) ℓ hx h0 hℓ hy f))
  rw [Circle.Marking.mk_segment, Marking.composite,
    of_listComposite ((ofLabels M f).isPath_lifts (by linarith) (by linarith)),
    Circle.Marking.segmentWord, ofLabels_right]
  congr 2
  have hl : ((ofLabels M f).lifts a (a + ℓ)).sort (· ≤ ·) =
      (M.inner (a : UnitAddCircle) ℓ).map (a + ·) := by
    refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
    · exact (Finset.pairwise_sort _ _).map _ fun s t h ↦ by simpa using h
    · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        ((Finset.sort_nodup _ _).map (add_right_injective a))).2 fun w ↦ ?_
      rw [Finset.mem_sort, (ofLabels M f).mem_lifts (by linarith), List.mem_map]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨w - a, M.mem_inner.2 ⟨⟨_, h3, UnitAddCircle.offset_eq (by linarith)
          (by linarith) (by rw [← AddCircle.coe_add, add_sub_cancel])⟩,
          lt_of_le_of_ne (by linarith) fun he ↦ hy ?_⟩, add_sub_cancel a w⟩
        rw [← he, ← AddCircle.coe_add, add_sub_cancel]
        exact h3
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨⟨p, hp, rfl⟩, htl⟩ := M.mem_inner.1 ht
        refine ⟨⟨lt_add_of_pos_right a (UnitAddCircle.offset_pos fun he ↦ hx (he ▸ hp)),
          by linarith⟩, ?_⟩
        rwa [AddCircle.coe_add, UnitAddCircle.add_offset]
  rw [hl, List.map_map, List.map_map]
  refine List.map_congr_left fun t ht ↦ ?_
  have hp := M.add_mem_points_of_mem_inner ht
  simp only [Function.comp_apply, AddCircle.coe_add]
  rw [ofLabels_arr_of_mem hp, Circle.Marking.wordAt, dif_pos hp]
  rfl

/-- A number over the start of an arc. -/
noncomputable def arcStart (J : Circle.Arc) : ℝ := AddCircle.equivIco (1 : ℝ) 0 J.start

/-- The chosen number lies over the start. -/
theorem coe_arcStart (J : Circle.Arc) : ((arcStart J : ℝ) : UnitAddCircle) = J.start :=
  coe_equivIco_one 0 J.start

/-- The number over the end of an arc. -/
theorem coe_arcStart_add_length (J : Circle.Arc) :
    ((arcStart J + J.length : ℝ) : UnitAddCircle) = J.finish := by
  rw [AddCircle.coe_add, coe_arcStart]

/-- An arc with unmarked ends gives a window. -/
theorem isWindow_ofLabels {J : Circle.Arc} (h : M.Avoids J) :
    (ofLabels M f).IsWindow (arcStart J) (arcStart J + J.length) :=
  ⟨by linarith [J.length_pos], by linarith [J.length_lt_one],
    by rw [coe_arcStart]; exact h.1, by rw [coe_arcStart_add_length]; exact h.2⟩

/-- The offset of an outside point. -/
theorem isOutside_iff_offset (J : Circle.Arc) (x : UnitAddCircle) :
    IsOutside (arcStart J) (arcStart J + J.length) x ↔
      x = J.start ∨ J.length ≤ UnitAddCircle.offset J.start x := by
  have hx : ((arcStart J + UnitAddCircle.offset J.start x : ℝ) : UnitAddCircle) = x := by
    rw [AddCircle.coe_add, coe_arcStart, UnitAddCircle.add_offset]
  rcases (UnitAddCircle.offset_nonneg J.start x).eq_or_lt with h | h
  · rw [← h, add_zero, coe_arcStart] at hx
    subst hx
    simp only [true_or, iff_true]
    rw [← coe_arcStart J]
    exact isOutside_left (by linarith [J.length_lt_one])
  · have hiff := isOutside_coe_iff (a := arcStart J) (b := arcStart J + J.length)
      (y := arcStart J + UnitAddCircle.offset J.start x) (by linarith [J.length_lt_one])
      ⟨by linarith, by linarith [UnitAddCircle.offset_lt_one J.start x]⟩
    rw [hx] at hiff
    rw [hiff]
    refine ⟨fun h' ↦ Or.inr (by linarith), ?_⟩
    rintro (rfl | h')
    · exact absurd (UnitAddCircle.offset_self J.start) h.ne'
    · linarith

/-- Collapsing an arc is merging its window. -/
theorem ofLabels_collapse (J : Circle.Arc) (h : M.Avoids J) :
    ofLabels (M.collapse J h) (M.collapseLabels J h f) =
      (ofLabels M f).merge (arcStart J) (arcStart J + J.length) := by
  have hw := isWindow_ofLabels (f := f) h
  have hmid : (((arcStart J + (arcStart J + J.length)) / 2 : ℝ) : UnitAddCircle) = J.mid := by
    rw [show (arcStart J + (arcStart J + J.length)) / 2 = arcStart J + J.length / 2 by ring,
      AddCircle.coe_add, coe_arcStart]
  refine Marking.ext' _ ?_ fun x ↦ ?_
  · ext x
    rw [(ofLabels M f).mem_merge_pts hw, hmid, isOutside_iff_offset]
    refine M.mem_collapsePoints.trans (or_congr_right (and_congr_right fun hp ↦ ?_))
    refine ⟨fun h' ↦ Or.inr h'.le, ?_⟩
    rintro (rfl | h')
    · exact absurd hp h.1
    · exact h'.lt_of_ne fun he ↦ h.2 (by rwa [Circle.Arc.finish, he, UnitAddCircle.add_offset])
  by_cases ho : IsOutside (arcStart J) (arcStart J + J.length) x
  · rw [(ofLabels M f).merge_arr_of_isOutside ho]
    rw [isOutside_iff_offset] at ho
    have hiff := Circle.Marking.mem_collapse_points_iff (hJ := h) ho
    by_cases hx : x ∈ M.points
    · rw [ofLabels_arr_of_mem (hiff.2 hx), ofLabels_arr_of_mem hx]
      have hne : x ≠ J.mid := by
        rintro rfl
        rcases ho with h' | h'
        · exact h.1 (h' ▸ hx)
        · rw [J.offset_mid] at h'
          linarith [J.length_pos]
      rw [Circle.Marking.collapseLabels, Circle.Marking.collapseLabelsWith, dif_neg hne]
      exact mk_eqToHom_conj _ _ _
    · rw [ofLabels_arr_of_notMem fun hp ↦ hx (hiff.1 hp), ofLabels_arr_of_notMem hx,
        Circle.Marking.collapse_at' ho]
  · obtain ⟨y, hy, rfl⟩ := (isOutside_or_exists _ _ x).resolve_left ho
    rw [(ofLabels M f).merge_arr_coe hw hy, coe_arcStart, coe_arcStart_add_length,
      ofLabels_right, ofLabels_right]
    have hoff : UnitAddCircle.offset J.start (y : UnitAddCircle) = y - arcStart J :=
      UnitAddCircle.offset_eq (by linarith [hy.1]) (by linarith [hy.2, J.length_lt_one])
        (by rw [← coe_arcStart J, ← AddCircle.coe_add, add_sub_cancel])
    by_cases hym : y = (arcStart J + (arcStart J + J.length)) / 2
    · rw [if_neg (by linarith), if_pos hym, composite_ofLabels (coe_arcStart J) h.1
        J.length_pos.le J.length_lt_one h.2, hym, hmid,
        ofLabels_arr_of_mem (M.mid_mem_collapsePoints J), Circle.Marking.collapseLabels, Circle.Marking.collapseLabelsWith,
        dif_pos rfl]
      exact mk_eqToHom_conj _ _ _
    · have hnp : (y : UnitAddCircle) ∉ (M.collapse J h).points := by
        intro hp
        rcases M.mem_collapsePoints.1 hp with he | ⟨-, he⟩
        · rw [he, J.offset_mid] at hoff
          exact hym (by linarith)
        · linarith [hy.2]
      rw [ofLabels_arr_of_notMem hnp, if_neg hym]
      split_ifs with hlt
      · rw [Circle.Marking.collapse_at'_left (by linarith)]
      · rw [Circle.Marking.collapse_at'_right (by linarith) (by linarith [hy.2])]

section Linear

variable [Preadditive C] [CategoryTheory.Linear k C]

/-- Changing one label by a combination gives a combination of markings. -/
theorem isCombinationAt_ofLabels [DecidableEq M.points] (p : M.points) (r : k)
    (x y : M.before p.1 ⟶ M.after p.1) :
    Marking.IsCombinationAt k r (ofLabels M (update f p x)) (ofLabels M (update f p y))
      (ofLabels M (update f p (r • x + y))) p.1 := by
  have hp : ∀ z, (ofLabels M (update f p z)).arr p.1 = Arrow.mk z := fun z ↦ by
    rw [ofLabels_arr_of_mem p.2, update_self]
  refine ⟨p.2, rfl, rfl, fun z hz ↦ ?_, _, _, x, y, hp x, hp y, hp _⟩
  by_cases h : z ∈ M.points
  · have hne : (⟨z, h⟩ : M.points) ≠ p := fun he ↦ hz (congrArg Subtype.val he)
    rw [ofLabels_arr_of_mem h, ofLabels_arr_of_mem h, ofLabels_arr_of_mem h, update_of_ne hne,
      update_of_ne hne, update_of_ne hne]
    exact ⟨rfl, rfl⟩
  · rw [ofLabels_arr_of_notMem h, ofLabels_arr_of_notMem h, ofLabels_arr_of_notMem h]
    exact ⟨rfl, rfl⟩

variable (k M) in
/-- The field of a labelled marking in the module of markings, multilinearly. -/
noncomputable def labelsField :
    MultilinearMap k (fun p : M.points ↦ M.before p.1 ⟶ M.after p.1) (MarkingModule k C) where
  toFun f := (ofLabels M f).field k
  map_update_add' f p x y := by
    have h := (isCombinationAt_ofLabels (f := f) p (1 : k) x y).field_eq
    simpa using h
  map_update_smul' f p c x := by
    have h0 := (isCombinationAt_ofLabels (f := f) p (1 : k) 0 0).field_eq
    simp only [smul_zero, add_zero, one_smul, left_eq_add] at h0
    have h := (isCombinationAt_ofLabels (f := f) p c x 0).field_eq
    simpa [h0] using h

open Classical in
/-- Fields as combinations of markings of arrows. -/
noncomputable def fieldsMap : Circle.Fields k C →ₗ[k] MarkingModule k C :=
  DirectSum.toModule k _ _ fun M ↦ PiTensorProduct.lift (labelsField k M)

/-- The image of the field of a labelled marking. -/
theorem fieldsMap_field : fieldsMap (M.field k f) = (ofLabels M f).field k := by
  classical
  simp [fieldsMap, Circle.Marking.field, labelsField]

/-- The field of the labels of a marking of arrows built from labels. -/
theorem field_toLabels_ofLabels :
    (ofLabels M f).toCircle.field k (ofLabels M f).toLabels = M.field k f := by
  refine Circle.Marking.field_ext k rfl (fun x hx hx' ↦ ?_) fun x hx ↦ ?_
  · rw [Marking.toCircle_at', ofLabels_arr_of_notMem hx']
    rfl
  · have hx' : x ∈ M.points := hx
    rw [Circle.Marking.wordAt, Circle.Marking.wordAt, dif_pos hx, dif_pos hx', Marking.toLabels,
      ArrowWord.mk_eqToHom_comp_comp]
    exact congrArg ArrowWord.of ((Arrow.mk_eq _).trans (ofLabels_arr_of_mem hx'))

/-- Combinations of markings go to combinations of fields. -/
theorem field_toLabels_of_isCombinationAt (r : k) (X Y Z : Marking C) (p : UnitAddCircle)
    (h : Marking.IsCombinationAt k r X Y Z p) :
    Z.toCircle.field k Z.toLabels =
      r • X.toCircle.field k X.toLabels + Y.toCircle.field k Y.toLabels := by
  classical
  obtain ⟨hp, hX, hY, hoff, a, b, f', g', hf, hg, hh⟩ := id h
  set M := Z.toCircle
  have ha : M.before p = a := by rw [Z.toCircle_before p, hh]; rfl
  have hb : M.after p = b := by rw [Z.toCircle_after p, hh]; rfl
  let q : M.points := ⟨p, hp⟩
  have key : ∀ (W : Marking C) (g : a ⟶ b), W.pts = Z.pts → (∀ z, z ≠ p → W.arr z = Z.arr z) →
      W.arr p = Arrow.mk g → W.toCircle.field k W.toLabels =
        M.field k (update Z.toLabels q (eqToHom ha ≫ g ≫ eqToHom hb.symm)) := by
    intro W g hW hWo hWp
    have he : W = ofLabels M (update Z.toLabels q (eqToHom ha ≫ g ≫ eqToHom hb.symm)) := by
      refine Marking.ext' _ hW fun z ↦ ?_
      by_cases hz : z = p
      · subst hz
        rw [ofLabels_arr_of_mem q.2, update_self, hWp]
        exact (mk_eqToHom_conj _ _ _).symm
      · rw [hWo z hz]
        by_cases hzm : z ∈ M.points
        · have hne : (⟨z, hzm⟩ : M.points) ≠ q := fun e ↦ hz (congrArg Subtype.val e)
          rw [ofLabels_arr_of_mem hzm, update_of_ne hne]
          exact ((mk_eqToHom_conj _ _ _).trans (Arrow.mk_eq _)).symm
        · rw [ofLabels_arr_of_notMem hzm, Z.toCircle_at']
          exact Z.arr_eq z hzm
    rw [he]
    exact field_toLabels_ofLabels
  rw [key X f' hX (fun z hz ↦ (hoff z hz).1) hf, key Y g' hY (fun z hz ↦ (hoff z hz).2) hg,
    key Z (r • f' + g') rfl (fun _ _ ↦ rfl) hh]
  simp [MultilinearMap.map_update_add, MultilinearMap.map_update_smul]

/-- Combinations of markings of arrows as fields. -/
noncomputable def fieldsInv : MarkingModule k C →ₗ[k] Circle.Fields k C :=
  (exists_linearMap_of_combination (fun X : Marking C ↦ X.toCircle.field k X.toLabels)
    field_toLabels_of_isCombinationAt).choose

/-- The inverse on the field of a marking of arrows. -/
theorem fieldsInv_field (X : Marking C) :
    fieldsInv (X.field k) = X.toCircle.field k X.toLabels :=
  (exists_linearMap_of_combination (fun X : Marking C ↦ X.toCircle.field k X.toLabels)
    field_toLabels_of_isCombinationAt).choose_spec X

variable (k C) in
/-- Fields are the module of markings of arrows. -/
noncomputable def fieldsEquiv : Circle.Fields k C ≃ₗ[k] MarkingModule k C :=
  LinearEquiv.ofLinearMap fieldsMap fieldsInv
    (MarkingModule.linearMap_ext fun X ↦ by
      rw [LinearMap.comp_apply, fieldsInv_field, fieldsMap_field, X.ofLabels_toLabels]
      rfl)
    (by
      classical
      refine DirectSum.linearMap_ext k fun M ↦ PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
      show fieldsInv (fieldsMap (M.field k f)) = M.field k f
      rw [fieldsMap_field, fieldsInv_field, field_toLabels_ofLabels])

/-- The equivalence on the field of a labelled marking. -/
theorem fieldsEquiv_field : fieldsEquiv k C (M.field k f) = (ofLabels M f).field k :=
  fieldsMap_field

/-- Evaluation along an arc on a field avoiding its ends is merging the window of the arc. -/
theorem fieldsEquiv_evaluateWithin_field {J : Circle.Arc} (h : M.Avoids J) :
    fieldsEquiv k C (Circle.evaluateWithin k J (M.field k f)) =
      mergeMap k C (arcStart J) (arcStart J + J.length) (fieldsEquiv k C (M.field k f)) := by
  rw [Circle.evaluateWithin_field k h, fieldsEquiv_field, fieldsEquiv_field, mergeMap_field,
    ofLabels_collapse]

/-- On fields supported on markings avoiding the ends of an arc, evaluation along it is merging
its window. -/
theorem fieldsEquiv_evaluateWithin (J : Circle.Arc) {x : Circle.Fields k C}
    (hx : ∀ M : Circle.Marking C, x M ≠ 0 → M.Avoids J) :
    fieldsEquiv k C (Circle.evaluateWithin k J x) =
      mergeMap k C (arcStart J) (arcStart J + J.length) (fieldsEquiv k C x) := by
  classical
  rw [← DirectSum.sum_support_of x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have key : ((fieldsEquiv k C).toLinearMap ∘ₗ Circle.evaluateWithin k J) ∘ₗ
      DirectSum.lof k _ _ M = (mergeMap k C (arcStart J) (arcStart J + J.length) ∘ₗ
        (fieldsEquiv k C).toLinearMap) ∘ₗ DirectSum.lof k _ _ M :=
    PiTensorProduct.ext (MultilinearMap.ext fun f ↦
      fieldsEquiv_evaluateWithin_field (f := f) (hx M (DFinsupp.mem_support_iff.1 hM)))
  exact LinearMap.congr_fun key _

end Linear

end BlobComplex

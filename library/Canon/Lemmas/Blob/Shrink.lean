import Canon.Lemmas.Blob.CircleChains
import Canon.Lemmas.Blob.DegreeHomology
import Canon.Lemmas.Blob.LoopMarking
import Canon.Lemmas.Blob.Prism

/-! # Shrinking touching arcs

A configuration of arcs with disjoint interiors or nested becomes one with disjoint or nested
closed arcs when every arc is shrunk at both ends by a small amount. The prism of the shrinking
shows that the latter configurations carry all the homology.

## Main results

* `BlobComplex.exists_homologyEquiv_touchingFields`: the homology of the blob chains on arcs with
  disjoint interiors or nested is that of the blob chains on arcs disjoint or nested.
-/

namespace BlobComplex

open CategoryTheory Set Finsupp

universe u v w

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- A set of arcs in which any two have disjoint interiors or are nested. -/
def IsTouching (S : Finset Circle.Arc) : Prop :=
  ∀ I ∈ S, ∀ J ∈ S, Disjoint (interior I.toSet) (interior J.toSet) ∨
    I.toSet ⊆ J.toSet ∨ J.toSet ⊆ I.toSet

/-- Arcs that are disjoint or nested have disjoint interiors or are nested. -/
theorem IsLaminar.isTouching {S : Finset Circle.Arc} (h : IsLaminar S) : IsTouching S :=
  fun I hI J hJ ↦ (h I hI J hJ).imp_left fun hd ↦ hd.mono interior_subset interior_subset

open Classical in
variable (C) in
/-- The fields allowed on a set of arcs, any two with disjoint interiors or nested. -/
noncomputable def touchingFields (S : Finset Circle.Arc) : Submodule k (MarkingModule k C) :=
  if IsTouching S then arcLabels k C S else ⊥

/-- The fields allowed on arcs disjoint or nested are allowed on touching arcs. -/
theorem arcFields_le_touchingFields (S : Finset Circle.Arc) :
    arcFields k C S ≤ touchingFields k C S := by
  by_cases h : IsLaminar S
  · rw [arcFields, touchingFields, if_pos h, if_pos h.isTouching]
  · rw [arcFields, if_neg h]
    exact bot_le

/-- Without cut points only the conditions at the arcs remain. -/
theorem cutFields_empty (S : Finset Circle.Arc) : cutFields k C S ∅ = arcFields k C S := by
  rw [cutFields, if_pos (by simp)]
  refine le_antisymm inf_le_left fun x hx ↦ ⟨hx, ?_⟩
  rw [SetLike.mem_coe, mem_avoidFields]
  refine LinearMap.congr_fun (MarkingModule.linearMap_ext (ψ := LinearMap.id) fun X ↦ ?_) x
  rw [avoidMap_field, if_pos (by simp), LinearMap.id_apply]

/-- A nested arc other than the outer one is shorter. -/
theorem length_lt_of_ssubset {I J : Circle.Arc} (h : I.toSet ⊆ J.toSet) (hne : I ≠ J) :
    I.length < J.length := by
  have h1 := Circle.Arc.offset_add_length_le h
  have h0 := UnitAddCircle.offset_nonneg J.start I.start
  refine lt_of_le_of_ne (by linarith) fun he ↦ hne (Circle.Arc.ext ?_ he)
  exact UnitAddCircle.offset_eq_zero_iff.1 (by linarith)

/-- The arc shrunk by `ε` at both ends. -/
noncomputable def shrinkArc (ε : ℝ) (J : Circle.Arc) : Circle.Arc :=
  if h : 0 < ε ∧ 2 * ε < J.length then
    ⟨J.start + ↑ε, J.length - 2 * ε, by linarith [h.2], by linarith [h.1, J.length_lt_one]⟩
  else J

section Gap

variable {E : Finset UnitAddCircle} {ε : ℝ}

/-- The number `ε` is well below the distances between the points of `E`. -/
def IsSmall (E : Finset UnitAddCircle) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 3 * ε < UnitAddCircle.offset e e'

/-- Every finite set of points has a small number. -/
theorem exists_isSmall (E : Finset UnitAddCircle) : ∃ ε, IsSmall E ε := by
  classical
  let D : Finset ℝ := insert 1
    (((E ×ˢ E).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ UnitAddCircle.offset p.1 p.2)
  have hD : D.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < D.min' hD := by
    refine (D.lt_min'_iff hD).2 fun t ht ↦ ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      exact UnitAddCircle.offset_pos (Finset.mem_filter.1 hp).2.symm
  refine ⟨D.min' hD / 4, by linarith, fun e he e' he' hne ↦ ?_⟩
  have h : D.min' hD ≤ UnitAddCircle.offset e e' := D.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨(e, e'), by simp [he, he', hne], rfl⟩))
  linarith

variable (hε : IsSmall E ε) {J : Circle.Arc}

include hε in
/-- A point at a positive offset of at most `3ε` from a point of `E` is not in `E`. -/
theorem IsSmall.notMem {p q : UnitAddCircle} (hp : p ∈ E) (h0 : 0 < UnitAddCircle.offset p q)
    (h : UnitAddCircle.offset p q ≤ 3 * ε) : q ∉ E := fun hq ↦
  (hε.2 p hp q hq fun he ↦ by simp [he] at h0).not_ge h

include hε in
/-- An arc with ends in `E` is long. -/
theorem IsSmall.lt_length (hs : J.start ∈ E) (hf : J.finish ∈ E) : 3 * ε < J.length := by
  refine (hε.2 _ hs _ hf fun he ↦ ?_).trans_eq J.offset_finish
  have := J.offset_finish
  rw [← he, UnitAddCircle.offset_self] at this
  linarith [J.length_pos]

include hε in
/-- A point at most `ε` inside an end of an arc with ends in `E` is not in `E`. -/
theorem IsSmall.notMem_strip (hs : J.start ∈ E) (hf : J.finish ∈ E) {t : ℝ}
    (ht : t ∈ Ioc 0 ε ∨ t ∈ Ico (J.length - ε) J.length) :
    J.start + (t : UnitAddCircle) ∉ E := by
  have hL := hε.lt_length hs hf
  have h0 := hε.1
  have h1 := J.length_lt_one
  rcases ht with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have ho := UnitAddCircle.offset_add (x := J.start) h2.le (by linarith)
    exact hε.notMem hs (by rw [ho]; exact h2) (by rw [ho]; linarith)
  · intro hm
    have ho : UnitAddCircle.offset (J.start + (t : UnitAddCircle)) J.finish = J.length - t := by
      rw [UnitAddCircle.offset_add_left (by rw [J.offset_finish]; linarith) (by linarith),
        J.offset_finish]
    exact hε.notMem hm (by rw [ho]; linarith) (by rw [ho]; linarith) hf

include hε in
/-- The shrunk arc. -/
theorem shrinkArc_eq (hs : J.start ∈ E) (hf : J.finish ∈ E) :
    (shrinkArc ε J).start = J.start + ↑ε ∧ (shrinkArc ε J).length = J.length - 2 * ε := by
  rw [shrinkArc, dif_pos ⟨hε.1, by linarith [hε.lt_length hs hf, hε.1]⟩]
  exact ⟨rfl, rfl⟩

include hε in
/-- The ends of the shrunk arc are not in `E`. -/
theorem shrinkArc_ends_notMem (hs : J.start ∈ E) (hf : J.finish ∈ E) {p : UnitAddCircle}
    (hp : p ∈ arcEnds (shrinkArc ε J)) : p ∉ E := by
  obtain ⟨h1, h2⟩ := shrinkArc_eq hε hs hf
  rcases hp with rfl | rfl
  · rw [h1]
    exact hε.notMem_strip hs hf (Or.inl ⟨hε.1, le_rfl⟩)
  · rw [Circle.Arc.finish, h1, h2, UnitAddCircle.add_coe_add]
    exact hε.notMem_strip hs hf (Or.inr ⟨by linarith, by linarith [hε.1]⟩)

include hε in
/-- The shrunk arc lies in the interior of the arc. -/
theorem shrinkArc_subset_interior (hs : J.start ∈ E) (hf : J.finish ∈ E) :
    (shrinkArc ε J).toSet ⊆ interior J.toSet := by
  obtain ⟨h1, h2⟩ := shrinkArc_eq hε hs hf
  have hopen : IsOpen ((fun u : ℝ ↦ J.start + (u : UnitAddCircle)) '' Ioo 0 J.length) :=
    ((Homeomorph.addLeft J.start).isOpenMap.comp QuotientAddGroup.isOpenMap_coe) _ isOpen_Ioo
  refine subset_trans ?_ (interior_maximal (image_mono Ioo_subset_Icc_self) hopen)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨ε + t, ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩, ?_⟩
  change _ = (shrinkArc ε J).start + _
  rw [h1, UnitAddCircle.add_coe_add]

include hε in
/-- Shrinking respects nesting. -/
theorem shrinkArc_mono {I : Circle.Arc} (hIs : I.start ∈ E) (hIf : I.finish ∈ E)
    (hs : J.start ∈ E) (hf : J.finish ∈ E) (h : I.toSet ⊆ J.toSet) :
    (shrinkArc ε I).toSet ⊆ (shrinkArc ε J).toSet := by
  obtain ⟨h1, h2⟩ := shrinkArc_eq hε hs hf
  obtain ⟨h3, h4⟩ := shrinkArc_eq hε hIs hIf
  have hle := Circle.Arc.offset_add_length_le h
  have h0 := UnitAddCircle.offset_nonneg J.start I.start
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨UnitAddCircle.offset J.start I.start + t,
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  change _ + _ = (shrinkArc ε I).start + _
  rw [h1, h3, ← UnitAddCircle.add_offset J.start I.start, UnitAddCircle.add_coe_add,
    UnitAddCircle.add_coe_add, UnitAddCircle.add_coe_add, UnitAddCircle.add_offset]
  congr 2
  ring

include hε in
/-- Shrinking is injective on the arcs with ends in `E`. -/
theorem shrinkArc_inj {I : Circle.Arc} (hIs : I.start ∈ E) (hIf : I.finish ∈ E)
    (hs : J.start ∈ E) (hf : J.finish ∈ E) (h : shrinkArc ε I = shrinkArc ε J) : I = J := by
  obtain ⟨h1, h2⟩ := shrinkArc_eq hε hs hf
  obtain ⟨h3, h4⟩ := shrinkArc_eq hε hIs hIf
  rw [h] at h3 h4
  exact Circle.Arc.ext (add_right_cancel (h3.symm.trans h1)) (by linarith)

include hε in
/-- Evaluation along a shrunk arc is evaluation along the arc. -/
theorem mergeArc_shrinkArc (hs : J.start ∈ E) (hf : J.finish ∈ E) {x : MarkingModule k C}
    (hx : ∀ A : Set UnitAddCircle, (∀ p ∈ E, p ∉ A) → x ∈ avoidFields k C A)
    (hJ : x ∈ avoidFields k C (arcEnds J)) :
    mergeArc k (shrinkArc ε J) x = mergeArc k J x := by
  obtain ⟨h1, h2⟩ := shrinkArc_eq hε hs hf
  have hL := hε.lt_length hs hf
  have h0 := hε.1
  set A : Set UnitAddCircle := (fun t : ℝ ↦ J.start + (t : UnitAddCircle)) ''
    (Ioc 0 ε ∪ Ico (J.length - ε) J.length)
  have hA : ∀ p ∈ E, p ∉ A := by
    rintro p hp ⟨t, ht, rfl⟩
    exact hε.notMem_strip hs hf ht hp
  set a := arcStart J
  set b := arcStart J + J.length
  have hshift : mergeArc k (C := C) (shrinkArc ε J) = mergeMap k C (a + ε) (b - ε) := by
    have hcoe : ((arcStart (shrinkArc ε J) : ℝ) : UnitAddCircle) =
        ((a + ε : ℝ) : UnitAddCircle) := by
      rw [coe_arcStart, h1, AddCircle.coe_add, coe_arcStart]
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hcoe)
    rw [zsmul_one] at hm
    rw [mergeArc, ← mergeMap_add_int (arcStart (shrinkArc ε J))
      (arcStart (shrinkArc ε J) + (shrinkArc ε J).length) m, h2]
    congr 1 <;> simp only [a, b] <;> linarith
  rw [hshift, mergeArc]
  refine eq_of_mem_avoidFields k (mem_avoidFields_union k (hx A hA) hJ) fun X hX ↦ ?_
  have hw : X.IsWindow a b := isWindow_of_avoid fun p hp hpe ↦ hX p hp (Or.inr hpe)
  have hfree : ∀ w, w ∈ Ioc a (a + ε) ∨ w ∈ Icc (b - ε) b → (w : UnitAddCircle) ∉ X.pts := by
    intro w hw' hp
    have he : (w : UnitAddCircle) = J.start + ((w - a : ℝ) : UnitAddCircle) := by
      rw [← coe_arcStart J, ← AddCircle.coe_add, add_sub_cancel]
    rcases hw' with hw' | ⟨hw1, hw2⟩
    · exact hX _ hp (Or.inl ⟨w - a, Or.inl ⟨by linarith [hw'.1], by linarith [hw'.2]⟩, he.symm⟩)
    · rcases hw2.eq_or_lt with rfl | hw2
      · exact hw.right_notMem hp
      · exact hX _ hp (Or.inl ⟨w - a, Or.inr ⟨by simp only [b] at hw1; linarith,
          by simp only [b] at hw2; linarith⟩, he.symm⟩)
  have hb := hw.lt_add_one
  have hab : a + ε < b - ε := by simp only [b]; linarith
  have hin : X.IsWindow (a + ε) (b - ε) :=
    ⟨hab, by linarith, hfree _ (Or.inl ⟨by linarith, le_rfl⟩),
      hfree _ (Or.inr ⟨le_rfl, by linarith⟩)⟩
  rw [mergeMap_field, mergeMap_field]
  congr 1
  have hmid : (a + ε + (b - ε)) / 2 = (a + b) / 2 := by ring
  have hout : ∀ p ∈ X.pts, IsOutside (a + ε) (b - ε) p ↔ IsOutside a b p := by
    refine fun p hp ↦ ⟨fun ho y hy he ↦ ?_, fun ho y hy ↦ ho y ⟨by linarith [hy.1],
      by linarith [hy.2]⟩⟩
    by_cases hy' : y ∈ Ioo (a + ε) (b - ε)
    · exact ho y hy' he
    · refine hfree y ?_ (he ▸ hp)
      by_cases hya : y ≤ a + ε
      · exact Or.inl ⟨hy.1, hya⟩
      · exact Or.inr ⟨not_lt.1 fun hlt ↦ hy' ⟨not_le.1 hya, hlt⟩, hy.2.le⟩
  have hpts : (X.merge (a + ε) (b - ε)).pts = (X.merge a b).pts := by
    ext p
    rw [X.mem_merge_pts hin, X.mem_merge_pts hw, hmid]
    exact or_congr_right (and_congr_right fun hp ↦ hout p hp)
  refine (X.merge (a + ε) (b - ε)).ext_of_pts
    ⟨_, (X.mem_merge_pts hin).2 (Or.inl rfl)⟩ hpts fun p hp ↦ ?_
  rcases (X.mem_merge_pts hin).1 hp with rfl | ⟨hpX, ho⟩
  · rw [X.merge_arr_coe hin ⟨by linarith, by linarith⟩,
      X.merge_arr_coe hw ⟨by linarith, by linarith⟩, hmid, if_neg (lt_irrefl _), if_pos rfl,
      if_neg (lt_irrefl _), if_pos rfl,
      X.composite_add (u := a) (v := a + ε) (w := b) (by linarith) (by linarith) hb.le,
      X.composite_add (u := a + ε) (v := b - ε) (w := b) hab.le (by linarith) (by linarith),
      X.composite_of_no_pts (u := a) (v := a + ε) (by linarith) fun w hw' ↦ hfree w (Or.inl hw'),
      X.composite_of_no_pts (u := b - ε) (v := b) (by linarith) fun w hw' ↦
        hfree w (Or.inr ⟨hw'.1.le, hw'.2⟩),
      arrowComp_id_right (X.composite_right hab.le (by linarith))]
    have hd : (X.arr a).right = (X.arr ((a + ε : ℝ) : UnitAddCircle)).right := by
      rw [← X.composite_right (u := a) (v := a + ε) (by linarith) (by linarith),
        X.composite_of_no_pts (u := a) (v := a + ε) (by linarith) fun w hw' ↦
          hfree w (Or.inl hw')]
      rfl
    rw [arrowComp_id_left (by rw [X.composite_left hab.le (by linarith), hd])]
  · rw [X.merge_arr_of_isOutside ho, X.merge_arr_of_isOutside ((hout p hpX).1 ho)]

end Gap

section Homotopy

variable [LinearOrder Circle.Arc]

variable (C) in
/-- The fields allowed on touching arcs, for every set of cut points. -/
noncomputable abbrev touchingFamily (S : Finset Circle.Arc) (_ : Finset (Ico (0 : ℝ) 1)ᵒᵈ) :
    Submodule k (MarkingModule k C) :=
  touchingFields k C S

variable (C) in
/-- The blob chains on arcs with disjoint interiors or nested. -/
noncomputable abbrev touchingChains (n : ℕ) :
    Submodule k (Finset Circle.Arc →₀ MarkingModule k C) :=
  blobChains (touchingFamily k C) n

/-- A chain whose arc ends and marked points lie in a set of points. -/
def SupportedIn (E : Finset UnitAddCircle) (c : Finset Circle.Arc →₀ MarkingModule k C) : Prop :=
  ∀ S, c S ≠ 0 → (∀ J ∈ S, J.start ∈ E ∧ J.finish ∈ E) ∧
    ∀ A : Set UnitAddCircle, (∀ p ∈ E, p ∉ A) → c S ∈ avoidFields k C A

omit [LinearOrder Circle.Arc] in
/-- Every chain is supported in some finite set of points. -/
theorem exists_supportedIn (c : Finset Circle.Arc →₀ MarkingModule k C) :
    ∃ E, SupportedIn k E c := by
  classical
  choose P hP using fun x : MarkingModule k C ↦ exists_finset_avoidFields k x
  refine ⟨(c.support.biUnion fun S ↦ P (c S)) ∪
    (c.support.biUnion fun S ↦ S.biUnion fun J ↦ {J.start, J.finish}), fun S hS ↦
    ⟨fun J hJ ↦ ⟨?_, ?_⟩, fun A hA ↦ hP _ A fun p hp ↦ hA p (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨S, Finsupp.mem_support_iff.2 hS, hp⟩))⟩⟩ <;>
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨S, Finsupp.mem_support_iff.2 hS, Finset.mem_biUnion.2 ⟨J, hJ, by simp⟩⟩)

variable {k} in
omit [LinearOrder Circle.Arc] in
/-- Enlarging the set of points keeps a chain supported in it. -/
theorem SupportedIn.mono {E E' : Finset UnitAddCircle}
    {c : Finset Circle.Arc →₀ MarkingModule k C} (h : SupportedIn k E c) (hE : E ⊆ E') :
    SupportedIn k E' c :=
  fun S hS ↦ ⟨fun J hJ ↦ ⟨hE ((h S hS).1 J hJ).1, hE ((h S hS).1 J hJ).2⟩,
    fun A hA ↦ (h S hS).2 A fun p hp ↦ hA p (hE hp)⟩

/-- Shrinking a single configuration: the homotopy stays among the touching configurations, its
error term among the disjoint or nested ones, and it keeps the latter. -/
theorem exists_shrink_single (hlt : ∀ I J : Circle.Arc, I.length < J.length → I < J)
    {E : Finset UnitAddCircle} {ε : ℝ} (hε : IsSmall E ε) (n : ℕ) (S : Finset Circle.Arc)
    (hends : ∀ J ∈ S, J.start ∈ E ∧ J.finish ∈ E) (hn : S.card = n) (x : MarkingModule k C)
    (hav : ∀ A : Set UnitAddCircle, (∀ p ∈ E, p ∉ A) → x ∈ avoidFields k C A)
    (hS : IsTouching S) (hx : x ∈ arcLabels k C S) :
    prism k _ (shrinkArc ε) (single S x) ∈ touchingChains k C (n + 1) ∧
      (IsLaminar S →
        prism k _ (shrinkArc ε) (single S x) ∈ blobChains (cutFields k C) (n + 1)) ∧
      ∀ e : k, single (S.image (shrinkArc ε)) (e • x) ∈ blobChains (cutFields k C) n := by
  classical
  rw [mem_arcLabels] at hx
  set g := shrinkArc ε
  have hg : ∀ J ∈ S, ∀ p ∈ arcEnds (g J), p ∉ E := fun J hJ p hp ↦
    shrinkArc_ends_notMem hε (hends J hJ).1 (hends J hJ).2 hp
  have hgS : ∀ I ∈ S, g I ∉ S := fun I hI hm ↦ hg I hI _ (Or.inl rfl) (hends _ hm).1
  have hinj : Set.InjOn g S := fun I hI J hJ h ↦
    shrinkArc_inj hε (hends I hI).1 (hends I hI).2 (hends J hJ).1 (hends J hJ).2 h
  have hint : ∀ J ∈ S, (g J).toSet ⊆ interior J.toSet := fun J hJ ↦
    shrinkArc_subset_interior hε (hends J hJ).1 (hends J hJ).2
  have hsub : ∀ J ∈ S, (g J).toSet ⊆ J.toSet := fun J hJ ↦ (hint J hJ).trans interior_subset
  have hmono : ∀ I ∈ S, ∀ J ∈ S, I.toSet ⊆ J.toSet → (g I).toSet ⊆ (g J).toSet := fun I hI J hJ ↦
    shrinkArc_mono hε (hends I hI).1 (hends I hI).2 (hends J hJ).1 (hends J hJ).2
  have hmerge : ∀ J ∈ S, mergeArc k J x = 0 → mergeArc k (g J) x = 0 := fun J hJ h ↦ by
    rw [mergeArc_shrinkArc k hε (hends J hJ).1 (hends J hJ).2 hav
      (avoidFields_antitone k (fun p hp ↦ by exact ⟨J, hJ, hp⟩) hx.1), h]
  -- the sets occurring in the prism
  have hrel : ∀ T j, j ∈ S → T = (S.filter (· ≤ j)).image g ∪ S.filter (j ≤ ·) →
      T.card = n + 1 ∧ x ∈ arcLabels k C T ∧ IsTouching T ∧ (IsLaminar S → IsLaminar T) := by
    intro T j hj hT
    have hmem : ∀ K ∈ T, (∃ I ∈ S, I ≤ j ∧ g I = K) ∨ (K ∈ S ∧ j ≤ K) := fun K hK ↦ by
      subst hT
      simpa [Finset.mem_union, Finset.mem_image, and_assoc] using hK
    have hle : ∀ I ∈ S, ∀ J ∈ S, I ≤ j → j ≤ J → J.toSet ⊆ I.toSet → I.toSet ⊆ J.toSet :=
      fun I _ J _ hI hJ h ↦ by
        rcases eq_or_ne J I with rfl | hne
        · exact subset_rfl
        · exact absurd (hI.trans hJ) (hlt _ _ (length_lt_of_ssubset h hne)).not_ge
    refine ⟨?_, (mem_arcLabels k).2 ⟨?_, fun K hK ↦ ?_⟩, fun K hK L hL ↦ ?_,
      fun hlam K hK L hL ↦ ?_⟩
    · rw [hT, Finset.card_union_of_disjoint, Finset.card_image_of_injOn
        (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))), ← hn,
        ← Finset.card_union_add_card_inter]
      · congr 1
        · congr 1
          ext I
          simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h ↦ h.elim (·.1) (·.1), fun h ↦ (le_total I j).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
        · rw [Finset.card_eq_one]
          refine ⟨j, ?_⟩
          ext I
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ le_antisymm h.1.2 h.2.2, fun h ↦ by simp [h, hj]⟩
      · rw [Finset.disjoint_left]
        intro K hK hK'
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hK
        exact hgS I (Finset.mem_filter.1 hI).1 (Finset.mem_filter.1 hK').1
    · refine avoidFields_antitone k ?_ (mem_avoidFields_union k hx.1
        (hav {p | ∃ I ∈ S, p ∈ arcEnds (g I)} fun p hp ⟨I, hI, hpI⟩ ↦ hg I hI p hpI hp))
      rintro p ⟨K, hK, hp⟩
      rcases hmem K hK with ⟨I, hI, -, rfl⟩ | ⟨hKS, -⟩
      exacts [Or.inr ⟨I, hI, hp⟩, Or.inl ⟨K, hKS, hp⟩]
    · obtain ⟨hKT, htwig⟩ := hK
      rcases hmem K hKT with ⟨I, hI, hIj, rfl⟩ | ⟨hKS, hjK⟩
      · refine hmerge I hI (hx.2 I ⟨hI, fun J hJ hJI ↦ ?_⟩)
        by_contra hne
        have hJj : J ≤ j := ((hlt _ _ (length_lt_of_ssubset hJI hne)).trans_le hIj).le
        refine hne (hinj hJ hI (htwig _ ?_ (hmono J hJ I hI hJI)))
        rw [hT]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem g (by simp [hJ, hJj]))
      · refine hx.2 K ⟨hKS, fun J hJ hJK ↦ ?_⟩
        rcases le_total J j with hJj | hjJ
        · refine absurd (htwig (g J) ?_ ((hsub J hJ).trans hJK)) fun h ↦ hgS J hJ (h ▸ hKS)
          rw [hT]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem g (by simp [hJ, hJj]))
        · refine htwig J ?_ hJK
          rw [hT]
          exact Finset.mem_union_right _ (by simp [hJ, hjJ])
    · rcases hmem K hK with ⟨I, hI, hIj, rfl⟩ | ⟨hKS, hjK⟩ <;>
        rcases hmem L hL with ⟨J, hJ, hJj, rfl⟩ | ⟨hLS, hjL⟩
      · rcases hS I hI J hJ with h | h | h
        exacts [Or.inl (h.mono (interior_subset.trans (hint I hI))
          (interior_subset.trans (hint J hJ))), Or.inr (Or.inl (hmono I hI J hJ h)),
          Or.inr (Or.inr (hmono J hJ I hI h))]
      · rcases hS I hI L hLS with h | h | h
        exacts [Or.inl (h.mono_left (interior_subset.trans (hint I hI))),
          Or.inr (Or.inl ((hsub I hI).trans h)),
          Or.inr (Or.inl ((hsub I hI).trans (hle I hI L hLS hIj hjL h)))]
      · rcases hS K hKS J hJ with h | h | h
        exacts [Or.inl (h.mono_right (interior_subset.trans (hint J hJ))),
          Or.inr (Or.inr ((hsub J hJ).trans (hle J hJ K hKS hJj hjK h))),
          Or.inr (Or.inr ((hsub J hJ).trans h))]
      · exact hS K hKS L hLS
    · rcases hmem K hK with ⟨I, hI, hIj, rfl⟩ | ⟨hKS, hjK⟩ <;>
        rcases hmem L hL with ⟨J, hJ, hJj, rfl⟩ | ⟨hLS, hjL⟩
      · rcases hlam I hI J hJ with h | h | h
        exacts [Or.inl (h.mono (hsub I hI) (hsub J hJ)), Or.inr (Or.inl (hmono I hI J hJ h)),
          Or.inr (Or.inr (hmono J hJ I hI h))]
      · rcases hlam I hI L hLS with h | h | h
        exacts [Or.inl (h.mono_left (hsub I hI)), Or.inr (Or.inl ((hsub I hI).trans h)),
          Or.inr (Or.inl ((hsub I hI).trans (hle I hI L hLS hIj hjL h)))]
      · rcases hlam K hKS J hJ with h | h | h
        exacts [Or.inl (h.mono_right (hsub J hJ)),
          Or.inr (Or.inr ((hsub J hJ).trans (hle J hJ K hKS hJj hjK h))),
          Or.inr (Or.inr ((hsub J hJ).trans h))]
      · exact hlam K hKS L hLS
  refine ⟨fun T ↦ ?_, fun hlam T ↦ ?_, fun e T ↦ ?_⟩
  · obtain ⟨⟨r, hr⟩, hT⟩ := prism_single_apply (k := k) g S T x
    by_cases h0 : prism k _ g (single S x) T = 0
    · rw [h0]
      exact ⟨zero_mem _, fun _ ↦ rfl⟩
    obtain ⟨j, hj, hTj⟩ := hT h0
    obtain ⟨hcard, hlab, ht, -⟩ := hrel T j hj hTj
    refine ⟨?_, fun h ↦ absurd hcard h⟩
    rw [hr]
    simp only [touchingFields, if_pos ht]
    exact Submodule.smul_mem _ r hlab
  · obtain ⟨⟨r, hr⟩, hT⟩ := prism_single_apply (k := k) g S T x
    by_cases h0 : prism k _ g (single S x) T = 0
    · rw [h0]
      exact ⟨zero_mem _, fun _ ↦ rfl⟩
    obtain ⟨j, hj, hTj⟩ := hT h0
    obtain ⟨hcard, hlab, -, hl⟩ := hrel T j hj hTj
    refine ⟨?_, fun h ↦ absurd hcard h⟩
    rw [hr, cutFields_empty, arcFields, if_pos (hl hlam)]
    exact Submodule.smul_mem _ r hlab
  · rw [Finsupp.single_apply]
    split_ifs with hT
    swap
    · exact ⟨zero_mem _, fun _ ↦ rfl⟩
    subst hT
    refine ⟨?_, fun h ↦ absurd ((Finset.card_image_of_injOn hinj).trans hn) h⟩
    have hmem : ∀ K ∈ S.image g, ∃ I ∈ S, g I = K := fun K hK ↦ Finset.mem_image.1 hK
    have hlam : IsLaminar (S.image g) := fun K hK L hL ↦ by
      obtain ⟨I, hI, rfl⟩ := hmem K hK
      obtain ⟨J, hJ, rfl⟩ := hmem L hL
      rcases hS I hI J hJ with h | h | h
      exacts [Or.inl (h.mono (hint I hI) (hint J hJ)), Or.inr (Or.inl (hmono I hI J hJ h)),
        Or.inr (Or.inr (hmono J hJ I hI h))]
    rw [cutFields_empty]
    refine Submodule.smul_mem _ e ((mem_arcFields k hlam).2 ⟨?_, fun K hK ↦ ?_⟩)
    · refine avoidFields_antitone k (B := {p | ∃ I ∈ S, p ∈ arcEnds (g I)}) ?_
        (hav _ fun p hp ⟨I, hI, hpI⟩ ↦ hg I hI p hpI hp)
      rintro p ⟨K, hK, hp⟩
      obtain ⟨I, hI, rfl⟩ := hmem K hK
      exact ⟨I, hI, hp⟩
    · obtain ⟨I, hI, rfl⟩ := hmem K hK.1
      exact hmerge I hI (hx.2 I ⟨hI, fun J hJ hJI ↦
        hinj hJ hI (hK.2 _ (Finset.mem_image_of_mem g hJ) (hmono J hJ I hI hJI))⟩)

/-- Shrinking by a small number is homotopic to the identity. -/
theorem exists_shrink_homotopy (hlt : ∀ I J : Circle.Arc, I.length < J.length → I < J)
    (E : Finset UnitAddCircle) :
    ∃ h f : (Finset Circle.Arc →₀ MarkingModule k C) →ₗ[k]
        (Finset Circle.Arc →₀ MarkingModule k C),
      (∀ c, boundary k _ _ (h c) + h (boundary k _ _ c) = c - f c) ∧
      ∀ n, ∀ c ∈ touchingChains k C n, SupportedIn k E c →
        h c ∈ touchingChains k C (n + 1) ∧ f c ∈ blobChains (cutFields k C) n ∧
          (c ∈ blobChains (cutFields k C) n → h c ∈ blobChains (cutFields k C) (n + 1)) := by
  classical
  obtain ⟨ε, hε⟩ := exists_isSmall E
  let h : (Finset Circle.Arc →₀ MarkingModule k C) →ₗ[k] _ := prism k _ (shrinkArc ε)
  let f := LinearMap.id - (boundary k Circle.Arc (MarkingModule k C)).comp h -
    h.comp (boundary k Circle.Arc (MarkingModule k C))
  refine ⟨h, f, fun c ↦ ?_, fun n c hc hE ↦ ?_⟩
  · simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel
  have hS : ∀ S ∈ c.support, h (single S (c S)) ∈ touchingChains k C (n + 1) ∧
      (c ∈ blobChains (cutFields k C) n →
        h (single S (c S)) ∈ blobChains (cutFields k C) (n + 1)) ∧
      f (single S (c S)) ∈ blobChains (cutFields k C) n := by
    intro S hS
    have hne := Finsupp.mem_support_iff.1 hS
    have hn : S.card = n := by_contra fun h' ↦ hne ((hc S).2 h')
    have ht : IsTouching S := by
      by_contra ht
      exact hne (by simpa [touchingFields, ht] using (hc S).1)
    have hx : c S ∈ arcLabels k C S := by simpa [touchingFields, ht] using (hc S).1
    obtain ⟨h1, h2, h3⟩ :=
      exists_shrink_single k hlt hε n S (hE S hne).1 hn (c S) (hE S hne).2 ht hx
    refine ⟨h1, fun ho ↦ h2 ?_, ?_⟩
    · by_contra hl
      exact hne (by simpa [cutFields_empty, arcFields, hl] using (ho S).1)
    · obtain ⟨e, he⟩ := exists_boundary_prism (k := k) (M := MarkingModule k C) (shrinkArc ε) S
      convert h3 e using 1
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, sub_sub]
      rw [he (c S), sub_sub_cancel]
  have hdec : c = ∑ S ∈ c.support, single S (c S) := (Finsupp.sum_single c).symm
  refine ⟨?_, ?_, fun ho ↦ ?_⟩
  all_goals rw [hdec, map_sum]; refine sum_mem fun S hS' ↦ ?_
  exacts [(hS S hS').1, (hS S hS').2.2, (hS S hS').2.1 ho]

/-- The inclusion of the chains on arcs disjoint or nested into those on touching arcs is an
isomorphism on homology. -/
theorem exists_homologyEquiv_touchingFields
    (hlt : ∀ I J : Circle.Arc, I.length < J.length → I < J) (n : ℕ) :
    Nonempty (BlobHomology (touchingFamily k C) n ≃ₗ[k]
      BlobHomology (cutFields k C) n) := by
  classical
  have hold : ∀ m, blobChains (cutFields k C) m ≤ touchingChains k C m := fun m c hc S ↦
    ⟨arcFields_le_touchingFields k S (by simpa [cutFields_empty] using (hc S).1), (hc S).2⟩
  have hcyc : blobCycles (cutFields k C) n ≤
      blobCycles (touchingFamily k C) n :=
    inf_le_inf_right _ (hold n)
  let ψ : blobCycles (cutFields k C) n →ₗ[k]
      BlobHomology (touchingFamily k C) n :=
    (Submodule.mkQ _).comp (Submodule.inclusion hcyc)
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨⟨c, hc, hc0⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hc0
    obtain ⟨E, hE⟩ := exists_supportedIn k c
    obtain ⟨h, f, hd, hmem⟩ := exists_shrink_homotopy k (C := C) hlt E
    obtain ⟨h1, h2, -⟩ := hmem n c hc hE
    have heq := hd c
    rw [hc0, map_zero, add_zero] at heq
    have hf0 : boundary k _ _ (f c) = 0 := by
      have := congrArg (boundary k Circle.Arc (MarkingModule k C)) heq
      rw [boundary_boundary, map_sub, hc0, zero_sub, eq_comm, neg_eq_zero] at this
      exact this
    refine ⟨⟨f c, h2, hf0⟩, (Submodule.Quotient.eq _).2 ⟨-h c, neg_mem h1, ?_⟩⟩
    rw [map_neg, heq, neg_sub]
    rfl
  have hker : LinearMap.ker ψ = ((blobChains (cutFields k C) (n + 1)).map
      (boundary k Circle.Arc (MarkingModule k C))).comap
        (blobCycles (cutFields k C) n).subtype := by
    ext ⟨z, hz, hz0⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_inclusion]
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨E₁, hE₁⟩ := exists_supportedIn k w
      obtain ⟨E₂, hE₂⟩ := exists_supportedIn k z
      obtain ⟨h, f, hd, hmem⟩ := exists_shrink_homotopy k (C := C) hlt (E₁ ∪ E₂)
      obtain ⟨-, hfw, -⟩ := hmem _ w hw (hE₁.mono Finset.subset_union_left)
      obtain ⟨-, -, hhz⟩ := hmem n z (hold n hz) (hE₂.mono Finset.subset_union_right)
      refine ⟨h z + f w, add_mem (hhz hz) hfw, ?_⟩
      have hw' := congrArg (boundary k Circle.Arc (MarkingModule k C)) (hd w)
      rw [hwz, map_add, boundary_boundary, zero_add, map_sub, hwz] at hw'
      rw [map_add, hw']
      abel
    · rintro ⟨w, hw, hwz⟩
      exact ⟨w, hold _ hw, hwz⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).symm.trans (ψ.quotKerEquivOfSurjective hsurj)).symm⟩

end Homotopy

end BlobComplex

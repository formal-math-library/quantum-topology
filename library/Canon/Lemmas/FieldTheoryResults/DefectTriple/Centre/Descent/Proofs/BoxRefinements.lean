/-
Disjoint boxes inside given boxes.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.AnchoredBoxes

/-!
# Disjoint boxes inside given boxes

Finitely many disjoint boxes inside given disjoint boxes in the cube are the boxes of a morphism
of little cubes into as many cubes as there are given boxes, and such a morphism factors through
another exactly when each of its boxes is inside one of the other.  Any two families meet in
their intersections, and every configuration of anchors is separated by a family.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.BoxRefinement`, its morphism `toHom` and its meets `meet`
* `FieldTheoryResults.DefectTriple.BoxRefinement.exists_comp_toHom`
* `FieldTheoryResults.DefectTriple.BoxRefinement.exists_separates`
-/

noncomputable section

open Set InfinityCat

namespace FieldTheoryResults.DefectTriple

variable {d k : ℕ}

/-- A box inside another is its composite with a box in the cube. -/
theorem exists_comp_eq_of_image_subset {c c' : RectEmb d} (h : c'.image ⊆ c.image) :
    ∃ e : RectEmb d, c.comp e = c' := by
  refine ⟨⟨(fun i => c'.scale i / c.scale i, fun i => (c'.shift i - c.shift i) / c.scale i),
    fun i => div_pos (c'.scale_pos i) (c.scale_pos i), fun x hx => ?_⟩, RectEmb.ext ?_ ?_⟩
  · obtain ⟨y, hy, e⟩ : ∃ y ∈ openCube d, c.toFun y = c'.toFun x := h ⟨x, hx, rfl⟩
    convert hy using 1
    funext i
    have e := congrFun e i
    simp only [RectEmb.toFun] at e
    field_simp [(c.scale_pos i).ne']
    linarith
  · funext i
    exact mul_div_cancel₀ _ (c.scale_pos i).ne'
  · funext i
    show c.scale i * ((c'.shift i - c.shift i) / c.scale i) + c.shift i = c'.shift i
    rw [mul_div_cancel₀ _ (c.scale_pos i).ne', sub_add_cancel]

/-- A composite with a box determines the box composed with. -/
theorem comp_left_cancel {c e e' : RectEmb d} (h : c.comp e = c.comp e') : e = e' := by
  have hs := congrArg RectEmb.scale h
  have ht := congrArg RectEmb.shift h
  simp only [RectEmb.comp, RectEmb.scale, RectEmb.shift] at hs ht
  exact RectEmb.ext (funext fun i => mul_left_cancel₀ (c.scale_pos i).ne' (congrFun hs i))
    (funext fun i => mul_left_cancel₀ (c.scale_pos i).ne' (add_right_cancel (congrFun ht i)))

/-- Two boxes that meet meet in a box. -/
theorem exists_image_eq_inter {c c' : RectEmb d} (h : (c.image ∩ c'.image).Nonempty) :
    ∃ e : RectEmb d, e.image = c.image ∩ c'.image := by
  obtain ⟨y, hy, hy'⟩ := h
  let lo := fun i => max (c.shift i - c.scale i) (c'.shift i - c'.scale i)
  let hi := fun i => min (c.shift i + c.scale i) (c'.shift i + c'.scale i)
  have hlt : ∀ i, lo i < hi i := fun i => by
    obtain ⟨h₁, h₂⟩ := (mem_image_iff _ _).1 hy i
    obtain ⟨h₃, h₄⟩ := (mem_image_iff _ _).1 hy' i
    exact (max_lt h₁ h₃).trans (lt_min h₂ h₄)
  refine ⟨RectEmb.ofCoeff (fun i => (hi i - lo i) / 2) (fun i => (hi i + lo i) / 2)
    (fun i => by linarith [hlt i]) fun i => ⟨?_, ?_⟩, ?_⟩
  · have : -1 ≤ lo i := (c.shift_bounds i).1.trans (le_max_left _ _)
    linarith
  · have : hi i ≤ 1 := (min_le_left _ _).trans (c.shift_bounds i).2
    linarith
  · ext z
    rw [mem_inter_iff, mem_image_iff, mem_image_iff, mem_image_iff]
    simp only [RectEmb.ofCoeff, RectEmb.scale, RectEmb.shift]
    refine ⟨fun hz => ⟨fun i => ?_, fun i => ?_⟩, fun ⟨hz, hz'⟩ i => ?_⟩
    · have h₁ : lo i < z i := by linarith [hz i]
      have h₂ : z i < hi i := by linarith [hz i]
      exact ⟨(le_max_left _ _).trans_lt h₁, h₂.trans_le (min_le_left _ _)⟩
    · have h₁ : lo i < z i := by linarith [hz i]
      have h₂ : z i < hi i := by linarith [hz i]
      exact ⟨(le_max_right _ _).trans_lt h₁, h₂.trans_le (min_le_right _ _)⟩
    · have h₁ : lo i < z i := max_lt (hz i).1 (hz' i).1
      have h₂ : z i < hi i := lt_min (hz i).2 (hz' i).2
      constructor <;> linarith

/-- Finitely many disjoint boxes, each inside one of some given boxes. -/
structure BoxRefinement (P : Fin k → RectEmb d) where
  /-- The number of boxes. -/
  card : ℕ
  /-- The boxes. -/
  box : Fin card → RectEmb d
  disjoint : AreDisjointBoxes box
  /-- The given box containing each box. -/
  parent : Fin card → Fin k
  subset : ∀ i, (box i).image ⊆ (P (parent i)).image

namespace BoxRefinement

variable {P : Fin k → RectEmb d} (R R' R'' : BoxRefinement P) {m : ℕ}

instance : Preorder (BoxRefinement P) where
  le R R' := ∀ i, ∃ j, (R.box i).image ⊆ (R'.box j).image
  le_refl R i := ⟨i, subset_rfl⟩
  le_trans R R' R'' h h' i :=
    let ⟨j, hj⟩ := h i
    let ⟨l, hl⟩ := h' j
    ⟨l, hj.trans hl⟩

theorem boxUnion_subset : boxUnion R.box ⊆ boxUnion P :=
  iUnion_subset fun i => (R.subset i).trans (subset_iUnion (fun l => (P l).image) _)

/-- The box inside the cube of a box. -/
def inner (i : Fin R.card) : RectEmb d := (exists_comp_eq_of_image_subset (R.subset i)).choose

theorem comp_inner (i : Fin R.card) : (P (R.parent i)).comp (R.inner i) = R.box i :=
  (exists_comp_eq_of_image_subset (R.subset i)).choose_spec

/-- The boxes as a morphism of little cubes. -/
def toHom : CubeFam.Hom d R.card k :=
  ⟨fun i => Sum.inr ⟨R.parent i, R.inner i⟩, fun i i' l c c' hne h h' => by
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain ⟨e, hc'⟩ := Sigma.mk.inj (Sum.inr.inj h')
    obtain rfl := eq_of_heq hc
    obtain rfl := eq_of_heq hc'
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    refine disjoint_left.1 (R.disjoint i i' hne)
      (⟨z, hz, rfl⟩ : (R.box i).toFun z ∈ (R.box i).image)
      ⟨z', hz', ?_⟩
    rw [← R.comp_inner, ← R.comp_inner, RectEmb.toFun_comp, RectEmb.toFun_comp, e, hzz]⟩

theorem toHom_apply (i : Fin R.card) : R.toHom.1 i = Sum.inr ⟨R.parent i, R.inner i⟩ := rfl

theorem parent_eq (hP : AreDisjointBoxes P) {R R' : BoxRefinement P} {i : Fin R.card}
    {j : Fin R'.card} (h : (R.box i).image ⊆ (R'.box j).image) : R.parent i = R'.parent j :=
  boxUnion_eq_index hP (R.subset i (R.box i).shift_mem_image)
    (R'.subset j (h (R.box i).shift_mem_image))

/-- Finer boxes factor through coarser ones. -/
theorem exists_comp_toHom (hP : AreDisjointBoxes P) {R R' : BoxRefinement P} (h : R ≤ R') :
    ∃ g : CubeFam.Hom d R.card R'.card, g.comp R'.toHom = R.toHom := by
  choose j hj using h
  choose e he using fun i => exists_comp_eq_of_image_subset (hj i)
  refine ⟨⟨fun i => Sum.inr ⟨j i, e i⟩, fun i i' l c c' hne hi hi' => ?_⟩,
    Subtype.ext (funext fun i => ?_)⟩
  · obtain ⟨rfl, hc⟩ := Sigma.mk.inj (Sum.inr.inj hi)
    obtain ⟨hl, hc'⟩ := Sigma.mk.inj (Sum.inr.inj hi')
    obtain rfl := eq_of_heq hc
    obtain rfl := eq_of_heq hc'
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    refine disjoint_left.1 (R.disjoint i i' hne)
      (⟨z, hz, rfl⟩ : (R.box i).toFun z ∈ (R.box i).image)
      ⟨z', hz', ?_⟩
    rw [← he, ← he, RectEmb.toFun_comp, RectEmb.toFun_comp, hl, hzz]
  · show CubeFam.Slot.comp R'.toHom.1 (Sum.inr ⟨j i, e i⟩) = R.toHom.1 i
    rw [CubeFam.Slot.comp_inr_inr _ _ _ (R'.toHom_apply (j i)), R.toHom_apply]
    have hp := parent_eq hP (hj i)
    refine congrArg Sum.inr (Sigma.ext hp.symm (heq_of_eq (comp_left_cancel (c := P (R.parent i))
      ?_)))
    rw [R.comp_inner, ← he i, ← R'.comp_inner (j i), RectEmb.comp_assoc, hp]

/-- Composing with the morphism of the boxes is injective. -/
theorem comp_toHom_injective :
    Function.Injective fun g : CubeFam.Hom d m R.card => g.comp R.toHom := fun g g' h => by
  refine Subtype.ext (funext fun j => ?_)
  have hj : CubeFam.Slot.comp R.toHom.1 (g.1 j) = CubeFam.Slot.comp R.toHom.1 (g'.1 j) :=
    congrFun (congrArg Subtype.val h) j
  rcases hg : g.1 j with u | ⟨i, c⟩ <;> rcases hg' : g'.1 j with u' | ⟨i', c'⟩
  · rfl
  all_goals rw [hg, hg'] at hj
  · rw [CubeFam.Slot.comp_inr_inr _ _ _ (R.toHom_apply i')] at hj
    exact absurd hj Sum.inl_ne_inr
  · rw [CubeFam.Slot.comp_inr_inr _ _ _ (R.toHom_apply i)] at hj
    exact absurd hj Sum.inr_ne_inl
  · rw [CubeFam.Slot.comp_inr_inr _ _ _ (R.toHom_apply i),
      CubeFam.Slot.comp_inr_inr _ _ _ (R.toHom_apply i')] at hj
    obtain ⟨hl, hc⟩ := Sigma.mk.inj (Sum.inr.inj hj)
    have hb : (R.box i).comp c = (R.box i').comp c' := by
      rw [← R.comp_inner, ← R.comp_inner, RectEmb.comp_assoc, RectEmb.comp_assoc, hl,
        eq_of_heq hc]
    obtain rfl : i = i' := boxUnion_eq_index R.disjoint
      (RectEmb.image_comp_subset _ _ ((R.box i).comp c).shift_mem_image)
      (RectEmb.image_comp_subset _ c' (hb ▸ ((R.box i).comp c).shift_mem_image))
    rw [comp_left_cancel hb]

/-- The anchors in the boxes are the anchors of the composite in the given boxes. -/
theorem boxAnchors_comp_toHom (hP : AreDisjointBoxes P) (x : Fin m → openCube d)
    (g : CubeFam.Hom d m R.card) :
    (boxAnchors x hP (g.comp R.toHom)).1 = (boxAnchors x R.disjoint g).1 := funext fun j => by
  show slotAnchor P x j (CubeFam.Slot.comp R.toHom.1 (g.1 j)) = slotAnchor R.box x j (g.1 j)
  rcases g.1 j with u | ⟨i, c⟩
  · rfl
  · rw [CubeFam.Slot.comp_inr_inr _ _ _ (R.toHom_apply i)]
    show Sum.inr ((P (R.parent i)).toFun (((R.inner i).comp c).toFun (x j).1)) =
      Sum.inr ((R.box i).toFun (c.toFun (x j).1))
    rw [RectEmb.toFun_comp, ← RectEmb.toFun_comp (P _), R.comp_inner]

/-! ### Meets -/

/-- The indices of two boxes that meet. -/
abbrev MeetIndex : Type :=
  {q : Fin R.card × Fin R'.card // ((R.box q.1).image ∩ (R'.box q.2).image).Nonempty}

/-- The intersections of the boxes of two families. -/
def meet : BoxRefinement P := by
  classical
  exact
  { card := Fintype.card (MeetIndex R R')
    box := fun i => (exists_image_eq_inter ((Fintype.equivFin _).symm i).2).choose
    disjoint := fun i i' hne => by
      rw [(exists_image_eq_inter ((Fintype.equivFin _).symm i).2).choose_spec,
        (exists_image_eq_inter ((Fintype.equivFin _).symm i').2).choose_spec]
      by_cases h : ((Fintype.equivFin (MeetIndex R R')).symm i).1.1 =
          ((Fintype.equivFin (MeetIndex R R')).symm i').1.1
      · refine (R'.disjoint _ _ fun h' => hne ?_).mono inter_subset_right inter_subset_right
        exact (Fintype.equivFin _).symm.injective (Subtype.ext (Prod.ext h h'))
      · exact (R.disjoint _ _ h).mono inter_subset_left inter_subset_left
    parent := fun i => R.parent ((Fintype.equivFin (MeetIndex R R')).symm i).1.1
    subset := fun i => by
      rw [(exists_image_eq_inter ((Fintype.equivFin _).symm i).2).choose_spec]
      exact inter_subset_left.trans (R.subset _) }

open scoped Classical in
theorem exists_meet_image_eq (i : Fin (R.meet R').card) :
    ∃ a b, ((R.meet R').box i).image = (R.box a).image ∩ (R'.box b).image :=
  ⟨_, _, (exists_image_eq_inter ((Fintype.equivFin (MeetIndex R R')).symm i).2).choose_spec⟩

open scoped Classical in
theorem exists_eq_meet_image {a : Fin R.card} {b : Fin R'.card}
    (h : ((R.box a).image ∩ (R'.box b).image).Nonempty) :
    ∃ i, ((R.meet R').box i).image = (R.box a).image ∩ (R'.box b).image := by
  refine ⟨Fintype.equivFin (MeetIndex R R') ⟨(a, b), h⟩, ?_⟩
  refine (exists_image_eq_inter ((Fintype.equivFin (MeetIndex R R')).symm _).2).choose_spec.trans ?_
  rw [Equiv.symm_apply_apply]

theorem meet_le_left : R.meet R' ≤ R := fun i =>
  let ⟨a, _, h⟩ := exists_meet_image_eq R R' i
  ⟨a, h ▸ inter_subset_left⟩

theorem meet_le_right : R.meet R' ≤ R' := fun i =>
  let ⟨_, b, h⟩ := exists_meet_image_eq R R' i
  ⟨b, h ▸ inter_subset_right⟩

theorem meet_mono {R R' : BoxRefinement P} (h : R ≤ R') : R.meet R'' ≤ R'.meet R'' := fun i => by
  obtain ⟨a, b, e⟩ := exists_meet_image_eq R R'' i
  obtain ⟨a', ha⟩ := h a
  have hne : ((R'.box a').image ∩ (R''.box b).image).Nonempty :=
    (e ▸ ⟨_, ((R.meet R'').box i).shift_mem_image⟩ : ((R.box a).image ∩ _).Nonempty).mono
      (inter_subset_inter_left _ ha)
  obtain ⟨i', hi'⟩ := exists_eq_meet_image R' R'' hne
  exact ⟨i', e ▸ hi' ▸ inter_subset_inter_left _ ha⟩

theorem inter_subset_boxUnion_meet :
    boxUnion R.box ∩ boxUnion R'.box ⊆ boxUnion (R.meet R').box := fun y ⟨hy, hy'⟩ => by
  obtain ⟨a, ha⟩ := mem_iUnion.1 hy
  obtain ⟨b, hb⟩ := mem_iUnion.1 hy'
  obtain ⟨i, hi⟩ := exists_eq_meet_image R R' ⟨y, ha, hb⟩
  exact mem_iUnion.2 ⟨i, hi ▸ ⟨ha, hb⟩⟩

/-! ### Separation -/

/-- The anchors lie in the boxes, different ones in different boxes. -/
def Separates {ι : Type*} (c : ι → PUnit.{1} ⊕ (Fin d → ℝ)) : Prop :=
  (∀ j y, c j = Sum.inr y → y ∈ boxUnion R.box) ∧
    ∀ j j' y y' i, c j = Sum.inr y → c j' = Sum.inr y' → y ∈ (R.box i).image →
      y' ∈ (R.box i).image → j = j'

theorem Separates.meet {ι : Type*} {c : ι → PUnit.{1} ⊕ (Fin d → ℝ)} {R R' : BoxRefinement P}
    (h : R.Separates c) (h' : R'.Separates c) : (R.meet R').Separates c :=
  ⟨fun j y hy => inter_subset_boxUnion_meet R R' ⟨h.1 j y hy, h'.1 j y hy⟩,
    fun j j' y y' i hy hy' hi hi' => by
      obtain ⟨a, b, e⟩ := exists_meet_image_eq R R' i
      rw [e] at hi hi'
      exact h.2 j j' y y' a hy hy' hi.1 hi'.1⟩

/-- Every configuration of anchors in the given boxes is separated by smaller boxes. -/
theorem exists_separates (hP : AreDisjointBoxes P) (c : Anchors (Fin m) (boxUnion P)) :
    ∃ R : BoxRefinement P, R.Separates c.1 := by
  let J := {j : Fin m // (c.1 j).isRight = true}
  let e := Fintype.equivFin J
  have hJ : ∀ j : J, c.1 j.1 = Sum.inr (anchorValue (c.1 j.1)) := fun j => by
    have := j.2
    rcases hc : c.1 j.1 with u | y
    · simp [hc] at this
    · rfl
  let q : Anchors (Fin (Fintype.card J)) (boxUnion P) :=
    ⟨fun i => c.1 (e.symm i).1, fun i y h => c.2.1 _ y h,
      fun i i' y h h' => e.symm.injective (Subtype.ext (c.2.2 _ _ y h h'))⟩
  let g := boxesAround (fun _ => (⟨0, zero_mem_openCube d⟩ : openCube d)) hP
    (q, fun _ _ => ⟨1, (one_pos : (0 : ℝ) < 1)⟩)
  have hg : ∀ i, ∃ l u, g.1 i = Sum.inr ⟨l, u⟩ ∧ ((P l).comp u).toFun 0 =
      anchorValue (c.1 (e.symm i).1) := fun i => by
    have h : slotAnchor P (fun _ => (⟨0, zero_mem_openCube d⟩ : openCube d)) i (g.1 i) =
        c.1 (e.symm i).1 :=
      congrFun (congrArg Subtype.val
        (boxAnchors_boxesAround (fun _ => (⟨0, zero_mem_openCube d⟩ : openCube d)) hP
          (q, fun _ _ => ⟨1, (one_pos : (0 : ℝ) < 1)⟩))) i
    rw [hJ] at h
    rcases hs : g.1 i with u | ⟨l, u⟩ <;> rw [hs] at h
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨l, u, rfl, (RectEmb.toFun_comp _ _ _).trans (Sum.inr.inj h)⟩
  choose l u hgs hg0 using hg
  let R : BoxRefinement P :=
    { card := Fintype.card J
      box := fun i => (P (l i)).comp (u i)
      disjoint := fun i i' hne => by
        by_cases h : l i = l i'
        · refine disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
          rw [RectEmb.toFun_comp, RectEmb.toFun_comp, h] at hzz
          exact disjoint_left.1 (g.2 i i' (l i') (u i) (u i') hne (h ▸ hgs i) (hgs i'))
            ⟨z, hz, rfl⟩ ⟨z', hz', (P (l i')).toFun_injective hzz⟩
        · exact (hP _ _ h).mono (RectEmb.image_comp_subset _ _) (RectEmb.image_comp_subset _ _)
      parent := l
      subset := fun i => RectEmb.image_comp_subset _ _ }
  have hin : ∀ (j : Fin m) y, c.1 j = Sum.inr y → ∃ i, y ∈ (R.box i).image ∧ (e.symm i).1 = j :=
    fun j y hy => ⟨e ⟨j, by simp [hy]⟩, ⟨0, zero_mem_openCube d, by
      rw [hg0, Equiv.symm_apply_apply, hy]
      rfl⟩, by rw [Equiv.symm_apply_apply]⟩
  refine ⟨R, fun j y hy => ?_, fun j j' y y' i hy hy' hi hi' => ?_⟩
  · obtain ⟨i, hi, -⟩ := hin j y hy
    exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨i₁, h₁, rfl⟩ := hin j y hy
    obtain ⟨i₂, h₂, rfl⟩ := hin j' y' hy'
    rw [boxUnion_eq_index R.disjoint h₁ hi, boxUnion_eq_index R.disjoint h₂ hi']

end BoxRefinement

end FieldTheoryResults.DefectTriple

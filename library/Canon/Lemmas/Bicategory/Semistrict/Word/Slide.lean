import Canon.Lemmas.Bicategory.Semistrict.Word.Cell

/-!
# Sliding two words past each other

The interchange 2-isomorphism of the 1-morphisms of two words is a cell between the two words
made of the first and the second tensored with the ends of the other.  Its laws are those of the
interchanger: empty words, concatenations, naturality, and tensoring.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.Word.tensL`, `tensR`: tensoring with one list.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Word.slideIso`: the interchanger of two words.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {a b c d c' d' : List B}

/-- A word tensored with a list on the left. -/
abbrev tensL (l : List B) (q : M.Word b d) : M.Word (l ++ b) (l ++ d) :=
  q.tensTo l [] (List.append_nil _).symm (List.append_nil _)

/-- A word tensored with a list on the right. -/
abbrev tensR (p : M.Word a c) (r : List B) : M.Word (a ++ r) (c ++ r) :=
  p.tens [] r

/-- The 1-morphism of a word tensored on the left. -/
theorem eval_tensL_heq (l : List B) (q : M.Word b d) :
    HEq (q.tensL l).eval ((M.tensorLeft (M.tensorList l)).obj q.eval) := by
  refine (heq_of_eq (congrArg eval (tensTo_eq l [] q _ _))).trans
    ((eval_cast _ _ _).trans ((heq_of_eq (eval_tens l [] q)).trans ?_))
  exact (M.tensorBetween_obj l [] q.eval).trans (M.tensorLeft_obj_congr rfl
    (M.tensorObj_unit_right _) (M.tensorObj_unit_right _) (M.tensorRight_unit_obj q.eval))

/-- The 1-morphism of a word tensored on the right. -/
theorem eval_tensR_heq (p : M.Word a c) (r : List B) :
    HEq (p.tensR r).eval ((M.tensorRight (M.tensorList r)).obj p.eval) :=
  (heq_of_eq (eval_tens [] r p)).trans
    ((M.tensorBetween_obj [] r p.eval).trans (M.tensorLeft_unit_obj _))

/-- Tensoring on the left preserves concatenation. -/
theorem tensL_append (l : List B) (q : M.Word b d) (q' : M.Word d d') :
    (q.append q').tensL l = (q.tensL l).append (q'.tensL l) := by
  have key : ∀ {x x' y y' z z' : List B} (hx : x = x') (hy : y = y') (hz : z = z')
      (s : M.Word x y) (t : M.Word y z),
      (s.append t).cast hx hz = (s.cast hx hy).append (t.cast hy hz) := by
    intro x x' y y' z z' hx hy hz s t
    subst hx hy hz
    rfl
  rw [tensL, tensL, tensL, tensTo_eq, tensTo_eq, tensTo_eq, tens_append]
  exact key _ _ _ _ _

/-- Tensoring on the right preserves concatenation. -/
theorem tensR_append (p : M.Word a c) (p' : M.Word c c') (r : List B) :
    (p.append p').tensR r = (p.tensR r).append (p'.tensR r) :=
  tens_append [] r p p'

/-- A cell along equalities of lists. -/
def Cell.reindex {x x' z z' : List B} (hx : x = x') (hz : z = z') {p q : M.Word x z}
    (α : Cell p q) : Cell (p.cast hx hz) (q.cast hx hz) := by
  subst hx hz
  exact α

/-- A cell along equalities of lists is equal to the cell. -/
theorem Cell.reindex_heq {x x' z z' : List B} (hx : x = x') (hz : z = z') {p q : M.Word x z}
    (α : Cell p q) : HEq (α.reindex hx hz) α := by
  subst hx hz
  rfl

/-- A cell tensored with a list on the left. -/
def Cell.tensL (l : List B) {q q' : M.Word b d} (α : Cell q q') :
    Cell (q.tensL l) (q'.tensL l) :=
  ((α.tens l []).reindex (List.append_nil _) (List.append_nil _)).cast
    (tensTo_eq l [] q _ _).symm (tensTo_eq l [] q' _ _).symm

/-- A cell tensored with a list on the right. -/
def Cell.tensR {p p' : M.Word a c} (α : Cell p p') (r : List B) :
    Cell (p.tensR r) (p'.tensR r) :=
  α.tens [] r

/-- The 2-morphism of a cell tensored on the left. -/
theorem Cell.tensL_heq (l : List B) {q q' : M.Word b d} (α : Cell q q') :
    HEq (α.tensL l) ((M.tensorLeft (M.tensorList l)).map α) := by
  refine (Cell.cast_heq _ _ _).trans ((Cell.reindex_heq _ _ _).trans ((α.tens_heq l []).trans ?_))
  exact (M.tensorBetween_map l [] α).trans (M.tensorLeft_map_congr rfl
    (M.tensorObj_unit_right _) (M.tensorObj_unit_right _) (M.tensorRight_unit_obj _)
    (M.tensorRight_unit_obj _) (M.tensorRight_unit_map α))

/-- The 2-morphism of a cell tensored on the right. -/
theorem Cell.tensR_heq {p p' : M.Word a c} (α : Cell p p') (r : List B) :
    HEq (α.tensR r) ((M.tensorRight (M.tensorList r)).map α) :=
  (α.tens_heq [] r).trans ((M.tensorBetween_map [] r α).trans (M.tensorLeft_unit_map _))

/-- The second word tensored on the left, followed by the first tensored on the right. -/
abbrev slideSource (p : M.Word a c) (q : M.Word b d) : M.Word (a ++ b) (c ++ d) :=
  (q.tensL a).append (p.tensR d)

/-- The first word tensored on the right, followed by the second tensored on the left. -/
abbrev slideTarget (p : M.Word a c) (q : M.Word b d) : M.Word (a ++ b) (c ++ d) :=
  (p.tensR b).append (q.tensL c)

/-- The 1-morphism of the source of the interchanger of two words. -/
theorem eval_slideSource_heq (p : M.Word a c) (q : M.Word b d) :
    HEq (slideSource p q).eval ((M.tensorLeft (M.tensorList a)).obj q.eval ≫
      (M.tensorRight (M.tensorList d)).obj p.eval) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append a b)
    (M.tensorList_append a d) (M.tensorList_append c d) (q.eval_tensL_heq a) (p.eval_tensR_heq d))

/-- The 1-morphism of the target of the interchanger of two words. -/
theorem eval_slideTarget_heq (p : M.Word a c) (q : M.Word b d) :
    HEq (slideTarget p q).eval ((M.tensorRight (M.tensorList b)).obj p.eval ≫
      (M.tensorLeft (M.tensorList c)).obj q.eval) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append a b)
    (M.tensorList_append c b) (M.tensorList_append c d) (p.eval_tensR_heq b) (q.eval_tensL_heq c))

/-- The interchanger of two words. -/
def slideIso (p : M.Word a c) (q : M.Word b d) : (slideSource p q).eval ≅ (slideTarget p q).eval :=
  eqToIso (eq_of_heq ((eval_slideSource_heq p q).trans (homCast_obj
      (M.tensorList_append a b).symm (M.tensorList_append c d).symm _).symm)) ≪≫
    (homCast (M.tensorList_append a b).symm (M.tensorList_append c d).symm).mapIso
      (M.interchange p.eval q.eval) ≪≫
    eqToIso (eq_of_heq ((eval_slideTarget_heq p q).trans (homCast_obj
      (M.tensorList_append a b).symm (M.tensorList_append c d).symm _).symm)).symm

/-- The cell that slides the second word past the first. -/
abbrev slide (p : M.Word a c) (q : M.Word b d) : Cell (slideSource p q) (slideTarget p q) :=
  (slideIso p q).hom

/-- The inverse slide. -/
abbrev unslide (p : M.Word a c) (q : M.Word b d) : Cell (slideTarget p q) (slideSource p q) :=
  (slideIso p q).inv

/-- A slide is the interchanger. -/
theorem slide_heq (p : M.Word a c) (q : M.Word b d) :
    HEq (slide p q) (M.interchange p.eval q.eval).hom := by
  simp only [slide, slideIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  exact (eqToHom_conj_cell_heq _ _ _).trans (homCast_map _ _ _)

/-- Interchangers of equal 1-morphisms are equal. -/
theorem interchange_heq_congr {A A' X X' C C' Y Y' : B} (hA : A = C) (hA' : A' = C')
    (hX : X = Y) (hX' : X' = Y') {f : A ⟶ A'} {f' : C ⟶ C'} {g : X ⟶ X'} {g' : Y ⟶ Y'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (M.interchange f g).hom (M.interchange f' g').hom := by
  subst hA hA' hX hX'
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Sliding past the empty word does nothing. -/
theorem slide_nil_left (a : List B) (q : M.Word b d) :
    HEq (slide (.nil a) q) (𝟙 (q.tensL a).eval) := by
  refine (slide_heq _ q).trans ?_
  rw [eval_nil, M.interchange_id_left]
  refine eqToHom_cell_heq (M.tensorList_append a b).symm (M.tensorList_append a d).symm _ ?_
  rw [M.tensorRight_id, Strict.comp_id]
  exact (q.eval_tensL_heq a).symm

/-- Sliding the empty word does nothing. -/
theorem slide_nil_right (p : M.Word a c) (b : List B) :
    HEq (slide p (.nil b)) (𝟙 (p.tensR b).eval) := by
  refine (slide_heq p _).trans ?_
  rw [eval_nil, M.interchange_id_right]
  refine eqToHom_cell_heq (M.tensorList_append a b).symm (M.tensorList_append c b).symm _ ?_
  rw [M.tensorLeft_id, Strict.id_comp]
  exact (p.eval_tensR_heq b).symm

/-- Sliding past a concatenation slides past its two parts in turn. -/
theorem slide_append_left (p : M.Word a c) (p' : M.Word c c') (q : M.Word b d) :
    HEq (slide (p.append p') q)
      ((slide p q).post (p'.tensR d) ≫
        ((slide p' q).pre (p.tensR b)).cast (append_assoc _ _ _).symm rfl :
          Cell ((slideSource p q).append (p'.tensR d))
            ((p.tensR b).append (slideTarget p' q))) := by
  refine (slide_heq _ q).trans ?_
  refine (interchange_heq_congr rfl rfl rfl rfl (heq_of_eq (eval_append p p')) HEq.rfl).trans ?_
  rw [M.interchange_comp_left]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc]
  have hab := (M.tensorList_append a b).symm
  have hcd := (M.tensorList_append c' d).symm
  refine conj_comp_cell_heq hab hcd _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [eval_append]
    exact comp_heq_comp hab (M.tensorList_append c d).symm hcd
      (eval_slideSource_heq p q).symm (p'.eval_tensR_heq d).symm
  · rw [eval_append]
    exact comp_heq_comp hab (M.tensorList_append c d).symm hcd
      (eval_slideTarget_heq p q).symm (p'.eval_tensR_heq d).symm
  · rw [eval_append]
    exact comp_heq_comp hab (M.tensorList_append c b).symm hcd
      (p.eval_tensR_heq b).symm (eval_slideTarget_heq p' q).symm
  · exact ((Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_append a b)
      (M.tensorList_append c d) (M.tensorList_append c' d) (eval_slideSource_heq p q)
      (eval_slideTarget_heq p q) (slide_heq p q) (p'.eval_tensR_heq d))).symm
  · exact ((Cell.cast_heq _ _ _).trans ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq
      (M.tensorList_append a b) (M.tensorList_append c b) (M.tensorList_append c' d)
      (p.eval_tensR_heq b) (eval_slideSource_heq p' q) (eval_slideTarget_heq p' q)
      (slide_heq p' q)))).symm

/-- Sliding a concatenation slides its two parts in turn. -/
theorem slide_append_right (p : M.Word a c) (q : M.Word b d) (q' : M.Word d d') :
    HEq (slide p (q.append q'))
      (((slide p q').pre (q.tensL a)).cast rfl (append_assoc _ _ _).symm ≫
        (slide p q).post (q'.tensL c) :
          Cell ((q.tensL a).append (slideSource p q'))
            ((slideTarget p q).append (q'.tensL c))) := by
  refine (slide_heq p _).trans ?_
  refine (interchange_heq_congr rfl rfl rfl rfl HEq.rfl (heq_of_eq (eval_append q q'))).trans ?_
  rw [M.interchange_comp_right]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc]
  have hab := (M.tensorList_append a b).symm
  have hcd := (M.tensorList_append c d').symm
  refine conj_comp_cell_heq hab hcd _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [eval_append]
    exact comp_heq_comp hab (M.tensorList_append a d).symm hcd
      (q.eval_tensL_heq a).symm (eval_slideSource_heq p q').symm
  · rw [eval_append, eval_append]
    simp only [Strict.assoc]
    refine comp_heq_comp hab (M.tensorList_append a d).symm hcd (q.eval_tensL_heq a).symm
      (comp_heq_comp (M.tensorList_append a d).symm (M.tensorList_append c d).symm hcd
        (p.eval_tensR_heq d).symm (q'.eval_tensL_heq c).symm)
  · rw [eval_append]
    exact comp_heq_comp hab (M.tensorList_append c d).symm hcd
      (eval_slideTarget_heq p q).symm (q'.eval_tensL_heq c).symm
  · exact ((Cell.cast_heq _ _ _).trans ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq
      (M.tensorList_append a b) (M.tensorList_append a d) (M.tensorList_append c d')
      (q.eval_tensL_heq a) (eval_slideSource_heq p q') (eval_slideTarget_heq p q')
      (slide_heq p q')))).symm
  · exact ((Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_append a b)
      (M.tensorList_append c d) (M.tensorList_append c d') (eval_slideSource_heq p q)
      (eval_slideTarget_heq p q) (slide_heq p q) (q'.eval_tensL_heq c))).symm

/-- A slide is natural in the first word. -/
theorem slide_natural_left {p p' : M.Word a c} (α : Cell p p') (q : M.Word b d) :
    (α.tensR d).pre (q.tensL a) ≫ slide p' q = slide p q ≫ (α.tensR b).post (q.tensL c) := by
  have hab := M.tensorList_append a b
  have hcd := M.tensorList_append c d
  refine eq_of_heq ((comp_cell_heq hab hcd (eval_slideSource_heq p q) (eval_slideSource_heq p' q)
    (eval_slideTarget_heq p' q) ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq hab
      (M.tensorList_append a d) hcd (q.eval_tensL_heq a) (p.eval_tensR_heq d)
      (p'.eval_tensR_heq d) (α.tensR_heq d))) (slide_heq p' q)).trans ?_)
  rw [M.interchange_naturality_left]
  exact (comp_cell_heq hab hcd (eval_slideSource_heq p q) (eval_slideTarget_heq p q)
    (eval_slideTarget_heq p' q) (slide_heq p q) ((Cell.post_heq _ _).trans
      (whiskerRight_cell_heq hab (M.tensorList_append c b) hcd (p.eval_tensR_heq b)
        (p'.eval_tensR_heq b) (α.tensR_heq b) (q.eval_tensL_heq c)))).symm

/-- A slide is natural in the second word. -/
theorem slide_natural_right (p : M.Word a c) {q q' : M.Word b d} (β : Cell q q') :
    (β.tensL a).post (p.tensR d) ≫ slide p q' = slide p q ≫ (β.tensL c).pre (p.tensR b) := by
  have hab := M.tensorList_append a b
  have hcd := M.tensorList_append c d
  refine eq_of_heq ((comp_cell_heq hab hcd (eval_slideSource_heq p q) (eval_slideSource_heq p q')
    (eval_slideTarget_heq p q') ((Cell.post_heq _ _).trans (whiskerRight_cell_heq hab
      (M.tensorList_append a d) hcd (q.eval_tensL_heq a) (q'.eval_tensL_heq a)
      (β.tensL_heq a) (p.eval_tensR_heq d))) (slide_heq p q')).trans ?_)
  rw [M.interchange_naturality_right]
  exact (comp_cell_heq hab hcd (eval_slideSource_heq p q) (eval_slideTarget_heq p q)
    (eval_slideTarget_heq p q') (slide_heq p q) ((Cell.pre_heq _ _).trans
      (whiskerLeft_cell_heq hab (M.tensorList_append c b) hcd (p.eval_tensR_heq b)
        (q.eval_tensL_heq c) (q'.eval_tensL_heq c) (β.tensL_heq c)))).symm

/-- The slide of a word tensored on the left is the slide tensored on the left. -/
theorem slide_tensL (l : List B) (p : M.Word a c) (q : M.Word b d) :
    HEq (slide (p.tensL l) q) ((slide p q).tensL l) := by
  refine (slide_heq _ q).trans ?_
  refine HEq.trans ?_ (Cell.tensL_heq l _).symm
  refine (interchange_heq_congr (M.tensorList_append l a) (M.tensorList_append l c) rfl rfl
    (p.eval_tensL_heq l) HEq.rfl).trans ((M.interchange_tensorLeft _ _ _).trans ?_)
  exact M.tensorLeft_map_congr rfl (M.tensorList_append a b).symm (M.tensorList_append c d).symm
    (eval_slideSource_heq p q).symm (eval_slideTarget_heq p q).symm (slide_heq p q).symm

/-- The slide of a word tensored on the right is the slide past the other word tensored on the
left. -/
theorem slide_tensR_tensL (m : List B) (p : M.Word a c) (q : M.Word b d) :
    HEq (slide (p.tensR m) q) (slide p (q.tensL m)) := by
  refine (slide_heq _ q).trans (HEq.trans ?_ (slide_heq p _).symm)
  refine (interchange_heq_congr (M.tensorList_append a m) (M.tensorList_append c m) rfl rfl
    (p.eval_tensR_heq m) HEq.rfl).trans ((M.interchange_tensorRight_tensorLeft _ _ _).trans ?_)
  exact interchange_heq_congr rfl rfl (M.tensorList_append m b).symm
    (M.tensorList_append m d).symm HEq.rfl (q.eval_tensL_heq m).symm

/-- The slide past a word tensored on the right is the slide tensored on the right. -/
theorem slide_tensR (r : List B) (p : M.Word a c) (q : M.Word b d) :
    HEq (slide p (q.tensR r)) ((slide p q).tensR r) := by
  refine (slide_heq p _).trans ?_
  refine HEq.trans ?_ (Cell.tensR_heq _ r).symm
  refine (interchange_heq_congr rfl rfl (M.tensorList_append b r) (M.tensorList_append d r)
    HEq.rfl (q.eval_tensR_heq r)).trans ((M.interchange_tensorRight _ _ _).trans ?_)
  exact M.tensorRight_map_congr rfl (M.tensorList_append a b).symm (M.tensorList_append c d).symm
    (eval_slideSource_heq p q).symm (eval_slideTarget_heq p q).symm (slide_heq p q).symm

end CategoryTheory.Bicategory.SemistrictMonoidal.Word

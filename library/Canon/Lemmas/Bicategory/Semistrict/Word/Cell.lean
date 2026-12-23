import Canon.Lemmas.Bicategory.Semistrict.Word.Basic

/-!
# 2-morphisms between words

A cell between two words is a 2-morphism between their 1-morphisms.  Cells are whiskered with
words on either side and tensored with lists on either side.  The laws of these operations are
stated with heterogeneous equality; for explicit lists and words both sides have types that are
equal by definition, so a law becomes an equality by `eq_of_heq`.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.Word.Cell`: cells.
* `Cell.pre`, `Cell.post`, `Cell.tens`: whiskering and tensoring.
* `Cell.cast`: a cell along equalities of words.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {x y z t : List B}

/-- A cell: a 2-morphism between the 1-morphisms of two words. -/
abbrev Cell (p q : M.Word x z) : Type w :=
  p.eval ⟶ q.eval

/-- A cell along equalities of words. -/
def Cell.cast {p p' q q' : M.Word x z} (hp : p = p') (hq : q = q') (α : Cell p q) : Cell p' q' :=
  hp ▸ hq ▸ α

/-- A transported cell is equal to the cell. -/
theorem Cell.cast_heq {p p' q q' : M.Word x z} (hp : p = p') (hq : q = q') (α : Cell p q) :
    HEq (α.cast hp hq) α := by
  subst hp hq
  rfl

/-- A cell whiskered on the left with a word. -/
def Cell.pre (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) :
    Cell (u.append p) (u.append q) :=
  eqToHom (eval_append u p) ≫ u.eval ◁ α ≫ eqToHom (eval_append u q).symm

/-- A cell whiskered on the right with a word. -/
def Cell.post {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) :
    Cell (p.append v) (q.append v) :=
  eqToHom (eval_append p v) ≫ α ▷ v.eval ≫ eqToHom (eval_append q v).symm

/-- A cell tensored with lists on both sides. -/
def Cell.tens (l r : List B) {p q : M.Word x z} (α : Cell p q) :
    Cell (p.tens l r) (q.tens l r) :=
  eqToHom (eval_tens l r p) ≫ (M.tensorBetween l r).map α ≫ eqToHom (eval_tens l r q).symm

namespace Cell

/-- The 2-morphism of a cell whiskered on the left. -/
theorem pre_heq (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) :
    HEq (α.pre u) (u.eval ◁ α) :=
  eqToHom_conj_cell_heq _ _ _

/-- The 2-morphism of a cell whiskered on the right. -/
theorem post_heq {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) :
    HEq (α.post v) (α ▷ v.eval) :=
  eqToHom_conj_cell_heq _ _ _

/-- The 2-morphism of a tensored cell. -/
theorem tens_heq (l r : List B) {p q : M.Word x z} (α : Cell p q) :
    HEq (α.tens l r) ((M.tensorBetween l r).map α) :=
  eqToHom_conj_cell_heq _ _ _

/-- Whiskering on the left preserves identities. -/
@[simp]
theorem pre_id (u : M.Word x y) (p : M.Word y z) :
    pre u (𝟙 p.eval : Cell p p) = 𝟙 (u.append p).eval := by
  simp [pre]

/-- Whiskering on the left preserves composites. -/
theorem pre_comp (u : M.Word x y) {p q r : M.Word y z} (α : Cell p q) (β : Cell q r) :
    pre u (α ≫ β : Cell p r) = α.pre u ≫ β.pre u := by
  simp [pre]

/-- Whiskering on the right preserves identities. -/
@[simp]
theorem post_id (p : M.Word x y) (v : M.Word y z) :
    post (𝟙 p.eval : Cell p p) v = 𝟙 (p.append v).eval := by
  simp [post]

/-- Whiskering on the right preserves composites. -/
theorem post_comp {p q r : M.Word x y} (α : Cell p q) (β : Cell q r) (v : M.Word y z) :
    post (α ≫ β : Cell p r) v = α.post v ≫ β.post v := by
  simp [post]

/-- Tensoring preserves identities. -/
@[simp]
theorem tens_id (l r : List B) (p : M.Word x z) :
    tens l r (𝟙 p.eval : Cell p p) = 𝟙 (p.tens l r).eval := by
  simp [tens]

/-- Tensoring preserves composites. -/
theorem tens_comp (l r : List B) {p q s : M.Word x z} (α : Cell p q) (β : Cell q s) :
    tens l r (α ≫ β : Cell p s) = α.tens l r ≫ β.tens l r := by
  simp [tens]

/-- Whiskering with the empty word on the left does nothing. -/
theorem pre_nil {p q : M.Word x z} (α : Cell p q) : HEq (α.pre (Word.nil x)) α :=
  (α.pre_heq _).trans (id_whiskerLeft_heq α)

/-- Whiskering with the empty word on the right does nothing. -/
theorem post_nil {p q : M.Word x z} (α : Cell p q) : HEq (α.post (Word.nil z)) α :=
  (α.post_heq _).trans (whiskerRight_id_heq α)

/-- Whiskering twice on the left is whiskering with the concatenation. -/
theorem pre_pre (u : M.Word x y) (u' : M.Word y z) {p q : M.Word z t} (α : Cell p q) :
    HEq ((α.pre u').pre u) (α.pre (u.append u')) := by
  refine ((α.pre u').pre_heq u).trans <| HEq.trans ?_ (α.pre_heq _).symm
  refine (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl (heq_of_eq (eval_append u' p))
    (heq_of_eq (eval_append u' q)) (α.pre_heq u')).trans ?_
  rw [eval_append u u']
  exact (comp_whiskerLeft_heq _ _ _).symm

/-- Whiskering twice on the right is whiskering with the concatenation. -/
theorem post_post {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) (v' : M.Word z t) :
    HEq ((α.post v).post v') (α.post (v.append v')) := by
  refine ((α.post v).post_heq v').trans <| HEq.trans ?_ (α.post_heq _).symm
  refine (whiskerRight_cell_heq rfl rfl rfl (heq_of_eq (eval_append p v))
    (heq_of_eq (eval_append q v)) (α.post_heq v) HEq.rfl).trans ?_
  rw [eval_append v v']
  exact (whiskerRight_comp_heq _ _ _).symm

/-- Whiskering on the two sides can be done in either order. -/
theorem pre_post (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) (v : M.Word z t) :
    HEq ((α.pre u).post v) ((α.post v).pre u) := by
  refine ((α.pre u).post_heq v).trans <| HEq.trans ?_ ((α.post v).pre_heq u).symm
  refine (whiskerRight_cell_heq rfl rfl rfl (heq_of_eq (eval_append u p))
    (heq_of_eq (eval_append u q)) (α.pre_heq u) HEq.rfl).trans ?_
  exact (whisker_assoc_heq _ _ _).trans
    (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl (heq_of_eq (eval_append p v).symm)
      (heq_of_eq (eval_append q v).symm) (α.post_heq v).symm)

/-- Cells on consecutive parts of a word commute. -/
theorem exchange {p p' : M.Word x y} (α : Cell p p') {q q' : M.Word y z} (β : Cell q q') :
    α.post q ≫ β.pre p' = β.pre p ≫ α.post q' := by
  simp [pre, post, whisker_exchange_assoc]

end Cell

/-- Tensoring twice with lists is tensoring with the concatenations, on 2-morphisms. -/
theorem tensorBetween_tensorBetween_map (l' r' l r : List B) {a c : List B}
    {f g : M.tensorList a ⟶ M.tensorList c} (α : f ⟶ g) :
    HEq ((M.tensorBetween l' r').map ((M.tensorBetween l r).map α))
      ((M.tensorBetween (l' ++ l) (r ++ r')).map α) := by
  refine (M.tensorBetween_map l' r' _).trans ?_
  refine HEq.trans ?_ (M.tensorBetween_map (l' ++ l) (r ++ r') α).symm
  refine (M.tensorLeft_map_congr rfl
    (congrArg (M.tensorObj · _) (M.tensorList_append₃ l a r).symm)
    (congrArg (M.tensorObj · _) (M.tensorList_append₃ l c r).symm)
    (M.tensorRight_obj_congr rfl (M.tensorList_append₃ l a r).symm
      (M.tensorList_append₃ l c r).symm (M.tensorBetween_obj l r f))
    (M.tensorRight_obj_congr rfl (M.tensorList_append₃ l a r).symm
      (M.tensorList_append₃ l c r).symm (M.tensorBetween_obj l r g))
    (M.tensorRight_map_congr rfl (M.tensorList_append₃ l a r).symm
      (M.tensorList_append₃ l c r).symm (M.tensorBetween_obj l r f) (M.tensorBetween_obj l r g)
      (M.tensorBetween_map l r α))).trans ?_
  refine (M.tensorLeft_map_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _)
    (M.tensorLeft_tensorRight_obj (M.tensorList l) (M.tensorList r') _).symm
    (M.tensorLeft_tensorRight_obj (M.tensorList l) (M.tensorList r') _).symm
    (M.tensorLeft_tensorRight_map (M.tensorList l) (M.tensorList r') _).symm).trans ?_
  refine (M.tensorLeft_map_congr rfl (congrArg _ (M.tensorObj_assoc _ _ _))
    (congrArg _ (M.tensorObj_assoc _ _ _))
    (M.tensorLeft_obj_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _)
      (M.tensorRight_tensorRight_obj (M.tensorList r) (M.tensorList r') f))
    (M.tensorLeft_obj_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _)
      (M.tensorRight_tensorRight_obj (M.tensorList r) (M.tensorList r') g))
    (M.tensorLeft_map_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _)
      (M.tensorRight_tensorRight_obj (M.tensorList r) (M.tensorList r') f)
      (M.tensorRight_tensorRight_obj (M.tensorList r) (M.tensorList r') g)
      (M.tensorRight_tensorRight_map (M.tensorList r) (M.tensorList r') α))).trans ?_
  refine (M.tensorLeft_tensorLeft_map _ _ _).trans ?_
  exact M.tensorLeft_map_congr (M.tensorList_append l' l).symm
    (congrArg _ (M.tensorList_append r r').symm) (congrArg _ (M.tensorList_append r r').symm)
    (M.tensorRight_obj_congr (M.tensorList_append r r').symm rfl rfl HEq.rfl)
    (M.tensorRight_obj_congr (M.tensorList_append r r').symm rfl rfl HEq.rfl)
    (M.tensorRight_map_congr (M.tensorList_append r r').symm rfl rfl HEq.rfl HEq.rfl HEq.rfl)

namespace Cell

/-- Tensoring with empty lists does nothing. -/
theorem tens_nil {p q : M.Word x z} (α : Cell p q) : HEq (α.tens [] []) α := by
  refine (α.tens_heq [] []).trans ?_
  exact M.tensorBetween_nil_map α

/-- Tensoring twice is tensoring with the concatenations. -/
theorem tens_tens (l' r' l r : List B) {p q : M.Word x z} (α : Cell p q) :
    HEq ((α.tens l r).tens l' r') (α.tens (l' ++ l) (r ++ r')) := by
  refine ((α.tens l r).tens_heq l' r').trans <| HEq.trans ?_ (α.tens_heq _ _).symm
  have key : ∀ {f g f' g' : M.tensorList (l ++ x ++ r) ⟶ M.tensorList (l ++ z ++ r)}
      {β : f ⟶ g} {β' : f' ⟶ g'}, f = f' → g = g' → HEq β β' →
      HEq ((M.tensorBetween l' r').map β) ((M.tensorBetween l' r').map β') := by
    rintro _ _ _ _ _ _ rfl rfl hβ
    rw [eq_of_heq hβ]
  exact (key (eval_tens l r p) (eval_tens l r q) (α.tens_heq l r)).trans
    (tensorBetween_tensorBetween_map l' r' l r α)

/-- Tensoring distributes over whiskering on the left. -/
theorem tens_pre (l r : List B) (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) :
    HEq ((α.pre u).tens l r) ((α.tens l r).pre (u.tens l r)) := by
  refine ((α.pre u).tens_heq l r).trans <| HEq.trans ?_ ((α.tens l r).pre_heq _).symm
  rw [pre, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine (eqToHom_conj_cell_heq _ _ _).trans ?_
  exact (M.tensorBetween_whiskerLeft l r u.eval α).trans
    (whiskerLeft_cell_heq rfl rfl rfl (heq_of_eq (eval_tens l r u).symm)
      (heq_of_eq (eval_tens l r p).symm) (heq_of_eq (eval_tens l r q).symm)
      (α.tens_heq l r).symm)

/-- Tensoring distributes over whiskering on the right. -/
theorem tens_post (l r : List B) {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) :
    HEq ((α.post v).tens l r) ((α.tens l r).post (v.tens l r)) := by
  refine ((α.post v).tens_heq l r).trans <| HEq.trans ?_ ((α.tens l r).post_heq _).symm
  rw [post, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine (eqToHom_conj_cell_heq _ _ _).trans ?_
  exact (M.tensorBetween_whiskerRight l r α v.eval).trans
    (whiskerRight_cell_heq rfl rfl rfl (heq_of_eq (eval_tens l r p).symm)
      (heq_of_eq (eval_tens l r q).symm) (α.tens_heq l r).symm
      (heq_of_eq (eval_tens l r v).symm))

end Cell

end CategoryTheory.Bicategory.SemistrictMonoidal.Word

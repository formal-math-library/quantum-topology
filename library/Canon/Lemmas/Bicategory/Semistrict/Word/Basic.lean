import Canon.Lemmas.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.Semistrict.Word.Congr

/-!
# Words of whiskered 1-morphisms in a semistrict monoidal 2-category

A list of objects stands for its tensor product, bracketed to the right.  A letter is a
1-morphism between two such products, tensored on both sides with lists of objects, and a word
is a path of letters.  Concatenation of words and tensoring of words with lists are associative
by computation: for explicit lists and words the two sides of such an equality are equal by
definition, so that no transport along an equality is left in a calculation with explicit words.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.tensorList`: the tensor product of a list.
* `CategoryTheory.Bicategory.SemistrictMonoidal.tensorBetween`: tensoring with lists on both
  sides, as a functor.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Word`: words, with `eval`, `append`, `tens`.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)

/-- The tensor product of a list of objects, bracketed to the right. -/
def tensorList : List B → B
  | [] => M.tensorUnit
  | [x] => x
  | x :: y :: t => M.tensorObj x (tensorList (y :: t))

/-- The product of a non-empty list is the product of its head and the product of its tail. -/
theorem tensorList_cons (x : B) :
    ∀ t : List B, M.tensorList (x :: t) = M.tensorObj x (M.tensorList t)
  | [] => (M.tensorObj_unit_right x).symm
  | _ :: _ => rfl

/-- The product of a concatenation is the product of the products. -/
theorem tensorList_append :
    ∀ s t : List B, M.tensorList (s ++ t) = M.tensorObj (M.tensorList s) (M.tensorList t)
  | [], _ => (M.tensorObj_unit_left _).symm
  | x :: s, t => by
    rw [List.cons_append, M.tensorList_cons, tensorList_append s t, M.tensorList_cons,
      M.tensorObj_assoc]

/-- The product of three concatenated lists. -/
theorem tensorList_append₃ (l a r : List B) :
    M.tensorObj (M.tensorList l) (M.tensorObj (M.tensorList a) (M.tensorList r)) =
      M.tensorList (l ++ a ++ r) := by
  rw [M.tensorList_append, M.tensorList_append, M.tensorObj_assoc]

/-- Tensoring with the lists `l` on the left and `r` on the right. -/
def tensorBetween (l r : List B) {a c : List B} :
    (M.tensorList a ⟶ M.tensorList c) ⥤
      (M.tensorList (l ++ a ++ r) ⟶ M.tensorList (l ++ c ++ r)) :=
  M.tensorRight (M.tensorList r) ⋙ M.tensorLeft (M.tensorList l) ⋙
    homCast (M.tensorList_append₃ l a r) (M.tensorList_append₃ l c r)

/-- The value of `tensorBetween` on a 1-morphism. -/
theorem tensorBetween_obj (l r : List B) {a c : List B}
    (f : M.tensorList a ⟶ M.tensorList c) :
    HEq ((M.tensorBetween l r).obj f)
      ((M.tensorLeft (M.tensorList l)).obj ((M.tensorRight (M.tensorList r)).obj f)) :=
  homCast_obj _ _ _

/-- The value of `tensorBetween` on a 2-morphism. -/
theorem tensorBetween_map (l r : List B) {a c : List B}
    {f g : M.tensorList a ⟶ M.tensorList c} (α : f ⟶ g) :
    HEq ((M.tensorBetween l r).map α)
      ((M.tensorLeft (M.tensorList l)).map ((M.tensorRight (M.tensorList r)).map α)) :=
  homCast_map _ _ _

/-- Tensoring with lists takes identities to identities. -/
theorem tensorBetween_id (l r a : List B) :
    (M.tensorBetween l r).obj (𝟙 (M.tensorList a)) = 𝟙 _ :=
  eq_of_heq <| (M.tensorBetween_obj l r _).trans <| by
    rw [M.tensorRight_id, M.tensorLeft_id]
    exact id_hom_heq (M.tensorList_append₃ l a r)

/-- Tensoring with lists preserves composites. -/
theorem tensorBetween_comp (l r : List B) {a c e : List B}
    (f : M.tensorList a ⟶ M.tensorList c) (g : M.tensorList c ⟶ M.tensorList e) :
    (M.tensorBetween l r).obj (f ≫ g) =
      (M.tensorBetween l r).obj f ≫ (M.tensorBetween l r).obj g :=
  eq_of_heq <| (M.tensorBetween_obj l r _).trans <| by
    rw [M.tensorRight_comp, M.tensorLeft_comp]
    exact comp_heq_comp (M.tensorList_append₃ l a r) (M.tensorList_append₃ l c r)
      (M.tensorList_append₃ l e r) (M.tensorBetween_obj l r f).symm
      (M.tensorBetween_obj l r g).symm

/-- Tensoring with lists preserves left whiskering. -/
theorem tensorBetween_whiskerLeft (l r : List B) {a c e : List B}
    (f : M.tensorList a ⟶ M.tensorList c) {g g' : M.tensorList c ⟶ M.tensorList e}
    (β : g ⟶ g') :
    HEq ((M.tensorBetween l r).map (f ◁ β))
      ((M.tensorBetween l r).obj f ◁ (M.tensorBetween l r).map β) := by
  refine (M.tensorBetween_map l r _).trans ?_
  rw [M.tensorRight_whiskerLeft, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    M.tensorLeft_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact (eqToHom_conj_cell_heq _ _ _).trans
    (whiskerLeft_cell_heq (M.tensorList_append₃ l a r) (M.tensorList_append₃ l c r)
      (M.tensorList_append₃ l e r) (M.tensorBetween_obj l r f).symm
      (M.tensorBetween_obj l r g).symm (M.tensorBetween_obj l r g').symm
      (M.tensorBetween_map l r β).symm)

/-- Tensoring with lists preserves right whiskering. -/
theorem tensorBetween_whiskerRight (l r : List B) {a c e : List B}
    {f f' : M.tensorList a ⟶ M.tensorList c} (α : f ⟶ f')
    (g : M.tensorList c ⟶ M.tensorList e) :
    HEq ((M.tensorBetween l r).map (α ▷ g))
      ((M.tensorBetween l r).map α ▷ (M.tensorBetween l r).obj g) := by
  refine (M.tensorBetween_map l r _).trans ?_
  rw [M.tensorRight_whiskerRight, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    M.tensorLeft_whiskerRight]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact (eqToHom_conj_cell_heq _ _ _).trans
    (whiskerRight_cell_heq (M.tensorList_append₃ l a r) (M.tensorList_append₃ l c r)
      (M.tensorList_append₃ l e r) (M.tensorBetween_obj l r f).symm
      (M.tensorBetween_obj l r f').symm (M.tensorBetween_map l r α).symm
      (M.tensorBetween_obj l r g).symm)

/-- Tensoring with empty lists does nothing to a 1-morphism. -/
theorem tensorBetween_nil_obj {a c : List B} (f : M.tensorList a ⟶ M.tensorList c) :
    HEq ((M.tensorBetween [] []).obj f) f :=
  (M.tensorBetween_obj [] [] f).trans <|
    (M.tensorLeft_unit_obj _).trans (M.tensorRight_unit_obj f)

/-- Tensoring with empty lists does nothing to a 2-morphism. -/
theorem tensorBetween_nil_map {a c : List B} {f g : M.tensorList a ⟶ M.tensorList c}
    (α : f ⟶ g) : HEq ((M.tensorBetween [] []).map α) α :=
  (M.tensorBetween_map [] [] α).trans <|
    (M.tensorLeft_unit_map _).trans (M.tensorRight_unit_map α)

/-- Tensoring equal 1-morphisms on the left with equal objects. -/
theorem tensorLeft_obj_congr {A A' X Y X' Y' : B} (hA : A = A') (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f') :
    HEq ((M.tensorLeft A).obj f) ((M.tensorLeft A').obj f') := by
  subst hA hX hY
  rw [eq_of_heq hf]

/-- Tensoring equal 1-morphisms on the right with equal objects. -/
theorem tensorRight_obj_congr {A A' X Y X' Y' : B} (hA : A = A') (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f f') :
    HEq ((M.tensorRight A).obj f) ((M.tensorRight A').obj f') := by
  subst hA hX hY
  rw [eq_of_heq hf]

/-- Tensoring equal 2-morphisms on the left with equal objects. -/
theorem tensorLeft_map_congr {A A' X Y X' Y' : B} (hA : A = A') (hX : X = X') (hY : Y = Y')
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') {α : f ⟶ g} {α' : f' ⟶ g'}
    (hα : HEq α α') : HEq ((M.tensorLeft A).map α) ((M.tensorLeft A').map α') := by
  subst hA hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq hα]

/-- Tensoring equal 2-morphisms on the right with equal objects. -/
theorem tensorRight_map_congr {A A' X Y X' Y' : B} (hA : A = A') (hX : X = X') (hY : Y = Y')
    {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') {α : f ⟶ g} {α' : f' ⟶ g'}
    (hα : HEq α α') : HEq ((M.tensorRight A).map α) ((M.tensorRight A').map α') := by
  subst hA hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq hα]

/-- A word in `M`: a path of 1-morphisms between products of lists, each tensored on both sides
with lists of objects.  The constructors carry equalities of lists, so that the indices are
variables: recursion on a word then computes without comparing words. -/
inductive Word : List B → List B → Type (max u v)
  | stop {x z : List B} (h : x = z) : Word x z
  | step {x : List B} (l : List B) {a c : List B} (f : M.tensorList a ⟶ M.tensorList c)
      (r : List B) (h : x = l ++ a ++ r) {z : List B} (p : Word (l ++ c ++ r) z) : Word x z

namespace Word

variable {M}

/-- The empty word. -/
def nil (x : List B) : M.Word x x :=
  .stop rfl

/-- A word preceded by a letter. -/
def cons (l : List B) {a c : List B} (f : M.tensorList a ⟶ M.tensorList c) (r : List B)
    {z : List B} (p : M.Word (l ++ c ++ r) z) : M.Word (l ++ a ++ r) z :=
  .step l f r rfl p

/-- The 1-morphism of a word. -/
noncomputable def eval {x z : List B} (p : M.Word x z) : M.tensorList x ⟶ M.tensorList z :=
  Word.rec (motive := fun x z _ => M.tensorList x ⟶ M.tensorList z)
    (fun h => eqToHom (congrArg M.tensorList h))
    (fun l _ _ f r h _ _ e =>
      (homCast (congrArg M.tensorList h.symm) rfl).obj ((M.tensorBetween l r).obj f ≫ e)) p

/-- The word of one letter. -/
def single (l : List B) {a c : List B} (f : M.tensorList a ⟶ M.tensorList c) (r : List B) :
    M.Word (l ++ a ++ r) (l ++ c ++ r) :=
  cons l f r (nil _)

/-- A word along equalities of lists. -/
abbrev cast {x x' z z' : List B} (hx : x = x') (hz : z = z') (p : M.Word x z) : M.Word x' z' :=
  hx ▸ hz ▸ p

/-- Concatenation of words. -/
noncomputable abbrev append {x y : List B} (p : M.Word x y) {z : List B} (q : M.Word y z) :
    M.Word x z :=
  Word.rec (motive := fun x y _ => M.Word y z → M.Word x z)
    (fun h q => q.cast h.symm rfl) (fun l _ _ f r h _ _ e q => .step l f r h (e q)) p q

omit [Bicategory.{w, v} B] [Bicategory.Strict B] in
/-- The lists around a letter, tensored once more. -/
theorem append_sandwich (l' l a r r' : List B) :
    (l' ++ l) ++ a ++ (r ++ r') = l' ++ (l ++ a ++ r) ++ r' := by
  simp only [List.append_assoc]

/-- Tensoring a word with lists on both sides, along equalities of lists. -/
noncomputable abbrev tensTo (l' r' : List B) {x z : List B} (p : M.Word x z) {x' z' : List B}
    (hx : x' = l' ++ x ++ r') (hz : l' ++ z ++ r' = z') : M.Word x' z' :=
  Word.rec (motive := fun x z _ => ∀ x' z' : List B,
      x' = l' ++ x ++ r' → l' ++ z ++ r' = z' → M.Word x' z')
    (fun h _ _ hx hz => .stop (hx.trans ((congrArg (l' ++ · ++ r') h).trans hz)))
    (fun l a c f r h _ _ e _ _ hx hz => .step (l' ++ l) f (r ++ r')
      (hx.trans ((congrArg (l' ++ · ++ r') h).trans (append_sandwich l' l a r r').symm))
      (e _ _ (append_sandwich l' l c r r') hz)) p x' z' hx hz

/-- Tensoring a word with lists on both sides. -/
noncomputable abbrev tens (l' r' : List B) {x z : List B} (p : M.Word x z) :
    M.Word (l' ++ x ++ r') (l' ++ z ++ r') :=
  tensTo l' r' p rfl rfl

/-- Tensoring along equalities of lists is tensoring, transported. -/
theorem tensTo_eq (l' r' : List B) {x z x' z' : List B} (p : M.Word x z)
    (hx : x' = l' ++ x ++ r') (hz : l' ++ z ++ r' = z') :
    p.tensTo l' r' hx hz = (p.tens l' r').cast hx.symm hz := by
  subst hx hz
  rfl

/-- A transported word has the same 1-morphism. -/
theorem eval_cast {x x' z z' : List B} (hx : x = x') (hz : z = z') (p : M.Word x z) :
    HEq (p.cast hx hz).eval p.eval := by
  subst hx hz
  rfl

/-- The empty word is an identity. -/
theorem eval_nil (x : List B) : (Word.nil (M := M) x).eval = 𝟙 _ :=
  rfl

/-- The 1-morphism of a word of one letter. -/
theorem eval_single (l : List B) {a c : List B} (f : M.tensorList a ⟶ M.tensorList c)
    (r : List B) : (single l f r).eval = (M.tensorBetween l r).obj f :=
  Strict.comp_id _

/-- The 1-morphism of a concatenation is the composite. -/
theorem eval_append {x y : List B} (p : M.Word x y) {z : List B} (q : M.Word y z) :
    (p.append q).eval = p.eval ≫ q.eval := by
  induction p with
  | stop h => subst h; exact (Strict.id_comp _).symm
  | step l f r h p ih =>
    subst h
    exact (congrArg (_ ≫ ·) (ih q)).trans (Strict.assoc _ _ _).symm

/-- Concatenation is associative. -/
theorem append_assoc {x y : List B} (p : M.Word x y) {z t : List B} (q : M.Word y z)
    (s : M.Word z t) : (p.append q).append s = p.append (q.append s) := by
  induction p with
  | stop h => subst h; rfl
  | step l f r h p ih => exact congrArg (step l f r h) (ih q)

/-- The empty word is a right unit. -/
theorem append_nil {x y : List B} (p : M.Word x y) : p.append (.nil y) = p := by
  induction p with
  | stop h => subst h; rfl
  | step l f r h p ih => exact congrArg (step l f r h) ih

/-- Tensoring twice with lists on both sides is tensoring with the concatenations. -/
theorem tensorBetween_tensorBetween_obj (l' r' l r : List B) {a c : List B}
    (f : M.tensorList a ⟶ M.tensorList c) :
    HEq ((M.tensorBetween l' r').obj ((M.tensorBetween l r).obj f))
      ((M.tensorBetween (l' ++ l) (r ++ r')).obj f) := by
  refine (M.tensorBetween_obj l' r' _).trans ?_
  refine HEq.trans ?_ (M.tensorBetween_obj (l' ++ l) (r ++ r') f).symm
  -- the inner functor replaced by its value
  refine (M.tensorLeft_obj_congr rfl
    (congrArg (M.tensorObj · _) (M.tensorList_append₃ l a r).symm)
    (congrArg (M.tensorObj · _) (M.tensorList_append₃ l c r).symm)
    (M.tensorRight_obj_congr rfl (M.tensorList_append₃ l a r).symm
      (M.tensorList_append₃ l c r).symm (M.tensorBetween_obj l r f))).trans ?_
  -- the inner left product moved out
  refine (M.tensorLeft_obj_congr rfl (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _)
    (M.tensorLeft_tensorRight_obj (M.tensorList l) (M.tensorList r') _).symm).trans ?_
  refine (M.tensorLeft_obj_congr rfl (congrArg _ (M.tensorObj_assoc _ _ _))
    (congrArg _ (M.tensorObj_assoc _ _ _)) (M.tensorLeft_obj_congr rfl
      (M.tensorObj_assoc _ _ _) (M.tensorObj_assoc _ _ _)
      (M.tensorRight_tensorRight_obj (M.tensorList r) (M.tensorList r') f))).trans ?_
  refine (M.tensorLeft_tensorLeft_obj _ _ _).trans ?_
  exact M.tensorLeft_obj_congr (M.tensorList_append l' l).symm
    (congrArg _ (M.tensorList_append r r').symm) (congrArg _ (M.tensorList_append r r').symm)
    (M.tensorRight_obj_congr (M.tensorList_append r r').symm rfl rfl HEq.rfl)

/-- The 1-morphism of a tensored word is the tensored 1-morphism. -/
theorem eval_tens (l' r' : List B) {x z : List B} (p : M.Word x z) :
    (p.tens l' r').eval = (M.tensorBetween l' r').obj p.eval := by
  induction p with
  | stop h => subst h; exact (M.tensorBetween_id l' r' _).symm
  | step l f r h p ih =>
    subst h
    refine eq_of_heq ((homCast_obj _ _ _).trans ?_)
    refine HEq.trans ?_ (heq_of_eq (M.tensorBetween_comp l' r' _ _).symm)
    refine comp_heq_comp (congrArg _ (append_sandwich l' l _ r r'))
      (congrArg _ (append_sandwich l' l _ r r')) rfl
      (tensorBetween_tensorBetween_obj l' r' l r f).symm ?_
    exact (heq_of_eq (congrArg eval (tensTo_eq l' r' p _ _))).trans
      ((eval_cast _ _ _).trans (heq_of_eq ih))

/-- Tensoring with lists preserves concatenation. -/
theorem tens_append (l' r' : List B) {x y : List B} (p : M.Word x y) {z : List B}
    (q : M.Word y z) : (p.append q).tens l' r' = (p.tens l' r').append (q.tens l' r') := by
  have key : ∀ {x y : List B} (p : M.Word x y) {z : List B} (q : M.Word y z) {x' z' : List B}
      (hx : x' = l' ++ x ++ r') (hz : l' ++ z ++ r' = z'),
      (p.append q).tensTo l' r' hx hz =
        (p.tensTo l' r' hx rfl).append (q.tensTo l' r' rfl hz) := by
    intro x y p
    induction p with
    | stop h => intro _ q _ _ hx hz; subst h hx; rfl
    | step l f r h p ih => intro _ q _ _ hx hz; exact congrArg (step _ _ _ _) (ih q _ hz)
  exact key p q rfl rfl

end Word

end CategoryTheory.Bicategory.SemistrictMonoidal

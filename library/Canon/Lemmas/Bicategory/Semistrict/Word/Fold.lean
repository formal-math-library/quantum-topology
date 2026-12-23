import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.Semistrict.Word.Slide

/-!
# Folds, cusps and mates as words

The folds of a pivotal structure are letters, the two snakes and the two mates of a 1-morphism
are words, and the cusps and the mates of 2-morphisms are cells between these words.  The
1-morphisms of these words are the ones in the definition of a pivotal structure.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.Word.letter`: the word of one 1-morphism.
* `Pivotal.evWord`, `coevWord`, `evDualWord`, `coevDualWord`: the four folds.
* `Pivotal.snakeWord`, `dualSnakeWord`, `rightMateWord`, `leftMateWord`: snakes and mates.
* `Pivotal.cuspCCell`, `cuspDCell`: the cusps as isomorphisms of cells.
-/

noncomputable section

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

/-- Moving the source of a 1-morphism along an equality does nothing to it. -/
theorem eqToHom_comp_hom_heq {a a' b : B} (h : a = a') (f : a' ⟶ b) :
    HEq (eqToHom h ≫ f) f := by
  subst h
  exact heq_of_eq (Strict.id_comp f)

/-- Moving the target of a 1-morphism along an equality does nothing to it. -/
theorem hom_comp_eqToHom_heq {a b b' : B} (f : a ⟶ b) (h : b = b') :
    HEq (f ≫ eqToHom h) f := by
  subst h
  exact heq_of_eq (Strict.comp_id f)

namespace Word

/-- The word of one 1-morphism. -/
abbrev letter {a c : List B} (f : M.tensorList a ⟶ M.tensorList c) :
    M.Word ([] ++ a ++ []) ([] ++ c ++ []) :=
  single [] f []

/-- The 1-morphism of the word of one 1-morphism. -/
theorem eval_letter {a c : List B} (f : M.tensorList a ⟶ M.tensorList c) :
    HEq (letter f).eval f :=
  (heq_of_eq (eval_single [] f [])).trans (M.tensorBetween_nil_obj f)

/-- The word of one 1-morphism between objects. -/
abbrev letter₁ {A X : B} (f : A ⟶ X) : M.Word [A] [X] :=
  single [] (a := [A]) (c := [X]) f []

/-- A 2-morphism as a cell between letters. -/
def letterCell {a c : List B} {f g : M.tensorList a ⟶ M.tensorList c} (α : f ⟶ g) :
    Cell (letter f) (letter g) :=
  eqToHom (eval_single [] f []) ≫ (M.tensorBetween [] []).map α ≫
    eqToHom (eval_single [] g []).symm

/-- The 2-morphism of a cell between letters. -/
theorem letterCell_heq {a c : List B} {f g : M.tensorList a ⟶ M.tensorList c} (α : f ⟶ g) :
    HEq (letterCell α) α :=
  (eqToHom_conj_cell_heq _ _ _).trans (M.tensorBetween_nil_map α)

end Word

namespace Pivotal

open Word

variable {P : M.PlanarPivotal} (V : Pivotal P)

/-- The fold `e_A` as a word. -/
abbrev evWord (A : B) : M.Word [A, V.dualObj A] [] :=
  letter (a := [A, V.dualObj A]) (c := []) (V.ev A)

/-- The fold `i_A` as a word. -/
abbrev coevWord (A : B) : M.Word [] [V.dualObj A, A] :=
  letter (a := []) (c := [V.dualObj A, A]) (V.coev A)

/-- The fold of the dual object at the front, as a word. -/
abbrev evDualWord (A : B) : M.Word [V.dualObj A, A] [] :=
  letter (a := [V.dualObj A, A]) (c := []) (V.evDual A)

/-- The fold `i_{A#}`, as a word along `A## = A`. -/
abbrev coevDualWord (A : B) : M.Word [] [A, V.dualObj A] :=
  letter (a := []) (c := [A, V.dualObj A])
    (V.coev (V.dualObj A) ≫
      eqToHom (congrArg (fun Z => M.tensorObj Z (V.dualObj A)) (V.dualObj_dualObj A)))

/-- The bend `e_X ∘ (f ⊠ X#)` as a word. -/
abbrev bendWord {A X : B} (f : A ⟶ X) : M.Word [A, V.dualObj X] [] :=
  ((letter₁ f).tensR [V.dualObj X]).append (V.evWord X)

/-- The snake of an object, as a word. -/
abbrev snakeWord (A : B) : M.Word [A] [A] :=
  ((V.coevWord A).tensL [A]).append ((V.evWord A).tensR [A])

/-- The snake of the dual object, as a word. -/
abbrev dualSnakeWord (A : B) : M.Word [V.dualObj A] [V.dualObj A] :=
  ((V.coevWord A).tensR [V.dualObj A]).append ((V.evWord A).tensL [V.dualObj A])

/-- The right mate `f#` of a 1-morphism, as a word. -/
abbrev rightMateWord {A X : B} (f : A ⟶ X) : M.Word [V.dualObj X] [V.dualObj A] :=
  ((V.coevWord A).tensR [V.dualObj X]).append ((V.bendWord f).tensL [V.dualObj A])

/-- The left mate `#f` of a 1-morphism, as a word. -/
abbrev leftMateWord {A X : B} (f : A ⟶ X) : M.Word [V.dualObj X] [V.dualObj A] :=
  ((V.coevDualWord A).tensL [V.dualObj X]).append
    (((letter₁ f).tens [V.dualObj X] [V.dualObj A]).append
      ((V.evDualWord X).tensR [V.dualObj A]))

/-- The snake word has the snake as its 1-morphism. -/
theorem eval_snakeWord (A : B) :
    (V.snakeWord A).eval = snake M V.dualObj V.coev V.ev A := by
  refine eq_of_heq ((heq_of_eq (eval_append _ _)).trans ?_)
  refine (comp_heq_comp (M.tensorObj_unit_right A).symm
    (M.tensorObj_assoc A (V.dualObj A) A).symm (M.tensorObj_unit_left A).symm
    ((eval_tensL_heq [A] (V.coevWord A)).trans (M.tensorLeft_obj_congr rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj A, A]) (V.coev A)))
      |>.trans (hom_comp_eqToHom_heq _ (M.tensorObj_assoc A (V.dualObj A) A).symm).symm)
    ((eval_tensR_heq (V.evWord A) [A]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := [A, V.dualObj A]) (c := []) (V.ev A))))).trans ?_
  refine ((eqToHom_comp_hom_heq (M.tensorObj_unit_right A).symm _).trans ?_).symm
  rw [← Strict.assoc, ← Strict.assoc]
  exact hom_comp_eqToHom_heq _ _

/-- The dual snake word has the dual snake as its 1-morphism. -/
theorem eval_dualSnakeWord (A : B) :
    (V.dualSnakeWord A).eval = dualSnake M V.dualObj V.coev V.ev A := by
  refine eq_of_heq ((heq_of_eq (eval_append _ _)).trans ?_)
  refine (comp_heq_comp (M.tensorObj_unit_left (V.dualObj A)).symm
    (M.tensorObj_assoc (V.dualObj A) A (V.dualObj A)).symm
    (M.tensorObj_unit_right (V.dualObj A)).symm
    ((eval_tensR_heq (V.coevWord A) [V.dualObj A]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj A, A]) (V.coev A))))
    (((eval_tensL_heq [V.dualObj A] (V.evWord A)).trans (M.tensorLeft_obj_congr rfl rfl rfl
      (eval_letter (a := [A, V.dualObj A]) (c := []) (V.ev A))))
      |>.trans (eqToHom_comp_hom_heq
        (M.tensorObj_assoc (V.dualObj A) A (V.dualObj A)) _).symm)).trans ?_
  refine ((eqToHom_comp_hom_heq (M.tensorObj_unit_left (V.dualObj A)).symm _).trans ?_).symm
  rw [← Strict.assoc (eqToHom _) ((M.tensorLeft (V.dualObj A)).obj (V.ev A)), ← Strict.assoc]
  exact hom_comp_eqToHom_heq _ _

/-- The bend word has the bend as its 1-morphism. -/
theorem eval_bendWord {A X : B} (f : A ⟶ X) :
    (V.bendWord f).eval = (M.tensorRight (V.dualObj X)).obj f ≫ V.ev X :=
  (eval_append _ _).trans (eq_of_heq (comp_heq_comp rfl rfl rfl
    ((eval_tensR_heq (letter₁ f) [V.dualObj X]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := [A]) (c := [X]) f)))
    (eval_letter (a := [X, V.dualObj X]) (c := []) (V.ev X))))

/-- The word of the right mate has the right mate as its 1-morphism. -/
theorem eval_rightMateWord {A X : B} (f : A ⟶ X) :
    (V.rightMateWord f).eval = rightMate M V.dualObj V.coev V.ev f := by
  refine eq_of_heq ((heq_of_eq (eval_append _ _)).trans ?_)
  refine (comp_heq_comp (M.tensorObj_unit_left (V.dualObj X)).symm
    (M.tensorObj_assoc (V.dualObj A) A (V.dualObj X)).symm
    (M.tensorObj_unit_right (V.dualObj A)).symm
    ((eval_tensR_heq (V.coevWord A) [V.dualObj X]).trans (M.tensorRight_obj_congr rfl rfl rfl
      (eval_letter (a := []) (c := [V.dualObj A, A]) (V.coev A))))
    (((eval_tensL_heq [V.dualObj A] (V.bendWord f)).trans
      ((M.tensorLeft_obj_congr rfl rfl rfl (heq_of_eq (V.eval_bendWord f))).trans
        (heq_of_eq (M.tensorLeft_comp _ _ _))))
      |>.trans (eqToHom_comp_hom_heq
        (M.tensorObj_assoc (V.dualObj A) A (V.dualObj X)) _).symm)).trans ?_
  refine ((eqToHom_comp_hom_heq (M.tensorObj_unit_left (V.dualObj X)).symm _).trans ?_).symm
  simp only [← Strict.assoc]
  refine (hom_comp_eqToHom_heq (B := B) _ _).trans ?_
  simp only [Strict.assoc]
  exact HEq.rfl

/-- The word of the left mate has the left mate as its 1-morphism. -/
theorem eval_leftMateWord {A X : B} (f : A ⟶ X) :
    (V.leftMateWord f).eval = leftMate M V.dualObj V.coev V.ev V.dualObj_dualObj f := by
  refine eq_of_heq ((heq_of_eq ((eval_append _ _).trans
    (congrArg _ (eval_append _ _)))).trans ?_)
  refine HEq.trans ?_ (eqToHom_comp_hom_heq (M.tensorObj_unit_right (V.dualObj X)).symm _).symm
  simp only [← Strict.assoc]
  refine HEq.trans ?_ (hom_comp_eqToHom_heq _ (M.tensorObj_unit_left (V.dualObj A))).symm
  refine comp_heq_comp (M.tensorObj_unit_right (V.dualObj X)).symm
    (M.tensorObj_assoc (V.dualObj X) X (V.dualObj A)).symm
    (M.tensorObj_unit_left (V.dualObj A)).symm ?_ ?_
  · refine HEq.trans ?_ (hom_comp_eqToHom_heq _ _).symm
    refine comp_heq_comp (M.tensorObj_unit_right (V.dualObj X)).symm rfl rfl ?_ ?_
    · exact (eval_tensL_heq [V.dualObj X] (V.coevDualWord A)).trans
        (M.tensorLeft_obj_congr rfl rfl rfl (eval_letter (a := []) (c := [A, V.dualObj A]) _))
    · refine (heq_of_eq (eval_tens _ _ _)).trans ((M.tensorBetween_obj _ _ _).trans ?_)
      exact M.tensorLeft_obj_congr rfl rfl rfl
        (M.tensorRight_obj_congr rfl rfl rfl (eval_letter (a := [A]) (c := [X]) f))
  · exact (eval_tensR_heq (V.evDualWord X) [V.dualObj A]).trans
      (M.tensorRight_obj_congr rfl rfl rfl (eval_letter (a := [V.dualObj X, X]) (c := []) _))

/-- The cusp `C_A` as an isomorphism of cells. -/
def cuspCCell (A : B) : (V.snakeWord A).eval ≅ (Word.nil (M := M) [A]).eval :=
  eqToIso (V.eval_snakeWord A) ≪≫ V.cuspC A

/-- The cusp `D_A` as an isomorphism of cells. -/
def cuspDCell (A : B) : (Word.nil (M := M) [V.dualObj A]).eval ≅ (V.dualSnakeWord A).eval :=
  V.cuspD A ≪≫ eqToIso (V.eval_dualSnakeWord A).symm

/-- The 2-morphism of the cusp cell is the cusp. -/
theorem cuspCCell_heq (A : B) : HEq (V.cuspCCell A).hom (V.cuspC A).hom :=
  eqToHom_comp_cell_heq (V.eval_snakeWord A) _

/-- The 2-morphism of the inverse cusp cell is the inverse cusp. -/
theorem cuspCCell_inv_heq (A : B) : HEq (V.cuspCCell A).inv (V.cuspC A).inv :=
  comp_eqToHom_cell_heq _ (V.eval_snakeWord A).symm

/-- The 2-morphism of the dual cusp cell is the dual cusp. -/
theorem cuspDCell_heq (A : B) : HEq (V.cuspDCell A).hom (V.cuspD A).hom :=
  comp_eqToHom_cell_heq _ (V.eval_dualSnakeWord A).symm

end Pivotal

end CategoryTheory.Bicategory.SemistrictMonoidal

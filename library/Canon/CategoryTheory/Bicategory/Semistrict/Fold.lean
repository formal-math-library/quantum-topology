import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal

/-!
# Folds and mates in a semistrict monoidal 2-category

For a semistrict monoidal 2-category with a dual object `d A` of every object `A` and fold
1-morphisms `i_A : I ⟶ d A ⊠ A` and `e_A : A ⊠ d A ⟶ I`, this file defines the composites
that enter the definition of a pivotal structure: the two snake 1-morphisms and the right and
the left mate of a 1-morphism.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.snake`, `dualSnake`: the composites
  `(e_A ⊠ A) ∘ (A ⊠ i_A)` and `(A# ⊠ e_A) ∘ (i_A ⊠ A#)`.
* `CategoryTheory.Bicategory.SemistrictMonoidal.rightMate`, `rightMateMap`, `leftMate`: the
  mates `f#` and `#f` of a 1-morphism, and the right mate of a 2-morphism.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Folds

variable (M : SemistrictMonoidal B) (d : B → B)
  (i : ∀ A : B, M.tensorUnit ⟶ M.tensorObj (d A) A)
  (e : ∀ A : B, M.tensorObj A (d A) ⟶ M.tensorUnit)

/-- The 1-morphism `(e_A ⊠ A) ∘ (A ⊠ i_A)` from `A` to `A`, for dual objects `d A` with folds
`i_A : I ⟶ d A ⊠ A` and `e_A : A ⊠ d A ⟶ I`. -/
def snake (A : B) : A ⟶ A :=
  eqToHom (M.tensorObj_unit_right A).symm ≫ (M.tensorLeft A).obj (i A) ≫
    eqToHom (M.tensorObj_assoc A (d A) A).symm ≫ (M.tensorRight A).obj (e A) ≫
    eqToHom (M.tensorObj_unit_left A)

/-- The 1-morphism `(A# ⊠ e_A) ∘ (i_A ⊠ A#)` from `A# = d A` to itself. -/
def dualSnake (A : B) : d A ⟶ d A :=
  eqToHom (M.tensorObj_unit_left (d A)).symm ≫ (M.tensorRight (d A)).obj (i A) ≫
    eqToHom (M.tensorObj_assoc (d A) A (d A)) ≫ (M.tensorLeft (d A)).obj (e A) ≫
    eqToHom (M.tensorObj_unit_right (d A))

/-- The right mate `f# = (A# ⊠ e_X) ∘ (A# ⊠ f ⊠ X#) ∘ (i_A ⊠ X#)` of a 1-morphism
`f : A ⟶ X`. -/
def rightMate {A X : B} (f : A ⟶ X) : d X ⟶ d A :=
  eqToHom (M.tensorObj_unit_left (d X)).symm ≫ (M.tensorRight (d X)).obj (i A) ≫
    eqToHom (M.tensorObj_assoc (d A) A (d X)) ≫
    (M.tensorLeft (d A)).obj ((M.tensorRight (d X)).obj f) ≫
    (M.tensorLeft (d A)).obj (e X) ≫ eqToHom (M.tensorObj_unit_right (d A))

/-- The right mate `α# = (A# ⊠ e_X) ∘ (A# ⊠ α ⊠ X#) ∘ (i_A ⊠ X#)` of a 2-morphism `α`. -/
def rightMateMap {A X : B} {g h : A ⟶ X} (α : g ⟶ h) :
    rightMate M d i e g ⟶ rightMate M d i e h :=
  eqToHom (M.tensorObj_unit_left (d X)).symm ◁ ((M.tensorRight (d X)).obj (i A) ◁
    (eqToHom (M.tensorObj_assoc (d A) A (d X)) ◁
      ((M.tensorLeft (d A)).map ((M.tensorRight (d X)).map α) ▷
        ((M.tensorLeft (d A)).obj (e X) ≫ eqToHom (M.tensorObj_unit_right (d A))))))

variable (dd : ∀ A : B, d (d A) = A)

/-- The left mate `#f = (e_{X#} ⊠ A#) ∘ (X# ⊠ f ⊠ A#) ∘ (X# ⊠ i_{A#})` of a 1-morphism
`f : A ⟶ X`, where `A## = A` and `X## = X`. -/
def leftMate {A X : B} (f : A ⟶ X) : d X ⟶ d A :=
  eqToHom (M.tensorObj_unit_right (d X)).symm ≫
    (M.tensorLeft (d X)).obj
      (i (d A) ≫ eqToHom (congrArg (fun Z => M.tensorObj Z (d A)) (dd A))) ≫
    (M.tensorLeft (d X)).obj ((M.tensorRight (d A)).obj f) ≫
    eqToHom (M.tensorObj_assoc (d X) X (d A)).symm ≫
    (M.tensorRight (d A)).obj (eqToHom (congrArg (M.tensorObj (d X)) (dd X).symm) ≫ e (d X)) ≫
    eqToHom (M.tensorObj_unit_left (d A))

end Folds

end CategoryTheory.Bicategory.SemistrictMonoidal

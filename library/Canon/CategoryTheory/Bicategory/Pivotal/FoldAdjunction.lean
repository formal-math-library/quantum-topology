/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Pivotal.SphericalTrace

/-!
# Crotch, saddle, birth and death of a circle in a pivotal 2-category

In a pivotal 2-category the fold `e_A : A □ A# ⟶ I` of an object `A` and the fold
`i_{A#} : I ⟶ A □ A#` of its dual are adjoint on both sides: the chosen adjoint of `e_A` is
`i_{A#}` and the chosen adjoint of `i_{A#}` is `e_A`. The units and counits of these two
adjunctions are the four 2-morphisms from which the surface pictures of the graphical calculus are
built: the crotch, the saddle, the birth of a circle and the death of a circle.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalPivotal.unfoldDual V A`: the fold `i_{A#} : I ⟶ A □ A#`.
* `CategoryTheory.Bicategory.MonoidalPivotal.foldCells V A`: the crotch `ε_{i_{A#}}`, the saddle
  `η_{e_A}`, the birth of a circle `η_{i_{A#}}` and the death of a circle `ε_{e_A}`, in this order.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalPivotal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : MonoidalBicategory B}
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
  (V : MonoidalPivotal B M hG) (A : B)

/-- The fold `i_{A#} : I ⟶ A □ A#` of the dual of an object `A` of a pivotal 2-category: the
coevaluation of the chosen dual pair of `A#`, whose right object `A##` is `A` and whose left
object is `A#`. -/
def unfoldDual : M.tensorUnit.unit ⟶ M.tensorObj A (V.pair A).right :=
  (V.pair (V.pair A).right).coev ≫
    eqToHom (congrArg₂ M.tensorObj (V.pair_right_right A) (V.pair_left (V.pair A).right))

/-- The chosen adjoint of the fold `e_A` is the fold `i_{A#}` of the dual object. -/
theorem dual_fold : V.dual (V.fold A) = V.unfoldDual A := by
  rw [fold, V.dual_comp, V.dual_ev, PivotalTwist.dual_eqToHom, unfoldDual, Category.assoc,
    eqToHom_trans]

/-- The chosen adjoint of the fold `i_{A#}` of the dual object is the fold `e_A`. -/
theorem dual_unfoldDual : V.dual (V.unfoldDual A) = V.fold A := by
  rw [← V.dual_fold A, V.dual_dual]

namespace foldCells

/-- The crotch of an object `A` of a pivotal 2-category: the counit `ε_{i_{A#}}` of the chosen
adjunction of the fold `i_{A#} : I ⟶ A □ A#`, whose chosen adjoint is the fold `e_A`. It is a
2-morphism from `i_{A#} ∘ e_A` to the identity 1-morphism of `A □ A#`. -/
def crotch : V.fold A ≫ V.unfoldDual A ⟶ 𝟙 (M.tensorObj A (V.pair A).right) :=
  eqToHom (congrArg (· ≫ V.unfoldDual A) (V.dual_unfoldDual A).symm) ≫
    (V.adj (V.unfoldDual A)).counit

/-- The saddle of an object `A` of a pivotal 2-category: the unit `η_{e_A}` of the chosen
adjunction of the fold `e_A : A □ A# ⟶ I`, whose chosen adjoint is the fold `i_{A#}`. It is a
2-morphism from the identity 1-morphism of `A □ A#` to `i_{A#} ∘ e_A`. -/
def saddle : 𝟙 (M.tensorObj A (V.pair A).right) ⟶ V.fold A ≫ V.unfoldDual A :=
  (V.adj (V.fold A)).unit ≫ eqToHom (congrArg (V.fold A ≫ ·) (V.dual_fold A))

/-- The birth of a circle at an object `A` of a pivotal 2-category: the unit `η_{i_{A#}}` of the
chosen adjunction of the fold `i_{A#} : I ⟶ A □ A#`, whose chosen adjoint is the fold `e_A`. It is
a 2-morphism from the identity 1-morphism of the unit object `I` to `e_A ∘ i_{A#}`. -/
def birth : 𝟙 M.tensorUnit.unit ⟶ V.unfoldDual A ≫ V.fold A :=
  (V.adj (V.unfoldDual A)).unit ≫ eqToHom (congrArg (V.unfoldDual A ≫ ·) (V.dual_unfoldDual A))

/-- The death of a circle at an object `A` of a pivotal 2-category: the counit `ε_{e_A}` of the
chosen adjunction of the fold `e_A : A □ A# ⟶ I`, whose chosen adjoint is the fold `i_{A#}`. It is
a 2-morphism from `e_A ∘ i_{A#}` to the identity 1-morphism of the unit object `I`. -/
def death : V.unfoldDual A ≫ V.fold A ⟶ 𝟙 M.tensorUnit.unit :=
  eqToHom (congrArg (· ≫ V.fold A) (V.dual_fold A).symm) ≫ (V.adj (V.fold A)).counit

end foldCells

/-- The crotch, the saddle, the birth of a circle and the death of a circle at an object `A` of a
pivotal 2-category: the units and the counits of the two-sided adjunction between the fold
`e_A : A □ A# ⟶ I` and the fold `i_{A#} : I ⟶ A □ A#` of the dual object, each the chosen adjoint
of the other. The first pair holds the crotch `ε_{i_{A#}} : i_{A#} ∘ e_A ⇒ 1` and the saddle
`η_{e_A} : 1 ⇒ i_{A#} ∘ e_A`, 2-morphisms between endomorphisms of `A □ A#`; the second pair holds
the birth of a circle `η_{i_{A#}} : 1 ⇒ e_A ∘ i_{A#}` and the death of a circle
`ε_{e_A} : e_A ∘ i_{A#} ⇒ 1`, 2-morphisms between endomorphisms of the unit object `I`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.51
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50 -/
def foldCells :
    ((V.fold A ≫ V.unfoldDual A ⟶ 𝟙 (M.tensorObj A (V.pair A).right)) ×
        (𝟙 (M.tensorObj A (V.pair A).right) ⟶ V.fold A ≫ V.unfoldDual A)) ×
      ((𝟙 M.tensorUnit.unit ⟶ V.unfoldDual A ≫ V.fold A) ×
        (V.unfoldDual A ≫ V.fold A ⟶ 𝟙 M.tensorUnit.unit)) :=
  ((foldCells.crotch V A, foldCells.saddle V A), (foldCells.birth V A, foldCells.death V A))

end CategoryTheory.Bicategory.MonoidalPivotal

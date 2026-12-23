import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.EndMonoidal
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.HigherFusion.FusionTwo.LinearModule
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Morita equivalence of fusion 2-categories

A fusion 2-category `C` is Morita equivalent to a linear monoidal 2-category `D` when `C` acts on
a nonzero indecomposable finite semisimple 2-category `M` in such a way that `D` is monoidally
equivalent to the monoidally opposite of the 2-category `End_C(M)` of module 2-endofunctors of
`M`, its dual with respect to `M`.  The ground field is algebraically closed of characteristic
zero, as in the theory of fusion 2-categories.

## Main definitions

* `HigherFusion.AreMoritaEquivalent k MC MD`: Morita equivalence of fusion 2-categories.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k]
  {C : Type u₁} [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)]

/-- Over an algebraically closed field `k` of characteristic zero, a fusion 2-category, given by a
monoidal structure `MC` on `C`, is **Morita equivalent** to one given by `MD` on `D` when `C` acts linearly on a finite semisimple 2-category `M`,
indecomposably and so with `M` nonzero, such that `D` is monoidally equivalent to the dual
`End_C(M)ᵐᵒᵖ`.

See more: standard notion (Décoppet, The Morita theory of fusion 2-categories, §5: Morita equivalence of fusion 2-categories through duals)
Convention: composition in diagrammatic order is already the monoidal opposite; `M` may be as large as all cells of `C`, enough for fusion `C`; over such a field such a `D` is fusion (Décoppet), so this is Morita equivalence by invertible bimodules. -/
def AreMoritaEquivalent [IsAlgClosed k] [CharZero k] (MC : MonoidalBicategory C) (MD : MonoidalBicategory D) : Prop :=
  IsFusionTwoCategory k MC ∧
    ∃ (M : Type (max u₁ v₁ w₁)) (_ : Bicategory.{w₁, max v₁ w₁} M)
      (_ : ∀ a b : M, Preadditive (a ⟶ b))
      (_ : ∀ a b : M, Linear k (a ⟶ b)) (_ : LocallyLinear k M) (A : ModuleTwoCategory MC M)
      (_ : A.IsLinear k),
      IsFiniteSemisimpleTwoCategory M k ∧ A.IsIndecomposable ∧
        AreMonoidallyEquivalent k MD (LinearModuleEnd.monoidal k A)

end HigherFusion

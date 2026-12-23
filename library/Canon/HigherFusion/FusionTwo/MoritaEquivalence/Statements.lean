import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.IsSuspension
import Canon.HigherFusion.FusionTwo.MoritaEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Statement: Morita reduction of fusion 2-categories to suspensions
-/

universe w w₁ v₁ u₁

open CategoryTheory MonoidalCategory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- Every fusion 2-category `C` over an algebraically closed field `k` of characteristic zero is
Morita equivalent to a suspension: there are a braided fusion category `B` over `k` and a fusion
2-category that is the suspension `ΣB` and is Morita equivalent to `C`.

Catalogue: qt-thm-w-morita-reduction-of-fusion-2-categories-to-conne
First proved or stated (we believe): Décoppet (2022), Drinfeld centers and Morita equivalence classes of fusion 2-categories.
See more: douglas-reutter-fusion-2-categories-4-manifolds p.44
Convention: `B` lives in the universe of `k`; `ΣB` is taken up to monoidal equivalence, and Morita equivalence is invariant under these; the side on which `B` acts only reverses its braiding, and `B` is quantified. -/
theorem exists_areMoritaEquivalent_suspension [IsAlgClosed k] [CharZero k]
    (MC : MonoidalBicategory C) (hC : IsFusionTwoCategory k MC) :
    ∃ (B : Type w) (_ : Category.{w} B) (_ : Preadditive B) (_ : Linear k B)
      (_ : MonoidalCategory B) (_ : MonoidalPreadditive B) (_ : MonoidalLinear k B)
      (_ : BraidedCategory B) (_ : TensorCat.IsFusion k B)
      (D : Type (w + 1)) (_ : Bicategory.{w, w} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear k (a ⟶ b)) (MD : MonoidalBicategory D),
      IsSuspension k B MD ∧ IsFusionTwoCategory k MD ∧ AreMoritaEquivalent k MC MD := sorry

end HigherFusion

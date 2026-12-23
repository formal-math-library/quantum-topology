/-
Morita reduction of fusion 2-categories to suspensions: proof.
-/
import Canon.HigherFusion.FusionTwo.MoritaEquivalence.Statements
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Assembly
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedDual

/-!
# Morita reduction of fusion 2-categories to suspensions: proof

A fusion 2-category `C` acts on the module of a largest connected étale algebra of the
endomorphisms of its unit; the simple endofunctors of that module are invertible, a finite group
acts through all of them, and the module of equivariant objects has connected dual, which is a
suspension.
-/

universe w w₁ v₁ u₁

open CategoryTheory MonoidalCategory Bicategory Limits

noncomputable section

namespace HigherFusion

open Reduction

/-- **Every fusion 2-category is Morita equivalent to the suspension of a braided fusion
category** (Décoppet's Morita reduction).

Route: Décoppet's reduction carried out on the side of module 2-categories. The largest connected
étale algebra of the endomorphisms of the unit and its module are `exists_maximal_algModule`; the
free retraction of that module with its biadjunction is `exists_freeRetraction_alg`; the dual is
fusion by `FreeRetraction.isFusionTwoCategory_linearEnd` with
`FreeRetraction.exists_dualPairs_linearEnd`; Johnson-Freyd–Yu's theorem that the simple objects of
the resulting dual are invertible is `exists_inverse_dual_algModule`; a finite group acting
coherently through all of them, the obstruction class killed on a finite cover, is
`exists_moduleMergeData`; the module of equivariant objects with fusion dual is
`ModuleMergeData.isFusionTwoCategory_dual_equivariant`, and its dual is connected by
`ModuleMergeData.exists_hom_equivariant`, all put together in `exists_connected_dual`; the
one-component case is `exists_areMonoidallyEquivalent_products` and the suspension
`exists_suspension_data`, put together in `exists_suspension_of_connected_dual`. Departures:
Décoppet applies Deligne's theorem to the symmetric centre of these endomorphisms and splits off an
invertible fusion 2-category, for a super-Tannakian centre by the minimal non-degenerate extensions
of Johnson-Freyd and Reutter. A largest algebra needs none of these: the endomorphisms of the unit
of the dual are completely anisotropic (`isCompletelyAnisotropic_algModule`), which suffices for its
simple objects to be invertible. The second step passes to equivariant objects of the first module
instead of a second dualisation, so transitivity of Morita equivalence is not used; the Drinfeld
centre is not named. -/
theorem exists_areMoritaEquivalent_suspension_proved (k : Type w) [Field k] {C : Type u₁}
    [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    [IsAlgClosed k] [CharZero k] (MC : MonoidalBicategory C) (hC : IsFusionTwoCategory k MC) :
    ∃ (B : Type w) (_ : Category.{w} B) (_ : Preadditive B) (_ : Linear k B)
      (_ : MonoidalCategory B) (_ : MonoidalPreadditive B) (_ : MonoidalLinear k B)
      (_ : BraidedCategory B) (_ : TensorCat.IsFusion k B)
      (D : Type (w + 1)) (_ : Bicategory.{w, w} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear k (a ⟶ b)) (MD : MonoidalBicategory D),
      IsSuspension k B MD ∧ IsFusionTwoCategory k MD ∧ AreMoritaEquivalent k MC MD := by
  obtain ⟨M, _, _, _, _, A, _, hM, hA, _, hdual, hconn⟩ := exists_connected_dual hC
  exact exists_suspension_of_connected_dual hC A hM hA hdual hconn

end HigherFusion

end

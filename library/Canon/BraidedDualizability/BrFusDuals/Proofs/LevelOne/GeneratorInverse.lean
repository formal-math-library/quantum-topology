/-
Labelled 2-morphisms with a two-sided generator are invertible.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeInverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus

/-!
# Two-sided generators give invertible 2-morphisms

In the bicategory of labels of a presentation of `BrFus` a centered bimodule category with an
object that generates it freely from both sides represents an invertible 2-morphism.

* `BraidedDualizability.LevelOne.isIso_twoMor_of_generator`: the invertibility.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}

variable {P} [CharZero k] (hS : S.IsBrFus)

include hS in
/-- A bimodule category with a two-sided generator gives an invertible 2-morphism. -/
theorem isIso_twoMor_of_generator
    (M : S.Two ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)) (m : M.1.carrier)
    (hl : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence)
    (hr : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.carrier
      M.1.carrier).flip.obj m).IsEquivalence) : IsIso (twoMor P C₀ M) := by
  obtain ⟨N, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_inverse_of_generator hS M m hl hr
  refine ⟨⟨twoMor P C₀ N, ?_, ?_⟩⟩
  · rw [twoMor_comp P (Q := ⟨_, S.two_regular ((oneLabels P).label C₀ f).2⟩) c₁, twoMor_regular]
  · rw [twoMor_comp P (Q := ⟨_, S.two_regular ((oneLabels P).label C₀ g).2⟩) c₂, twoMor_regular]

end BraidedDualizability.LevelOne

end

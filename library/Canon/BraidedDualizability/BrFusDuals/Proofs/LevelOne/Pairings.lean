/-
Every labelled 1-morphism has paired 1-morphisms on both sides.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.UnitRestrictions

/-!
# Paired 1-morphisms

In the bicategory of labels of a presentation of `BrFus`, a 1-morphism is paired by equivalences
with its two opposites. The unit and the counit of a pairing are free of rank one along both
factors, so every 1-morphism has on each side a 1-morphism with such a unit and counit.

* `BraidedDualizability.LevelOne.exists_free_unit_counit`: the unit and counit of a pairing.
* `BraidedDualizability.LevelOne.exists_paired`: the pairings of every 1-morphism.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} (hS : S.IsBrFus)

include hS

/-- The unit and the counit of 1-morphisms paired by an equivalence are free along both factors. -/
theorem exists_free_unit_counit {f : i ⟶ j} {g : j ⟶ i}
    (h : Canon.CentralAlgebra.MopPairing (alg ((oneLabels P).label C₀ f).1)
      (alg ((oneLabels P).label C₀ g).1)) [h.functor.IsEquivalence] :
    ∃ (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j),
      FreeIntoFst η ∧ FreeIntoSnd η ∧ FreeOutOfFst ε ∧ FreeOutOfSnd ε := by
  obtain ⟨U, u, hU₁, hU₂⟩ := exists_unit_restrictions hS h (labelComposite f g)
  obtain ⟨V, v, hV₁, hV₂⟩ := exists_counit_restrictions hS h (labelComposite g f)
  exact ⟨twoMor P C₀ (f := 𝟙 i) (g := f ≫ g) U, twoMor P C₀ (f := g ≫ f) (g := 𝟙 j) V,
    ⟨U, u, rfl, hU₁⟩, ⟨U, u, rfl, hU₂⟩, ⟨V, v, rfl, hV₁⟩, ⟨V, v, rfl, hV₂⟩⟩

/-- Every 1-morphism has a 1-morphism back with free unit and counit, in either order. -/
theorem exists_paired (f : i ⟶ j) :
    (∃ (g : j ⟶ i) (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j),
      FreeIntoFst η ∧ FreeIntoSnd η ∧ FreeOutOfFst ε ∧ FreeOutOfSnd ε) ∧
    ∃ (g : j ⟶ i) (η : 𝟙 j ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 i),
      FreeIntoFst η ∧ FreeIntoSnd η ∧ FreeOutOfFst ε ∧ FreeOutOfSnd ε := by
  let G : S.One j.val i.val :=
    ⟨mopAlg ((oneLabels P).label C₀ f).1, one_mop hS ((oneLabels P).label C₀ f)⟩
  let G' : S.One j.val i.val :=
    ⟨mopInvAlg ((oneLabels P).label C₀ f).1, one_mopInv hS ((oneLabels P).label C₀ f)⟩
  exact ⟨⟨G, exists_free_unit_counit hS (f := f) (g := G)
      (mopAlgPairing ((oneLabels P).label C₀ f).1)⟩,
    ⟨G', exists_free_unit_counit hS (f := G') (g := f)
      (mopInvAlgPairing ((oneLabels P).label C₀ f).1)⟩⟩

end BraidedDualizability.LevelOne

end

/-
Labelled 1-morphisms at the vector spaces of a presented `BrFus` have both adjoints.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Ambidexterity
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BaseAdjunctions
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.BaseZigzags
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Corrector
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CounitClasses
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CounitFree
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeClass
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.IdentityClasses
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites

/-!
# Adjoints of 1-morphisms

In a presented `BrFus` a 1-morphism out of or into the vector spaces is paired with one back by
units and counits free along both factors. Compared along the base pair of product algebras at
the other end, such a pair is an adjunction, and an adjunction gives the one in the other order
by the adjoints of its unit and counit.

* `BraidedDualizability.LevelOne.nonempty_adjunction_paired`: the adjunction of a pair.
* `BraidedDualizability.LevelOne.exists_adjunctions_point`, `exists_adjunctions_copoint`: both
  adjoints of every labelled 1-morphism out of or into the vector spaces.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading ThreeCells

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {j : (oneLabels P).Bicat C₀} (hS : S.IsBrFus)

include hS

/-- Paired 1-morphisms at the vector spaces are adjoint. -/
theorem nonempty_adjunction_paired {f : vectObj P C₀ ⟶ j} {g : j ⟶ vectObj P C₀}
    {η : 𝟙 _ ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 j} (hη₁ : FreeIntoFst η) (hη₂ : FreeIntoSnd η)
    (hε₁ : FreeOutOfFst ε) (hε₂ : FreeOutOfSnd ε) : Nonempty (f ⊣ g) := by
  obtain ⟨W, W', π, π', p, q, ηp, εp, hp, hq, _, _, hηp, hεp₁, hεp₂⟩ :=
    exists_basePair_isIso_zigzags hS j
  obtain ⟨u, v, hu, hv, hWf⟩ := exists_cells_with_corrector hS π hp f
  obtain ⟨d', d, hd', hd, hWg⟩ := exists_cells_with_corrector hS π' hq g
  have := isEquivalence_labelComposite_copoint π' hq f
  have := isEquivalence_labelComposite_point π hp g
  exact nonempty_adjunction_of_source hS hη₁ hη₂ hε₁ hε₂ hu hv hd hd' hWf hWg
    (fun a b => eq_of_hasRightGenerator hS a b) hηp (freeOutOfFst_whiskerRight_comp hεp₁ hd)
    (freeOutOfSnd_whiskerLeft_comp hεp₂ hv) (fun a b => eq_of_freeOutOfFst hS π hp a b)
    (fun a b => eq_of_freeOutOfSnd hS (hq.symm ▸ isEquivalence_left_productAlg π')
      (isEquivalence_right_regular j.val.1) a b)

/-- Every 1-morphism out of the vector spaces has both adjoints. -/
theorem exists_adjunctions_point (f : vectObj P C₀ ⟶ j) :
    (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) := by
  obtain ⟨⟨g, _, _, a, b, c, d⟩, -⟩ := exists_paired hS f
  obtain ⟨h⟩ := nonempty_adjunction_paired hS a b c d
  exact ⟨⟨g, ⟨h⟩⟩, g, nonempty_adjunction_swap hS h⟩

/-- Every 1-morphism into the vector spaces has both adjoints. -/
theorem exists_adjunctions_copoint (g : j ⟶ vectObj P C₀) :
    (∃ f, Nonempty (g ⊣ f)) ∧ ∃ f, Nonempty (f ⊣ g) := by
  obtain ⟨-, f, _, _, a, b, c, d⟩ := exists_paired hS g
  obtain ⟨h⟩ := nonempty_adjunction_paired hS a b c d
  exact ⟨⟨f, nonempty_adjunction_swap hS h⟩, f, ⟨h⟩⟩

end BraidedDualizability.LevelOne

end

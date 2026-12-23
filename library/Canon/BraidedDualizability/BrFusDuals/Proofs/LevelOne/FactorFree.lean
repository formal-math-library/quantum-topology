/-
Freeness along a factor that is the whole composite.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction

/-!
# Freeness along a factor that is the whole composite

When one inclusion into a composite of labels is an equivalence, a 2-morphism into the composite is
free along that factor just when it has a right generator.

* `BraidedDualizability.LevelOne.freeIntoFst_iff`, `freeIntoSnd_iff`
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j l : (oneLabels P).Bicat C₀} {r : i ⟶ l} {f : i ⟶ j} {g : j ⟶ l}

/-- When the first inclusion is an equivalence, free along the first factor means free. -/
theorem freeIntoFst_iff
    [h : ((labelComposite f g).balanced.functor.flip.obj (𝟙_ _)).IsEquivalence]
    {φ : r ⟶ f ≫ g} : FreeIntoFst φ ↔ HasRightGenerator P φ :=
  ⟨fun ⟨M, m, e, hm⟩ => ⟨M, e, m, @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ h hm⟩,
    fun ⟨M, e, m, hm⟩ => ⟨M, m, e, @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h hm⟩⟩

/-- When the second inclusion is an equivalence, free along the second factor means free. -/
theorem freeIntoSnd_iff
    [h : ((labelComposite f g).balanced.functor.obj (𝟙_ _)).IsEquivalence]
    {φ : r ⟶ f ≫ g} : FreeIntoSnd φ ↔ HasRightGenerator P φ :=
  ⟨fun ⟨M, m, e, hm⟩ => ⟨M, e, m, @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ h hm⟩,
    fun ⟨M, e, m, hm⟩ => ⟨M, m, e, @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h hm⟩⟩

end BraidedDualizability.LevelOne

end

/-
The base pair of 1-morphisms between the vector spaces and an object.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.ProductPairing
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FactorFree
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Pairings

/-!
# The base pair of an object

In a presentation of `BrFus` every object `Y` has a pair of 1-morphisms from and to the vector
spaces labelled by the product algebras, with a unit free of rank one on the right and a counit
free along both factors.

* `BraidedDualizability.LevelOne.exists_basePair`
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

/-- Every object has a pair of product algebras with the vector spaces, a unit free of rank one
on the right and a counit free along both factors. -/
theorem exists_basePair (hS : S.IsBrFus) (j : (oneLabels P).Bicat C₀) :
    ∃ (W W' : BrTensCat k) (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W)
      (π' : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W')
      (p : vectObj P C₀ ⟶ j) (q : j ⟶ vectObj P C₀) (η : 𝟙 (vectObj P C₀) ⟶ p ≫ q)
      (ε : q ≫ p ⟶ 𝟙 j), ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π ∧
        ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π' ∧
          HasRightGenerator P η ∧ FreeOutOfFst ε ∧ FreeOutOfSnd ε := by
  obtain ⟨W, ⟨π⟩⟩ := exists_brProduct (BrTensCat.vect k) j.val.1.bop
  obtain ⟨W', ⟨π'⟩⟩ := exists_brProduct j.val.1 (BrTensCat.vect k).bop
  obtain ⟨h, hh⟩ := exists_productAlg_pairing π π'
  let p : vectObj P C₀ ⟶ j :=
    (⟨TwoCells.productAlg π, TwoCells.one_productAlg π hS S.obj_vect j.val.2⟩ :
      S.One ⟨BrTensCat.vect k, S.obj_vect⟩ j.val)
  let q : j ⟶ vectObj P C₀ :=
    (⟨TwoCells.productAlg π', TwoCells.one_productAlg π' hS j.val.2 S.obj_vect⟩ :
      S.One j.val ⟨BrTensCat.vect k, S.obj_vect⟩)
  have hq : ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π' := rfl
  have : h.functor.IsEquivalence := hh
  obtain ⟨η, ε, hη, -, hε₁, hε₂⟩ :=
    @exists_free_unit_counit k _ S A P B _ C₀ (vectObj P C₀) j hS p q h hh
  have := isEquivalence_labelComposite_copoint π' hq p
  exact ⟨W, W', π, π', p, q, η, ε, rfl, hq, freeIntoFst_iff.1 hη, hε₁, hε₂⟩

end BraidedDualizability.LevelOne

end

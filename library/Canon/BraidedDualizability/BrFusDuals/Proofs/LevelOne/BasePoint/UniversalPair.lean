/-
The zigzags of a base pair with a free unit are invertible.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitFixed
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.UnitInjective
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites
import Canon.Lemmas.BraidedDualizability.UniversalPairZigzags

/-!
# The zigzags of a base pair

For the two product algebras of `Y` and the vector spaces, with a unit free of rank one on the
right and a free counit that is universal and has a section, the pair is universal on both sides
and only the identity fixes the counit, so both zigzags are invertible.

* `BraidedDualizability.LevelOne.isIso_zigzags_of_basePair`: both zigzags are invertible.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.LevelOne

open Reading ThreeCells

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

/-- A base pair with a free unit and a free universal counit with a section has invertible
zigzags. -/
theorem isIso_zigzags_of_basePair (hS : S.IsBrFus) {j : (oneLabels P).Bicat C₀}
    {W W' : BrTensCat k} (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W)
    (π' : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W')
    {p : vectObj P C₀ ⟶ j} (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π)
    {q : j ⟶ vectObj P C₀} (hq : ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π')
    {η : 𝟙 (vectObj P C₀) ⟶ p ≫ q} (hη : HasRightGenerator P η) {ε : q ≫ p ⟶ 𝟙 j}
    (hε : FreeOutOfSnd ε)
    (hsurj : ∀ f : vectObj P C₀ ⟶ j, Function.Surjective fun t : f ⟶ p => q ◁ t ≫ ε)
    (hsec : ∃ s : p ⟶ p ≫ q ≫ p, s ≫ p ◁ ε ≫ (ρ_ p).hom = 𝟙 p) :
    IsIso (zigzag η ε) ∧ IsIso (cozigzag η ε) := by
  have hp' : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence := by
    rw [hp]
    exact isEquivalence_right_productAlg π
  have := isLeftAdjoint_loop hS (p ≫ q)
  exact IsUniversalPair.isIso_zigzags
    { unit := fun g => surjective_unit_whiskerLeft hS P C₀ π' hp' hq hη g
      counit := hsurj }
    hsec (injective_unit_whiskerLeft hS P C₀ π' hp' hq hη q)
    (eq_id_of_whiskerLeft_counit hS P π hp hε)

end BraidedDualizability.LevelOne

end

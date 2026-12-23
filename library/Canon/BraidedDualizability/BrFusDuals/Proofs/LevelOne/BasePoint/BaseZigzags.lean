/-
A base pair with invertible zigzags at every object.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.BasePair
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitSection
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitSurjective
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.UniversalPair
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointComposites

/-!
# A base pair with invertible zigzags

Every object has the two product algebras with the vector spaces, a unit free of rank one on the
right and a counit free along both factors; the counit is universal, so both zigzags are
invertible.

* `BraidedDualizability.LevelOne.exists_basePair_isIso_zigzags`
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.LevelOne

open Reading ThreeCells

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

/-- Every object has a base pair with invertible zigzags, a unit with a right generator and a
counit free along both factors. -/
theorem exists_basePair_isIso_zigzags (hS : S.IsBrFus) (j : (oneLabels P).Bicat C₀) :
    ∃ (W W' : BrTensCat k) (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W)
      (π' : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W')
      (p : vectObj P C₀ ⟶ j) (q : j ⟶ vectObj P C₀) (η : 𝟙 (vectObj P C₀) ⟶ p ≫ q)
      (ε : q ≫ p ⟶ 𝟙 j), ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π ∧
        ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π' ∧
          IsIso (zigzag η ε) ∧ IsIso (cozigzag η ε) ∧
            HasRightGenerator P η ∧ FreeOutOfFst ε ∧ FreeOutOfSnd ε := by
  obtain ⟨W, W', π, π', p, q, η, ε, hp, hq, hη, hε₁, hε₂⟩ := exists_basePair hS j
  obtain ⟨hz, hw⟩ := isIso_zigzags_of_basePair hS π π' hp hq hη hε₂
    (surjective_whiskerLeft_counit hS P C₀ π hp
      (by rw [hq]; exact isEquivalence_left_productAlg π')
      (isEquivalence_right_regular j.val.1) hε₂)
    (exists_counit_section hS π hp hε₂)
  exact ⟨W, W', π, π', p, q, η, ε, hp, hq, hz, hw, hη, hε₁, hε₂⟩

end BraidedDualizability.LevelOne

end

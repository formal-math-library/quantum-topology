/-
Cells out of a product algebra with a right generator.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CellClasses
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Points

/-!
# Cells out of a product algebra with a right generator

Out of the product algebra of two objects there is exactly one class of cells into a given
1-morphism that is free of rank one on the right: that of the regular bimodule category with
left action restricted along the extension.

* `BraidedDualizability.LevelOne.exists_hasRightGenerator_productAlg`: such a cell.
* `BraidedDualizability.LevelOne.eq_of_hasRightGenerator_productAlg`: its uniqueness.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Reading

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsBrFus)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j : (oneLabels P).Bicat C₀} {W : BrTensCat k}
  (π : BrTensCat.Product i.val.1 j.val.1.bop W) {p : i ⟶ j}
  (hp : ((oneLabels P).label C₀ p).1 = TwoCells.productAlg π)

include hS hp

/-- A product algebra has a cell free of rank one on the right into every parallel 1-morphism. -/
theorem exists_hasRightGenerator_productAlg (f : i ⟶ j) :
    ∃ φ : p ⟶ f, HasRightGenerator P φ := by
  obtain ⟨C, hC⟩ := p
  subst hp
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π ((oneLabels P).label C₀ f).1
  let R : S.Two (X := i.val) (Y := j.val) ⟨TwoCells.productAlg π, hC⟩
      ((oneLabels P).label C₀ f) :=
    ⟨TwoCells.restrictLeft e (CenteredBimod.regular ((oneLabels P).label C₀ f).1),
      TwoCells.two_restrictLeft e hS i.val.2 j.val.2
        (S.two_regular ((oneLabels P).label C₀ f).2)⟩
  exact ⟨twoMor P C₀ (f := show i ⟶ j from ⟨TwoCells.productAlg π, hC⟩) (g := f) R, R, rfl,
    𝟙_ ((oneLabels P).label C₀ f).1.carrier,
    (isFreeOfType_regular ((oneLabels P).label C₀ f).1.toTensCat).generator⟩

/-- Two cells free of rank one on the right out of a product algebra are equal. -/
theorem eq_of_hasRightGenerator_productAlg {f : i ⟶ j} {φ ψ : p ⟶ f}
    (hφ : HasRightGenerator P φ) (hψ : HasRightGenerator P ψ) : φ = ψ := by
  obtain ⟨C, hC⟩ := p
  subst hp
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π ((oneLabels P).label C₀ f).1
  let R : S.Two (X := i.val) (Y := j.val) ⟨TwoCells.productAlg π, hC⟩
      ((oneLabels P).label C₀ f) :=
    ⟨TwoCells.restrictLeft e (CenteredBimod.regular ((oneLabels P).label C₀ f).1),
      TwoCells.two_restrictLeft e hS i.val.2 j.val.2
        (S.two_regular ((oneLabels P).label C₀ f).2)⟩
  have key : ∀ {χ : (show i ⟶ j from ⟨TwoCells.productAlg π, hC⟩) ⟶ f},
      HasRightGenerator P χ →
        χ = twoMor P C₀ (f := show i ⟶ j from ⟨TwoCells.productAlg π, hC⟩) (g := f) R := by
    rintro χ ⟨M, rfl, m, hm⟩
    obtain ⟨F, hF⟩ := TwoCells.exists_point e M.1 m
    exact congrArg ((oneLabels P).cell C₀) (twoClass_eq_of_hom hS P R M ⟨F, hF ▸ hm⟩).symm
  rw [key hφ, key hψ]

end BraidedDualizability.LevelOne

end

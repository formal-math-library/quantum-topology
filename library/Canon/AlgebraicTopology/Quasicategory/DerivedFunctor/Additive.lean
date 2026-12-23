import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory
import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.CategoryTheory.InfinityTwo.Functor

universe w v u u₁ u₂ u₃ u₄

open CategoryTheory

namespace SSet

/-- `E(C)` for a Waldhausen ∞-category `C`, modelled by Barwick's `F₁(C) = Fun((Δ¹)^♯, C)` of
cofibrations `X₀ ↪ X₁` (`SSet.FilteredModel C 1`), with the three exact functors `E(C) ⟶ C` sending
`X₀ ↪ X₁ ↠ X₁/X₀` to its sub-object `X₀`, its total object `X₁` (`SSet.filteredPiece`) and its
quotient `X₁/X₀` (the left adjoint `F₁` of `SSet.FilteredQuotientAdjunction`, then `X₁`).
See more: Barwick, On the algebraic K-theory of higher categories, §0, unnumbered, p. 3, prose.
Catalogue: ht-def-additive-functor. -/
structure ShortExactSequenceModel (C : WaldhausenQCat.{u}) where
  /-- `F₁(C)` and `S₁(C)` as objects of `Wald∞`. -/
  model : FilteredModel C 1
  qcFiltered : (filteredLevel C 1).Quasicategory
  qcTotally : (totallyFiltered C 1 : SSet.{u}).Quasicategory
  /-- `F₁ ⊣ J₁`, with `F₁ : X ↦ X/X₀`. -/
  adj : @FilteredQuotientAdjunction C 1 qcFiltered qcTotally
  /-- `X₀ ↪ X₁ ↠ X₁/X₀ ↦ X₀`. -/
  sub : model.filtered ⟶ C
  sub_eq : sub.1 = model.filteredIso.hom ≫ filteredPiece C 1 0 ≫ filteredBase C 0
  /-- `X₀ ↪ X₁ ↠ X₁/X₀ ↦ X₁`. -/
  total : model.filtered ⟶ C
  total_eq : total.1 = model.filteredIso.hom ≫ filteredPiece C 1 1 ≫ filteredBase C 0
  /-- `X₀ ↪ X₁ ↠ X₁/X₀ ↦ X₁/X₀`. -/
  quot : model.filtered ⟶ C
  quot_eq : quot.1 = model.filteredIso.hom ≫ adj.quotient.hom ≫ Subcomplex.ι _ ≫
    filteredPiece C 1 1 ≫ filteredBase C 0

end SSet

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

/-- A functor `F : Wald∞ ⥤ SSet` to spaces is *additive* (Barwick) if it sends exact
equivalences to weak equivalences (`SSet.WaldhausenQCat.IsExactEquivalence`, clause 2 of
`SSet.theories`), and if for every Waldhausen ∞-category `C` and every model of `E(C)` both maps
`F(E(C)) ⟶ F(C) × F(C)`, induced by (sub-object, quotient) and by (sub-object, total object), are
weak equivalences (`SSet.IsWeakEquivalence`).
Barwick states (1) and (2) on p. 3 for categories with cofibrations; p. 4 states the same
conditions for Waldhausen ∞-categories. There, and in §7 (Definition 7.1, p. 63),
`F` is a functor of ∞-categories out of `Wald∞`. Our choice: `F` is a strict functor on the
1-category `SSet.WaldhausenQCat` that inverts exact equivalences, a relative functor standing in
for a functor `Wald∞ ⟶ Kan`.
Not claimed: that these strict functors present the functors `Wald∞ ⟶ Kan` (rectification); that
every `C` has a model of `E(C)` (Barwick §5), so that at a `C` without one the second clause holds
vacuously; that the two conditions do not depend on the model chosen.
See more: Barwick, On the algebraic K-theory of higher categories, §0, unnumbered, p. 3, prose.
Catalogue: ht-def-additive-functor. -/
def Functor.IsWaldhausenAdditive (F : SSet.WaldhausenQCat.{u} ⥤ SSet.{u}) : Prop :=
  (∀ ⦃C D : SSet.WaldhausenQCat.{u}⦄ (f : C ⟶ D), SSet.WaldhausenQCat.IsExactEquivalence f →
      SSet.IsWeakEquivalence (F.map f)) ∧
    ∀ (C : SSet.WaldhausenQCat.{u}) (E : SSet.ShortExactSequenceModel C),
      SSet.IsWeakEquivalence (lift (F.map E.sub) (F.map E.quot)) ∧
        SSet.IsWeakEquivalence (lift (F.map E.sub) (F.map E.total))

end CategoryTheory

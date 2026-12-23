/-
Tests for the interpretations that present a free symmetric monoidal bicategory.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeInterpretation
import Canon.Lemmas.Bicategory.ThinSymmetric

namespace CategoryTheory.Bicategory.CofibrancySanity

universe u

/-- Every 2-computad has a free interpretation. -/
theorem exists_isFree (G : SymmetricMonoidalComputad.{u}) :
    ∃ (N : SymmetricMonoidalBicat.{u, u, u}) (κ : N.Interpretation G.gen₂), κ.IsFree :=
  AdditionalLemmas.exists_isFree_interpretation G

/-- The symmetric monoidal bicategory of the ordered monoid of natural numbers under addition. -/
abbrev natSym : SymmetricMonoidalBicat.{0, 0, 0} :=
  SymMonBicat.toSymmetricMonoidalBicat
    { carrier := LocallyDiscrete ℕ
      monoidal := ThinModel.monoidal ℕ
      sylleptic := (ThinModel.symmetric ℕ).toSyllepticMonoidalBicategory
      isSymmetric := (ThinModel.symmetric ℕ).symmetric }

/-- An interpretation in the natural numbers is never free: the words `1` and `1 ⊗ 1` both have the
value `0`. -/
theorem not_isFree_natSym {G : SymmetricMonoidalComputad.{0}} (κ : natSym.Interpretation G.gen₂) :
    ¬ κ.IsFree := fun h =>
  nomatch h.1.1 <|
    show natSym.evalObj κ.obj .unit = natSym.evalObj κ.obj (.tensor .unit .unit) from rfl

end CategoryTheory.Bicategory.CofibrancySanity

/-
Centred equivalences give equal classes of cells.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredEquivalence
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.Membership
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence

/-!
# Classes of cells with a centred equivalence between them

* `BraidedDualizability.LevelOne.twoClass_eq_of_hom`: 2-morphisms of `BrFus` with a centred
  bimodule functor between them that is an equivalence have one class.
-/

universe v u

open CategoryTheory PrTensor HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.LevelOne

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- Cells with a centred equivalence between them have one class. -/
theorem twoClass_eq_of_hom (hS : S.IsBrFus) (P : BrTensPresentation S A) {X Z : S.Obj}
    {C D : S.One X Z} (M N : S.Two C D)
    (h : ∃ f : M.1 ⟶ N.1, f.toHom.toBimoduleFunctor.toFunctor.IsEquivalence) :
    Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨e, -⟩ := exists_centeredEquivalence_hom_eq f
  let e' : Bicategory.Equivalence M.1 N.1 := e
  exact Objects.twoClass_eq_of_isEquivalentTwo P ⟨e', three_of_equivalence hS e'⟩

end BraidedDualizability.LevelOne

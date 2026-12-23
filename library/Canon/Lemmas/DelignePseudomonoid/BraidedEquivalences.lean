/-
Braided equivalences to the category of a braided pseudomonoid.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.BraidedFunctor
import Canon.Lemmas.DelignePseudomonoid.BraidedFunctor
import Canon.Lemmas.DelignePseudomonoid.CategoryOfPseudomonoid

/-!
# Braided equivalences to the category of a pseudomonoid

A braided pseudomonoid on an object `A` of `LinCat^ss_k` is a braided monoidal structure on the
category `A`.  The relation between its cells and the equivalences to `A` is defined without this
structure; it singles out the `k`-linear braided monoidal equivalences.

## Main results

* `DeligneSymMonBicat.exists_forall_isBraidedEquivalenceOf_iff`: this.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k} {m : V.monoidal.tensorObj A A ⟶ A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m} {e : V.monoidal.tensorUnit.unit ⟶ A}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}

/-- The cells of a braided pseudomonoid make a braided monoidal category of `A`, and the relation
`CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat.IsBraidedEquivalenceOf` says of an
equivalence to `A` that it is a `k`-linear braided monoidal equivalence to this category. -/
theorem exists_forall_isBraidedEquivalenceOf_iff
    (hp : Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α)
    (ht : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (hh : BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c)
    (hh' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c) :
    ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier),
      V.IsBraidedEquivalenceOf m e α l r c (@CategoryTheory.Equivalence.refl A.carrier _) ∧
      ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] (E : C ≌ A.carrier), V.IsBraidedEquivalenceOf m e α l r c E ↔
          E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.Braided := by
  obtain ⟨_, _, -, h⟩ := V.exists_isBraidedEquivalenceOf_refl hp ht hh hh'
  refine ⟨_, _, h, fun C _ _ _ _ _ E => ⟨fun hE => ?_, fun ⟨_, _, ⟨_⟩⟩ => ?_⟩⟩
  · have := BordismPresentation.Classification.nonempty_braided_functor V h hE
    obtain ⟨h₁, h₂, -⟩ := hE
    exact ⟨h₁, h₂, this⟩
  · exact V.isBraidedEquivalenceOf_of_braided E h

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.TensorCat.Factorizable

/-!
# The factorization functor is braided

The functor of two variables `(X, Y) ↦ (X ⊗ Y, σ)` from a braided category `C` to its Drinfeld
centre is a braided monoidal functor on the product of `C` and of `C` with the reversed braiding.
-/

universe v u

namespace TensorCat.Checks.FactorizationBraided

open CategoryTheory MonoidalCategory Functor

/-- A functor isomorphic to a braided functor of two variables is braided. -/
theorem isProdBraided_transport {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory C]
    [BraidedCategory D] [BraidedCategory E] {T T' : C × D ⥤ E} [T.Monoidal]
    (hT : IsProdBraided T) (i : T ≅ T') :
    @IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ T' (.transport i) := by
  intro X X' Y Y'
  rw [Monoidal.transport_μ, Monoidal.transport_μ, ← BraidedCategory.braiding_naturality_assoc,
    Category.assoc, Category.assoc]
  congr 1
  rw [← reassoc_of% hT X X' Y Y']
  congr 1
  exact (i.hom.naturality _).symm

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The factorization functor is braided.**  The functor `(X, Y) ↦ (X ⊗ Y, σ)` has a monoidal
structure for which it carries the braiding of `C` in the first variable, and the reversed
braiding of `C` in the second, to the braiding of the Drinfeld centre. -/
theorem exists_monoidal_isProdBraided :
    ∃ m : (Functor.uncurry.obj (factorizationBifunctor C)).Monoidal,
      @IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (DrinfeldCenter C) _ _ _ _ m := by
  let i : PrTensorLemmas.regularFunctor C ≅ Functor.uncurry.obj (factorizationBifunctor C) :=
    NatIso.ofComponents (fun p => Iso.refl _) fun {p q} f => by
      apply Center.Hom.ext
      change (f.1 ⊗ₘ f.2) ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ p.2 ≫ q.1 ◁ f.2
      rw [Category.comp_id, Category.id_comp, tensorHom_def]
  exact ⟨_, @isProdBraided_transport C C (DrinfeldCenter C) _ _ _ _ _ _ _ (reverseBraiding C) _ _ _
    (PrTensorLemmas.regularFunctorMonoidal C) (PrTensorLemmas.isProdBraided_regularFunctor C) i⟩

end TensorCat.Checks.FactorizationBraided

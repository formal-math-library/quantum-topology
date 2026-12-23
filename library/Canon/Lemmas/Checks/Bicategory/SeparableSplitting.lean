/-
Separable splittings of a monad are unique up to equivalence.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Sections

/-!
# Separable splittings are unique

In a bicategory whose idempotent 2-morphisms split, two splittings of a monad through adjunctions
whose counits have sections are equivalent: some equivalence between the two objects carries one
left adjoint to the other, compatibly with the actions of the monad.  So where separable monads
split, each of them has exactly one such splitting up to equivalence.

## Main results

* `Checks.SeparableSplitting.exists_equivalence`
* `Checks.SeparableSplitting.exists_splitting_unique`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion.Reduction

noncomputable section

namespace Checks.SeparableSplitting

variable {B : Type u} [Bicategory.{w, v} B] {a b b' : B} {p : a ⟶ a} [MonObj p]

/-- The action of a monad on the left adjoint of a splitting. -/
def action {l : a ⟶ b} {r : b ⟶ a} (S : MonadSplitting p l r) : p ≫ l ⟶ l :=
  S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom

variable [∀ x y : B, IsIdempotentComplete (x ⟶ y)]

/-- **Two separable splittings of a monad are equivalent**, compatibly with the left adjoints and
the actions of the monad on them. -/
theorem exists_equivalence {l : a ⟶ b} {r : b ⟶ a} {l' : a ⟶ b'} {r' : b' ⟶ a}
    (S : MonadSplitting p l r) (S' : MonadSplitting p l' r') (hS : IsSplitEpi S.adj.counit)
    (hS' : IsSplitEpi S'.adj.counit) :
    ∃ (e : Bicategory.Equivalence b b') (σ : l ≫ e.hom ≅ l'),
      action S ▷ e.hom ≫ σ.hom = (α_ p l e.hom).hom ≫ p ◁ σ.hom ≫ action S' := by
  let T := Codescent.ofMonadSplitting S
  let T' := Codescent.ofMonadSplitting S'
  obtain ⟨v, σ, hσ⟩ := T.exists_linear T' (idNat p) isMonadSquare_id
  obtain ⟨v', ⟨i⟩, ⟨j⟩⟩ := T.isEquivalence_of_linear T' (u := 𝟙 a)
    ⟨𝟙 a, ⟨(λ_ (𝟙 a)).symm⟩, ⟨λ_ (𝟙 a)⟩⟩ isMonadSquare_id hσ
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, σ ≪≫ λ_ l', ?_⟩
  have h : action S ▷ v ≫ σ.hom = (sqVPaste (idNat p) σ).hom ≫ 𝟙 a ◁ action S' := hσ
  change action S ▷ v ≫ σ.hom ≫ (λ_ l').hom =
    (α_ p l v).hom ≫ p ◁ (σ.hom ≫ (λ_ l').hom) ≫ action S'
  rw [← Category.assoc, h]
  simp [sqVPaste, idNat]

/-- Where separable monads and idempotent 2-morphisms split, a separable monad has a separable
splitting, and any other one is equivalent to it. -/
theorem exists_splitting_unique (hB : SeparableMonadsSplit B) (hp : IsSeparableMonad p) :
    ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit ∧
      ∀ (b' : B) (l' : a ⟶ b') (r' : b' ⟶ a) (S' : MonadSplitting p l' r'),
        IsSplitEpi S'.adj.counit → ∃ (e : Bicategory.Equivalence b b') (σ : l ≫ e.hom ≅ l'),
          action S ▷ e.hom ≫ σ.hom = (α_ p l e.hom).hom ≫ p ◁ σ.hom ≫ action S' := by
  obtain ⟨b, l, r, S, hS⟩ := hB a p hp
  exact ⟨b, l, r, S, hS, fun _ _ _ S' hS' => exists_equivalence S S' hS hS'⟩

end Checks.SeparableSplitting

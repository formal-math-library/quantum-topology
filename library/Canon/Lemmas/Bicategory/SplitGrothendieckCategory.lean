/-
The split Grothendieck category of an additive bicategory.
-/
import Canon.Lemmas.Bicategory.SplitGrothendieckRing

/-!
# The split Grothendieck category of an additive bicategory

Let `B` be a bicategory whose categories of 1-morphisms are additive and have images of idempotents.
The sources define its split Grothendieck category by the objects of `B`, the split Grothendieck
groups of the categories of 1-morphisms, and the composition of 1-morphisms.  This is the category
`SplitGrothendieck.category B`.

## Main results

* `CategoryTheory.Bicategory.SplitGrothendieck.exists_addEquiv_category`
-/

open CategoryTheory.Idempotents CategoryTheory.Limits KTheory

universe w v u

namespace CategoryTheory.Bicategory.SplitGrothendieck

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]
  [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

/-- **The split Grothendieck category of an additive bicategory.**  The morphisms from `a` to `b` in
`SplitGrothendieck.category B` are the elements of the split Grothendieck group of the category of
1-morphisms from `a` to `b`.  Their composition is the biadditive one for which the composite of the
classes of two 1-morphisms is the class of their composite, and the identity of `a` is the class of
the identity 1-morphism. -/
theorem exists_addEquiv_category :
    ∃ φ : ∀ a b : B, SplitK0 (a ⟶ b) ≃+ (category B).Hom (mk a) (mk b),
      (∀ a : B, φ a a (SplitK0.of (𝟙 a)) = (category B).id (mk a)) ∧
      (∀ (a b c : B) (f : a ⟶ b) (g : b ⟶ c), φ a c (SplitK0.of (f ≫ g)) =
        (category B).comp (φ a b (SplitK0.of f)) (φ b c (SplitK0.of g))) ∧
      ∀ (a b c : SplitGrothendieck B) (x x' : (category B).Hom a b) (y y' : (category B).Hom b c),
        (category B).comp (x + x') (y + y') = (category B).comp x y + (category B).comp x y' +
          ((category B).comp x' y + (category B).comp x' y') := by
  choose φ hφ using exists_splitK0_equiv (B := B)
  refine ⟨φ, fun a => (hφ a a _).trans (classOf_id a), fun a b c f g => ?_,
    fun a b c x x' y y' => ?_⟩
  · rw [hφ, hφ, hφ]
    exact (classOf_comp f g).symm
  · rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]

end CategoryTheory.Bicategory.SplitGrothendieck

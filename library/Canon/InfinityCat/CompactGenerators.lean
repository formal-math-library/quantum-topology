import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.PresentableCategory

/-!
# Compact generators

A set of compact objects of a cocomplete stable infinity-category is a set of compact generators
when the only full subcategory that contains it, is stable and is closed under small colimits is
the whole infinity-category.

## Main definitions

* `InfinityCat.IsCompactlyGeneratedBy C G`: `G` is a small set of compact generators of `C`.
-/

universe w u

open CategoryTheory Simplicial SSet
open scoped Cardinal

namespace InfinityCat

/-- A set `G` of objects is a small set of *compact generators* of the presentable stable
infinity-category `C`: it is small, each of its objects is compact, and every property of objects
that holds on `G`, passes to colimits of small diagrams and passes from `x` and `y` to the fibre
of a morphism `x ⟶ y` holds for all objects.

See more: gaitsgory-rozenblyum-vol1 p.101 ; gaitsgory-rozenblyum-vol1 p.92
Convention: generation is taken in the form of the source's Proposition 5.4.5, small meaning `w`-small and compact ℵ₀-compact. A cocomplete stable category is presentable, as in the source, and a fibre is a pullback square over a zero object. -/
def IsCompactlyGeneratedBy (C : SSet.{u}) (G : Set (C _⦋0⦌)) : Prop :=
  SSet.IsStableCategory C ∧ (∃ _ : C.Quasicategory, IsPresentable.{w} C) ∧ Small.{w} G ∧
    (∀ x ∈ G, SSet.IsCardinalCompact.{w} ℵ₀ x) ∧
    ∀ P : C _⦋0⦌ → Prop, (∀ x ∈ G, P x) →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
        (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, P (p.app _ k)) → P (SSet.coconeApex c)) →
      (∀ ⦃f x z y : C _⦋0⦌⦄ ⦃a : Edge f z⦄ ⦃b : Edge z y⦄ ⦃i : Edge f x⦄ ⦃g : Edge x y⦄
        ⦃h : Edge f y⦄ (τ₁ : Edge.CompStruct a b h) (τ₂ : Edge.CompStruct i g h),
          IsZeroVertex C z → IsPullbackSquare τ₁ τ₂ → P x → P y → P f) →
      ∀ x, P x

end InfinityCat

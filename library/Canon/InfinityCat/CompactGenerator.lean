import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.PresentableCategory

/-!
# Compact generators

An object of a stable cocomplete infinity-category is a compact generator if it is compact and the
smallest full stable subcategory that contains it and is closed under small colimits is the whole
category.

## Main definitions

* `InfinityCat.IsCompactGenerator x`.
-/

universe w u

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- An object `x` of an infinity-category `C` is a *compact generator* if it is compact and every
class of objects that contains it, is closed under colimits of small diagrams and contains the
fibre of every map between two of its objects, contains every object of `C`.

See more: gaitsgory-rozenblyum-vol1 p.101 ; gaitsgory-rozenblyum-vol1 p.92
Convention: a fibre is the corner of a pullback square whose opposite side passes through a zero object; in a stable category closure under colimits and fibres is being a full stable subcategory closed under colimits. Small means w-small and compact means ℵ₀-compact. -/
def IsCompactGenerator {C : SSet.{u}} (x : C _⦋0⦌) : Prop :=
  SSet.IsCardinalCompact.{w} Cardinal.aleph0.{w} x ∧
    ∀ P : C _⦋0⦌ → Prop, P x →
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
        (c : (SSet.coconeSpace p) _⦋0⦌),
          (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (SSet.coconeApex c)) →
      (∀ (a b z y : C _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
        (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
          SSet.IsZeroVertex C z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a) →
      ∀ y, P y

end InfinityCat

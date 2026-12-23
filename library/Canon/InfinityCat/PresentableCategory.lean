import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations

/-!
# Presentable infinity-categories

An infinity-category is presentable if it is cocomplete and accessible.  Cocomplete: every small
diagram has a colimit.  Accessible: the mapping spaces are small and, for some regular cardinal
`κ`, a small set of `κ`-compact objects generates, every object being the colimit of a small
`κ`-filtered diagram of objects of this set.

Infinity-categories are quasicategories, objects are vertices, and small refers to a universe `w`
that need not be the universe of the simplicial set.

## Main definitions

* `InfinityCat.IsPresentable C`: the infinity-category `C` is presentable.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- An infinity-category `C` is presentable if it is cocomplete and accessible.

* Cocomplete: every small diagram in `C` has a colimit.
* Accessible: every mapping space of `C` is weakly equivalent to a small simplicial set, and
  for some regular cardinal `κ` a small set `S` of objects, each of them `κ`-compact, generates
  `C`: every object of `C` is the colimit of a small `κ`-filtered diagram of objects of `S`.

A simplicial set is small if its sets of simplices are `w`-small.

See more: groth-short-course p.37
Convention: small means `w`-small, C : SSet.{u} being of any size; a small diagram is a map from a simplicial set with `w`-small sets of simplices. That C has all small κ-filtered colimits is not said twice: they are among the small colimits. -/
def IsPresentable (C : SSet.{u}) [C.Quasicategory] : Prop :=
  (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C),
      ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c) ∧
    (∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ SSet.homSpace C a b),
      SSet.IsWeakEquivalence f) ∧
    ∃ (κ : Cardinal.{w}) (S : Set (C _⦋0⦌)), κ.IsRegular ∧ Small.{w} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s) ∧
      ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
        (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K ∧
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ SSet.IsColimitCocone c ∧ SSet.coconeApex c = x

end InfinityCat

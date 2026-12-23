/-
Feed cluster transformations as morphisms of the saturated groupoid.
-/
import Canon.Cluster.SaturatedModularGroup

/-!
# The morphism of a feed cluster transformation

A feed cluster transformation is a formal composite of mutations and feed isomorphisms; its class
is a morphism of the saturated cluster modular groupoid `Ĝ`.

## Main definitions

* `Cluster.IsSameMorphism c c'`: two transformations give one morphism of `Ĝ`.
* `Cluster.RepresentsInverse c x`: a transformation from a feed to itself represents the inverse
  of an element of its saturated cluster modular group.
* `Cluster.IsPolygonTransformation i j p f w`: the transformation `(σ_ij ∘ μ_i) ^ (h + 2)` of a
  pair of indices with `ε_ij = -p ε_ji = ± p`.
-/

universe u

open CategoryTheory

namespace Cluster

/-- The group law of the saturated cluster modular group `Γ̂` of a feed, the fundamental group of
the saturated groupoid at that feed: the product `x * y` is the automorphism `y` followed by `x`,
the unit is the identity and the inverse is the inverse automorphism.

See more: fock-goncharov-quantum-dilogarithm p.13
Convention: `x * y` is `y` followed by `x`, composition of automorphisms as functions; the page fixes no order. -/
instance saturatedModularGroup.instGroup (i : IndexedFeed.{u}) : Group (saturatedModularGroup i) :=
  Aut.instGroup _

/-- The feed cluster transformations `c` and `c'` from `f` to `g` represent the same morphism of
the saturated cluster modular groupoid: they are related by the relations that present it.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.4 -/
def IsSameMorphism {f g : IndexedFeed.{u}} (c c' : Quiver.Path f g) : Prop :=
  (Quotient.functor SaturatedRel.{u}).map c = (Quotient.functor SaturatedRel.{u}).map c'

/-- The feed cluster transformation `c` from the feed `i` to itself represents the inverse of the
element `x` of the saturated cluster modular group of `i`.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.37
Convention: the inverse is taken so that operators which compose in the reversed order along transformations multiply as the elements of the group do. -/
def RepresentsInverse {i : IndexedFeed.{u}} (c : Quiver.Path i i)
    (x : saturatedModularGroup i) : Prop :=
  (Quotient.functor SaturatedRel.{u}).map c = x.inv.hom

/-- The feed cluster transformation `w = (σ_ij ∘ μ_i) ^ (h + 2)` of the indices `i ≠ j` of the
feed `f` with `ε_ij = -p ε_ji = ± p`, where `p = 0, 1, 2, 3` and `h = 2, 3, 4, 6` respectively:
it starts at `f` and makes `h + 2` rounds, each the mutation in the direction `i` with the identity
bijection followed by the feed isomorphism of the transposition of `i` and `j`, and `g` is the feed
at which it ends.  That it ends at `f` and is trivial is the relation about it, not part of what
it is.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.37
Convention: both signs are taken, p.13 printing `-p` and p.37 `p`; the relation holds for either. -/
def IsPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I] (i j : I) (p : Fin 4)
    (f g : RationalFeed I) (w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩) : Prop :=
  i ≠ j ∧ f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i) ∧ |f.ε i j| = ((p : ℕ) : ℤ) ∧
    IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f g w

end Cluster

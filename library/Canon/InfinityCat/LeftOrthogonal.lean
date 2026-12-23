import Canon.InfinityCat.TStructure

/-!
# Left orthogonals in stable infinity-categories

## Main definitions

* `InfinityCat.leftOrthogonal`: the connective part that a coconnective part determines.
* `InfinityCat.coconnectiveHeart`: the heart that a coconnective part determines.
* `InfinityCat.IsSimpleIn`: simple objects of a class.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The connective part that a coconnective part `Q` determines: the left orthogonal of the objects
of degree at most `-1`, which are the shifts `y[-1]` of the objects `y` of `Q`.  So `x` belongs to
it if every map from `x` to an object whose suspension lies in `Q` is zero.  The left orthogonal of
any other class `N` is obtained by taking for `Q` the suspensions of its objects.

See more: lurie-ha p.37
See more: bbd-faisceaux-pervers p.31
Convention: `Q` stands for `D≤0`, so this is the left orthogonal of its desuspensions, `D≤-1`, or `D^{≥1}` in cohomological indexing; at most one map means only the zero map; `Q` may be any class of objects of any simplicial set; when it is the coconnective part of a t-structure this is the connective part. -/
def leftOrthogonal (C : SSet.{u}) (Q : Set (C _⦋0⦌)) : Set (C _⦋0⦌) :=
  {x | ∀ y ∈ Q, ∀ y', IsSuspension C y' y → Subsingleton (hoObj x ⟶ hoObj y')}

/-- The heart that a coconnective part `Q` determines: the objects of `Q`, those of degree at most
`0`, that also lie in the connective part, those of degree at least `0`.

See more: lurie-ha p.37
Convention: the t-structure is given by its coconnective part `Q`, which determines the connective part as `leftOrthogonal C Q`; `Q` is any class of objects of any simplicial set; when it is the coconnective part of a t-structure this is the heart. -/
def coconnectiveHeart (C : SSet.{u}) (Q : Set (C _⦋0⦌)) : Set (C _⦋0⦌) :=
  leftOrthogonal C Q ∩ Q

/-- An object `x` of the class `S` is *simple in `S`* if a monomorphism to it among the objects of
`S` is an isomorphism exactly when its source is not zero.

See more: standard textbooks
Convention: `S` is meant to be the objects of an abelian category sitting fully in the homotopy category, such as a heart; a simple object is in particular not zero. -/
def IsSimpleIn (C : SSet.{u}) (S : Set (C _⦋0⦌)) (x : C _⦋0⦌) : Prop :=
  x ∈ S ∧ ∀ m ∈ S, ∀ f : hoObj m ⟶ hoObj x,
    (∀ w ∈ S, Function.Injective fun g : hoObj w ⟶ hoObj m => g ≫ f) →
      (IsIso f ↔ ¬ IsZeroVertex C m)

end InfinityCat

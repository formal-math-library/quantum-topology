/-
Actions of a topological group on the core of a higher category.
-/
import Canon.AlgebraicTopology.Spectrum.THH.CyclicBar
import Canon.HigherCat.Core
import Canon.HigherCat.InftyCategory
import Canon.Topology.Homotopy.Fibration.Transport
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Actions of a topological group on the core of a higher category

Brochier, Jordan and Snyder let a topological group `G` act on the core `C^×` of a higher
category `C`, for instance the orthogonal group on the space of fully dualizable objects, and
they say what such an action is: a map of spaces from the classifying space `BG` to the
classifying space `BAut(C^×)` of the self-equivalences of the core.

* `SSet.GroupActionOnCore.OnSpace G X`: the maps `BG → BAut(X)` for a space `X`, given as a
  simplicial set; they are applied to the points of `BG` and form a space.
* `SSet.GroupActionOnCore G C`: the actions of `G` on the core of the higher category `C`, the
  maps `BG → BAut(C^×)`.
-/

universe u

open CategoryTheory

namespace SSet

/-- The maps of spaces `BG → BAut(X)` for a topological group `G` and a space given as a
simplicial set `X`, with the realisation `|X|` as the space. The self-equivalences `Aut(X)`
are `ContinuousMap.HomotopyAut |X|`: the continuous self-maps of `|X|` that are homotopy
equivalences, multiplied by composition and carrying the compact-open topology. Both
classifying spaces are `Monoid.classifyingSpace`, the realisation of the bar construction, and
a map of spaces is a continuous map; no base point is kept. -/
def GroupActionOnCore.OnSpace (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : SSet.{u}) : Type u :=
  C(Monoid.classifyingSpace G,
    Monoid.classifyingSpace (ContinuousMap.HomotopyAut (SSet.toTop.obj X)))

namespace GroupActionOnCore.OnSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : SSet.{u}}

/-- A map `BG → BAut(X)` is applied to the points of `BG`. -/
instance : FunLike (GroupActionOnCore.OnSpace G X) (Monoid.classifyingSpace G)
    (Monoid.classifyingSpace (ContinuousMap.HomotopyAut (SSet.toTop.obj X))) :=
  inferInstanceAs (FunLike C(_, _) _ _)

/-- A map `BG → BAut(X)` is continuous. -/
protected theorem continuous (a : GroupActionOnCore.OnSpace G X) : Continuous a :=
  ContinuousMap.continuous (show C(_, _) from a)

/-- The maps `BG → BAut(X)` form a space, with the compact-open topology. -/
instance : TopologicalSpace (GroupActionOnCore.OnSpace G X) :=
  inferInstanceAs (TopologicalSpace C(_, _))

end GroupActionOnCore.OnSpace

/-- An action of a topological group `G` on the core `C^×` of a higher category `C`: a map of
spaces `BG → BAut(C^×)`, from the classifying space of the group to the classifying space of
the self-equivalences of the core.

A higher category is an `(∞, n)`-category, for any `n`: an n-uple simplicial space that is an
n-fold complete Segal space, `HigherCat.IsInftyNCategory`. Its core, the maximal
sub-∞-groupoid regarded as a space, is its space of objects
`HigherCat.NUpleSimplicialSpace.core`, the simplicial set at the multi-index `(0, …, 0)`, with
its realisation as the space. The self-equivalences of the core are the continuous self-maps of
that space that are homotopy equivalences, `ContinuousMap.HomotopyAut`, multiplied by
composition and carrying the compact-open topology; both classifying spaces are
`Monoid.classifyingSpace`, the realisation of the bar construction, and a map of spaces is a
continuous map; no base point is kept.

Convention: a higher category is an (∞,n)-category for any n, an n-fold complete Segal space; its core is its space of objects, the level (0,…,0); `Aut` is the monoid of self-homotopy-equivalences of the realised core (compact-open topology) and `B` the thin realisation of the bar construction.

See more: brochier-jordan-snyder-dualizability p.12
See more: brochier-jordan-snyder-dualizability p.12 -/
abbrev GroupActionOnCore (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {n : ℕ} (C : ObjectProperty.FullSubcategory (HigherCat.IsInftyNCategory.{u} (n := n))) :
    Type u :=
  GroupActionOnCore.OnSpace G C.obj.core

end SSet

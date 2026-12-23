import Canon.FactorizationHomology.IntervalAlgebra

/-!
# The isotopy equivalences among the disks in an interval

The disks in an interval `J` form an ordinary category, in which no inclusion of a disk in a larger
one is invertible.  Some of these inclusions can be deformed to a homeomorphism, such as that of an
open interval in a larger open interval.  Inverting them gives the ∞-category of disks in `J`, in
which the embeddings form spaces.

## Main definitions

* `ComparisonTheorems.IntervalModules.isotopyEquivalences J`: the inclusions of disks in `J` that are
  isotopic to a homeomorphism.
-/

universe u

open CategoryTheory SSet Simplicial FactorizationHomology

namespace ComparisonTheorems.IntervalModules

/-- The *isotopy equivalences* among the disks in the interval `J`: the inclusions `U ⊆ V` of
disc-like open subsets of `J` that are isotopic to a homeomorphism.  These are the inclusions for
which every component of `V` contains exactly one component of `U`, and both contain the same end
points of `J`.  An inclusion is an edge of the nerve of the ordinary category of disks in `J`.  That
the two descriptions agree is
`FactorizationHomology.IntervalOp.isIsotopyEquivalence_iff_exists_isotopy`.

See more: ayala-francis-factorization-homology p.12
Convention: the morphisms of the source's subcategory `I_M`, for an interval `M = J`, whose end points are boundary points; described by components instead of by their images in the ∞-category of disks. -/
def isotopyEquivalences (J : Set ℝ) : Set ((nerve (IntervalOp.Disc.{u} J)) _⦋1⦌) :=
  {e | IntervalOp.IsIsotopyEquivalence J (ComposableArrows.left e).down.1
    (ComposableArrows.right e).down.1}

end ComparisonTheorems.IntervalModules

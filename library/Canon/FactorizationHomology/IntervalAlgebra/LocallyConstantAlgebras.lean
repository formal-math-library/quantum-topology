/-
The ∞-category of locally constant algebras on an interval.
-/
import Canon.FactorizationHomology.IntervalLocallyConstant

/-!
# Locally constant algebras on an interval

The disks in an interval `J` form an ordinary coloured operad.  An algebra over it in a symmetric
monoidal ∞-category takes disjoint unions to tensor products, and it is locally constant when it
inverts the isotopy equivalences.  These algebras are the objects of an ∞-category, whose morphisms
are the natural transformations.

## Main definitions

* `ComparisonTheorems.IntervalAlgebra.locallyConstantAlgebras J q`: the ∞-category of locally constant
  algebras on the interval `J` with values in `V`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace ComparisonTheorems.IntervalAlgebra

/-- The ∞-category of *locally constant algebras on the interval `J`* with values in the symmetric
monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`.  Its objects are the maps `T` over
`N(Fin_*)`, from the simplicial set of finite families of disc-like open subsets of `J` to `V`, with
two properties:

* `T` carries coCartesian edges to coCartesian edges, so that disjoint unions go to tensor products
  and the empty set to a unit object;
* `T` is locally constant: it carries the inclusions that are isotopy equivalences to equivalences.

It is the full simplicial subset spanned by these maps in the simplicial set of maps over
`N(Fin_*)`, so that its morphisms are the natural transformations over `N(Fin_*)`.

See more: ayala-francis-factorization-homology p.14 ; ayala-francis-factorization-homology p.17 ; ayala-francis-primer p.21
Convention: the disks in `J` form an ordinary coloured operad, whose isotopy equivalences are inverted by the algebras and not in the operad; `J` is an interval, and for other `J` the formula is kept, no claim made. -/
noncomputable def locallyConstantAlgebras (J : Set ℝ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    [IsSymmetricMonoidal q] : ((ihom (IntervalOp.{u} J).1).obj V).Subcomplex :=
  FunTensor (IntervalOp J).2 q ⊓ fullSubcomplex ((ihom (IntervalOp.{u} J).1).obj V)
    {x | IntervalOp.IsLocallyConstant J ((homVertexEquiv (IntervalOp.{u} J).1 V).symm x)}

end ComparisonTheorems.IntervalAlgebra

/-
The links along which surgery is performed in integral homology 3-spheres: algebraically split
links.
-/
import Canon.Manifold3.FiniteType

/-!
# Algebraically split links

Surgery on an integral homology 3-sphere along a framed link gives an integral homology sphere
again when the link is algebraically split and unit-framed.  The first of the two conditions is
named here for a link `L` with `n` components in a 3-manifold `M`.

## Main definitions

* `DehnSurgery.IsAlgebraicallySplitLink L`: any two different components of `L` have linking
  number zero.

The condition is written out: the loop which runs once along a component has trivial class in
the first homology of the complement of each other component.  It is used in any 3-manifold; in
an integral homology sphere it agrees with the notion `Manifold3.IsAlgebraicallySplit` of
`Canon.Manifold3.FiniteType`, whose loops `Manifold3.componentLoop` it uses.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The link `L` in the 3-manifold `M` is an **algebraically split link**: for every pair of
different components `K` and `K'` of `L` the linking number `lk(K, K')` is zero.

The vanishing of the linking number of `K'` with `K` is read as: `K'` is null-homologous in
the complement of `K`.  In full: for any two different indices `i` and `j`, the loop
`s ↦ L j (2πs)`, which runs once along the component `K' = L j` from its point `L j 0`, has
trivial class in the abelianised fundamental group of the complement of the component
`K = L i`, the first homology of that complement.

See more: habiro-le-unified-simple-lie p.10
See more: habiro-unified-wrt p.5; habiro-le-unified-simple-lie p.10 ; habiro-unified-wrt p.5
Convention: linking number zero is read as: each component is null-homologous in the complement of each other one, homology being the abelianised fundamental group; in the 3-sphere or an integral homology sphere this says `lk(K, K') = 0`; the same condition is used in any 3-manifold. -/
def IsAlgebraicallySplitLink (L : Knot.Link (𝓡 3) M n) : Prop :=
  ∀ (i j : Fin n) (h : i ≠ j),
    Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (Manifold3.componentLoop L h))) = 1

end DehnSurgery

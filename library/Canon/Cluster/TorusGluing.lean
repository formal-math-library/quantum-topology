import Canon.Skein.Cluster.FockGoncharov.Scheme

/-!
# Schemes glued from copies of a split torus along birational maps

A birational map between two copies of the split torus `(G_m)^I` over the integers is given by
the rational functions to which it pulls back the coordinates.  Copies of the torus, one for
each element of a set `V`, are glued along such maps: two copies are identified along the
largest open subset on which the map between them is an isomorphism onto an open subset.  The
result is an integral scheme covered by the copies, which need not be separated.  This file has
the vocabulary for such gluings; the cluster schemes of a seed, glued from the seed tori along
the mutation maps, are in `Canon.Cluster.ClusterSchemes`.

## Main definitions

* `Cluster.CoordinateSeed.torus I`: the split torus `(G_m)^I` over the integers.
* `Cluster.CoordinateSeed.torus.coordinate i`: its coordinate at `i`, a rational function.
* `Cluster.CoordinateSeed.IsTorusGluing root c X ι`: the scheme `X` with the maps `ι` is glued
  from copies of the torus along the birational maps with the coordinates `c`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [DecidableEq I]

variable (I) in
/-- The split torus `(G_m)^I` over the integers: the spectrum of the group ring of the lattice
`ℤ^I`, the ring of Laurent polynomials with integer coefficients in the coordinates. -/
abbrev torus : Scheme.{0} :=
  Spec (CommRingCat.of (AddMonoidAlgebra ℤ (I → ℤ)))

/-- The coordinate of the torus `(G_m)^I` at the index `i`, as a rational function: the
character of the basis vector `e_i` of the lattice `ℤ^I`. -/
def torus.coordinate (i : I) : (torus I).functionField :=
  @algebraMap (AddMonoidAlgebra ℤ (I → ℤ)) (torus I).functionField _ _
    (instAlgebraCarrierFunctionFieldSpec (CommRingCat.of (AddMonoidAlgebra ℤ (I → ℤ))))
    (AddMonoidAlgebra.single (Pi.single i 1) 1)

/-- The scheme `X` with the maps `ι v`, for `v` in `V`, is glued from copies of the torus
`(G_m)^I`, one for each element of `V`, along the birational maps between them with the
coordinates `c`:

* `X` is integral, every `ι v` is an open immersion of the torus, and the images of the `ι v`
  cover `X`;
* the coordinate at `i` of the copy of `v`, a rational function on `X`, is the rational
  function `c v i` on the copy of `root`: this fixes the birational map `φ_{v,w}` from the copy
  of `v` to the copy of `w` through which `ι v` and `ι w` are related;
* the copies are glued along the largest open subsets on which these maps are isomorphisms
  onto open subsets: whenever an open immersion `φ` of a non-empty open subset `U` of the copy
  of `v` into the copy of `w` is the map `φ_{v,w}` on rational functions, the points of `U` and
  their images under `φ` are the same points of `X`. -/
def IsTorusGluing {V : Type} (root : V) (c : V → I → (torus I).functionField) (X : Scheme.{0})
    (ι : V → (torus I ⟶ X)) : Prop :=
  ∃ (_ : IsIntegral X) (_ : ∀ v, IsOpenImmersion (ι v)),
    (⨆ v, (ι v).opensRange = ⊤) ∧
    (∀ v i, ∃ F : X.functionField, (ι v).functionFieldPullback.hom F = torus.coordinate i ∧
      (ι root).functionFieldPullback.hom F = c v i) ∧
    ∀ (v w : V) (U : (torus I).Opens) [Nonempty U] (φ : U.toScheme ⟶ torus I)
      [IsOpenImmersion φ],
      (∀ F : X.functionField,
        φ.functionFieldPullback.hom ((ι w).functionFieldPullback.hom F) =
          U.ι.functionFieldPullback.hom ((ι v).functionFieldPullback.hom F)) →
      U.ι ≫ ι v = φ ≫ ι w

end CoordinateSeed

end Cluster

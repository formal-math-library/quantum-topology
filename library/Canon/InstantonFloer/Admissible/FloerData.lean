/-
Auxiliary data for the instanton homology of admissible bundles.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Auxiliary data for admissible bundles

A closed curve `w` in a closed connected oriented 3-manifold `M` gives an `SO(3)` bundle with `w₂`
dual to `w`, whose gauge transformations are those of determinant one.  The bundle is admissible
if some closed oriented surface meets `w` in an odd number of points; then no flat connection is
reducible.  This is the marked bifold `(M, ∅)` with marking data `(M, w)`, so connections,
perturbations, critical points and trajectories are those of `Canon.InstantonFloer.Webs`.

## Main definitions

* `InstantonFloer.Admissible.FloerData`: an atlas, a metric and a good perturbation for an
  admissible bundle.
* `InstantonFloer.Admissible.FloerData.CriticalClass`: the generators.
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The charts of the atlas are defined on convex sets and carry the standard orientation of
Euclidean space to `o`. -/
def IsPositiveAtlas (o : Manifold.Orientation I M) (A : BifoldAtlas 3 I M (∅ : Set M)) : Prop :=
  ∀ i, Convex ℝ (A.domain i) ∧ ∀ x ∈ A.domain i,
    Manifold.frameSign (o.toFun (A.chart i x)) (fun k => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1

/-- Auxiliary data for the instanton homology `I_*(M)_w` of the 3-manifold `(M, o)` with the bundle
whose `w₂` is dual to `w`.  The manifold is closed, connected and oriented, and the bundle is
admissible: some closed oriented surface meets the closed curve `w` transversely in an odd number
of points.  The data are an atlas of positive charts on convex sets, a Riemannian metric, and a
perturbation, a finite sum of holonomy functions, for which the extended Hessian of every critical
connection is injective, so that all of them are non-degenerate and irreducible, and every
trajectory of index at most five is regular: it is `5`-good.  Regularity in higher dimensions would
change neither the generators nor these trajectories.  For each `m` there are data on the same
charts which are `m`-good, and they give the same homology with the same operators
(`Supplements.InstantonFloer.exists_equiv_homology`).

See more: kronheimer-mrowka-knots-sutures-excision p.39 ; kronheimer-mrowka-unknot-detector p.34 ; kronheimer-mrowka-tait-colorings-instanton p.18
Convention: regularity is `d`-goodness with `d = 5`, as in the source for finite sums of cylinder functions: only up to dimension 5, enough for `∂` and `μ`; no link: no singular set; convex charts frame bundles; determinant-one gauge group: marking `(M, w)`; injective extended Hessians exclude reducibles. -/
structure FloerData (o : Manifold.Orientation I M) (w : Set M) where
  /-- The manifold is Hausdorff. -/
  t2Space : T2Space M
  /-- It is compact. -/
  compactSpace : CompactSpace M
  /-- It has no boundary. -/
  boundarylessManifold : BoundarylessManifold I M
  /-- It is connected. -/
  connectedSpace : ConnectedSpace M
  /-- A surface meets `w` transversely in an odd number of points. -/
  isAdmissible : ∃ R : FibreSurface I M, MeetsOddly R w
  /-- The charts. -/
  atlas : BifoldAtlas 3 I M (∅ : Set M)
  /-- They are positive, on convex sets. -/
  isPositive : IsPositiveAtlas o atlas
  /-- They preserve orientation among themselves. -/
  isOriented : atlas.IsOriented
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The perturbation. -/
  perturbation : Perturbation atlas univ w
  /-- The perturbation is good. -/
  isGood : IsGoodUpTo metric perturbation 5

namespace FloerData

variable {o : Manifold.Orientation I M} {w : Set M} (a : FloerData o w)

/-- The data as data for the bifold with marking `(M, w)`. -/
def toWebData : InstantonWeb.FloerData I (∅ : Set M) univ w where
  atlas := a.atlas
  isOriented := a.isOriented
  convex_domain i := (a.isPositive i).1
  metric := a.metric
  perturbation := a.perturbation
  isGood B f h hf hg c hc :=
    have hc' := a.isGood B f h hf hg c hc
    ⟨hc'.1, fun β hβ b hb d hd => hc'.2 β hβ b hb d (hd.trans (by norm_num))⟩

/-- The generators: the critical connections on bundles with `w₂` dual to `w` up to the gauge
transformations of determinant one. Fix one such bundle; its critical connections modulo the
automorphisms of determinant one are the generators
(`InstantonFloer.Admissible.FloerData.exists_equiv_criticalForms`). There are finitely many
(`InstantonFloer.Admissible.FloerData.finite_criticalClass`), and they are the critical points in
the Sobolev completion (`InstantonWeb.FloerData.exists_equiv_sobolevCriticalSet`).

See more: kronheimer-mrowka-unknot-detector p.31 ; kronheimer-mrowka-knots-sutures-excision p.39
Convention: critical for the perturbed functional: the flat ones if the perturbation is zero; no link: the bifold has no singular set; the gauge group is that of isomorphisms of marked connections, marked on all of `M`. -/
abbrev CriticalClass : Type _ :=
  a.toWebData.CriticalClass

end FloerData

end InstantonFloer.Admissible

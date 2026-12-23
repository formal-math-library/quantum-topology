/-
Tame links of a closed 3-manifold are its piecewise linear links.
-/
import Canon.Knot.Ambient
import Canon.Knot.Polygonal
import Canon.Knot.Stereographic
import Canon.FurtherNotions.TameLink
import Canon.QuantumHyperbolic.DTriangulation
import Canon.TopManifold.Closed
import Canon.TopManifold.ROrientation

/-!
# Tame links and piecewise linear links

Baseilhac and Benedetti take links in a closed oriented 3-manifold to be piecewise linear.  The
library's `QuantumHyperbolic.IsTameLink` asks instead that the components have tubes.  The two
notions agree.
-/

open Metric

universe u

namespace ComparisonTheorems.TameLink

/-- A subset of a closed connected oriented 3-manifold is a finite disjoint union of knots with
tubular neighbourhoods if and only if it is a piecewise linear link, and so a union of edges of
some triangulation of the manifold.  In the 3-sphere the piecewise linear links are the subsets
that are ambient isotopic to a polygonal link.

Catalogue: qt-thm-w-std-bridge-1-15-is-tame-link
Convention: the 3-sphere is the unit sphere of Euclidean 4-space, to which polygonal links of Euclidean 3-space are carried by the inverse stereographic projection.
First proved or stated (we believe): Bing (1954), Locally tame sets are tame; Moise (1954), Affine structures in 3-manifolds VIII. -/
theorem isTameLink_iff_isPLLink :
    (∀ {W : Type u} [TopologicalSpace W] [ConnectedSpace W], TopManifold.IsClosedManifold 3 W →
      ∀ (_μ : TopManifold.ROrientation ℤ 3 W) (L : Set W),
        QuantumHyperbolic.IsTameLink L ↔ IsPLLink L) ∧
    ∀ L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPLLink L ↔ ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3))),
        Knot.IsPolygonalLink P n ∧ Knot.AmbientIsotopic L (Knot.stereoInv '' P) :=
  sorry

end ComparisonTheorems.TameLink

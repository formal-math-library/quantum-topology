/-
Menasco's theorems on alternating links: statements.
-/
import Canon.Diagram.Prime
import Canon.Diagram.Reduced
import Canon.Knot.Alternating
import Canon.Knot.Hyperbolic
import Canon.Knot.PrimeLink
import Canon.Knot.SplitLink
import Canon.Knot.Tube
import Canon.Knot.TwoStrandTorusLink
import Canon.Manifold3.EssentialTorus

/-!
# Menasco's theorems on alternating links

A connected reduced alternating diagram shows that its link is non-split, and shows whether the
link is prime.  The exterior of a prime non-split alternating link contains no essential torus,
and its complement is hyperbolic unless the link is a two-strand torus link.

Links are smooth.  A link of the 3-sphere is, up to isotopy, a link of `ℝ³`, the sphere minus a
point, and it is given here in this form; its exterior, and primeness, are those of its image
`L.toSphere` in the sphere.
-/

open scoped Manifold

namespace Knot

/-- **Connected reduced alternating diagrams give non-split links.**  If a link has a diagram that
is connected, reduced (no crossing is nugatory) and alternating, then it is non-split.

Convention: smooth category; a link of S³ is given, up to isotopy, as a link L of ℝ³ = S³ minus a point (its image is L.toSphere); diagrams are codes of planar projections, the plane completed to S²; a splitting sphere is, up to isotopy, a round sphere.

Catalogue: qt-thm-w-alternating-links-with-connected-reduced-diagram
First proved or stated (we believe): Aumann (1956), Asphericity of alternating knots. -/
theorem not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating) :
    ¬L.IsSplitLink :=
  sorry

/-- **Primeness is visible in reduced alternating diagrams.**  Let `D` be a connected, reduced,
alternating diagram, with at least one crossing, of a link `L`.  Then `L` is prime and non-split
if and only if the diagram `D` is prime.

Primeness of the link is that of its image in the 3-sphere: it is not a trivial link with one or
two components, and in every decomposition as a connected sum one summand is an unknot.

Convention: smooth category; a link of S³ is given, up to isotopy, as L in ℝ³ = S³ minus a point (image L.toSphere); diagrams are codes of planar projections; spheres splitting L are round up to isotopy, those meeting it in two points are read as connected-sum decompositions.

Catalogue: qt-thm-w-primeness-of-links-with-reduced-alternating-diag
First proved or stated (we believe): Menasco (1984), Closed incompressible surfaces in alternating knot and link complements. -/
theorem isPrime_and_not_isSplitLink_iff_isPrime_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : Diagram.PD) (o : D.Orientation)
    (hD : D.IsDiagramOf o L) (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating)
    (hx : 0 < D.numCrossings) :
    (L.toSphere.IsPrime ∧ ¬L.IsSplitLink) ↔ D.IsPrime :=
  sorry

/-- **Menasco's atoroidality theorem.**  Let `L` be an alternating, non-split, prime link with at
least one component.  Then the exterior of `L` in the 3-sphere, taken with any tubular
neighbourhood of `L`, contains no essential torus: no incompressible torus in its interior that
is not parallel to its boundary.

The trivial knot counts as prime here, as it does when primeness asks only that each sphere
meeting the link in two points bounds a ball with an unknotted arc; it is allowed by the second
alternative in the hypothesis, as `Knot.Link.IsPrime` excludes it.

Convention: smooth category; a link of S³ is given, up to isotopy, as L in ℝ³ = S³ minus a point (image L.toSphere); diagrams are codes of planar projections; spheres splitting L are round up to isotopy, those meeting it in two points are read as connected-sum decompositions.

Catalogue: qt-thm-w-menasco-s-atoroidality-theorem-for-alternating-l
First proved or stated (we believe): Menasco (1984), Closed incompressible surfaces in alternating knot and link complements. -/
theorem not_exists_isEssentialTorus_exterior_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink)
    (hp : L.toSphere.IsPrime ∨ L.UnorientedEquivalent (trivialLink n))
    (T : Tube L.toSphere) : ¬∃ S : Set ↥T.exterior, Manifold3.IsEssentialTorus S :=
  sorry

/-- **Menasco's hyperbolicity theorem.**  Let `L` be an alternating, non-split, prime link with at
least one component that is not a `(2, m)` torus link for any integer `m`.  Then `L` is
hyperbolic: its complement in the 3-sphere carries a complete hyperbolic structure of finite
volume.

The trivial knot is a two-strand torus link, so it makes no difference here that
`Knot.Link.IsPrime` excludes it.

Convention: smooth category; a link of S³ is given, up to isotopy, as L in ℝ³ = S³ minus a point (image L.toSphere); diagrams are codes of planar projections; spheres splitting L are round up to isotopy, those meeting it in two points are read as connected-sum decompositions.

Catalogue: qt-thm-w-menasco-s-hyperbolicity-theorem-for-alternating
First proved or stated (we believe): Menasco (1984), Closed incompressible surfaces in alternating knot and link complements. -/
theorem isHyperbolic_of_isAlternating_of_not_isTwoStrandTorusLink {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hL : L.IsAlternating)
    (hs : ¬L.IsSplitLink) (hp : L.toSphere.IsPrime) (ht : ¬L.toSphere.IsTwoStrandTorusLink) :
    L.toSphere.IsHyperbolic :=
  sorry

end Knot

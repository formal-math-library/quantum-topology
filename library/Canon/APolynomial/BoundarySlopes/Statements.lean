/-
The sides of the Newton polygon of the A-polynomial of a knot give boundary slopes.
-/
import Canon.APolynomial
import Canon.Algebra.NewtonPolygon
import Canon.Algebra.Slope
import Canon.BruhatTits.Tree
import Canon.CharacterVariety.Character
import Canon.CharacterVariety.IdealPoint
import Canon.Knot.PeripheralPair
import Canon.Manifold3.EssentialSystem
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TreeAction
import Canon.Slope.BoundarySlope

/-!
# Boundary slopes from the Newton polygon of the A-polynomial

The statement of the theorem of Cooper, Culler, Gillet, Long and Shalen that every side of the
Newton polygon of the A-polynomial of a knot gives an essential surface in the knot exterior whose
boundary slope is the slope of the side, the surface being the one that Culler and Shalen
associate to an ideal point of a curve of characters, through a curve of representations lying
over it.  The ideal point belongs to the side: the eigenvalues on the peripheral elements map a
curve over it to the zero set of the A-polynomial and take a point over it to a point at infinity
of that side, and the peripheral elements whose trace functions are regular at it are those in
the direction of the side.

The knot exterior `M` is the exterior `T.exterior` of a zero-framed tube `T` of the knot that
preserves orientation, a subset of the 3-sphere with the subspace topology; the parallel of such
a tube is the longitude and its meridian is the meridian of the knot, and slopes on the boundary
torus are read in the coordinates of the tube.  The A-polynomial is that of the knot,
`Knot.IsAPolynomial`; the trace functions at the ideal point are those of two elements of the
fundamental group of `M` that the inclusion of `M` in the complement of the knot carries to a
meridian and the longitude of the knot.
-/

open scoped Manifold

namespace APolynomial

/-- **Boundary slopes from the Newton polygon of the A-polynomial.**  Let `K` be a knot in the
3-sphere and let `M` be the exterior of `K` for a zero-framed tube `T` that preserves the standard
orientation of the 3-sphere, with base point `b`.  Let `μ` and `ℓ` be elements of `π₁(M, b)` that
the inclusion of `M` in the complement of `K` carries to a peripheral pair of the group of `K`:
a meridian and the longitude.  The inclusion is the only map of `M` into the complement that
fixes every point, so this is a condition on `μ` and `ℓ` alone.
Then `K` has an A-polynomial, the variable `X 0` recording the eigenvalue on the longitude and
`X 1` that on the meridian, and for every A-polynomial `A` of `K` and every side of the Newton
polygon of `A`, say the segment from `u` to `v`,
there are an irreducible curve `C` in the character variety of `π₁(M, b)` with an ideal
point `x'` at which the trace function of `ℓ ^ i * μ ^ j` is regular exactly when the vector
`(i, j)` is parallel to the side, a map `(l, m)` to the zero set of `A` from a curve over `C`
(two nonzero elements of an extension field `L` of the function field of `C` with `A(l, m) = 0`)
which gives the trace functions of the peripheral elements, that of `ℓ ^ i * μ ^ j` being
`l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹`, and which sends a place `O` over `x'` to the side: of the
monomials of `A` those at `u` and at `v` are the largest at `O`, a lift `(D, y)` of `(C, x')` to the representation variety,
so that `y` is an ideal point of the curve `D` of representations, and an essential
surface `F` in `M` associated to the action of `π₁(M, b)` on the tree of `SL₂` over the function
field of `D` for the valuation ring of `y`, such that the fundamental group of each component of
`F` injects into that of `M` and `F` has boundary slope `p / q` on the boundary torus, where
`p / q` is the slope of the side from `u` to `v`: the increment of the exponent of `X 1` divided
by that of `X 0`.  The number `p / q` is written as the slope of the segment from the origin to
the lattice point `(q, p)`, the exponents of the class `ℓ ^ q * μ ^ p` of a boundary curve.

A surface is associated to the action when the fundamental group of each component of its
complement fixes a vertex of the tree and that of each component of the surface fixes an edge
(Culler and Shalen, Proposition 2.3.1; `Manifold3.HasFixedVerticesAndEdges`); such a surface is
not unique.  The surface may have
several components, each incompressible with injective fundamental group, none a 2-sphere or
parallel into the boundary.

Catalogue: qt-prop-newton-polygon-of-the-a-polynomial-detects-boundary-slopes
Convention: a boundary curve homologous to `p` meridians plus `q` longitudes has slope `p / q` (longitude `0`, meridian `∞`); a surface is associated to the ideal point when it has fixed vertices and edges for the action on its tree, as in Culler–Shalen's Proposition 2.3.1; it need not be connected or unique; the ideal point is tied to the side by the eigenvalue map to the zero set of `A`, at whose point the monomials at the ends of the side are the largest, and by the peripheral trace functions that are regular there; the eigenvalues live over an extension of the function field, as only their symmetrisations are functions of the character.
First proved or stated (we believe): Cooper, Culler, Gillet, Long, Shalen (1994), Plane curves associated to character varieties of 3-manifolds. -/
theorem exists_isIdealPoint_hasBoundarySlope_of_isNewtonSide
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (b : ↥T.exterior)
    (μ ℓ : FundamentalGroup ↥T.exterior b)
    (hμℓ : ∃ f : C(↥T.exterior, ↥K.complement),
      (∀ y : ↥T.exterior,
        ((f y : ↥K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y) ∧
      Knot.IsPeripheralPair K (FundamentalGroup.map f b μ) (FundamentalGroup.map f b ℓ)) :
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A) ∧
      ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A →
        ∀ u v : ℤ × ℤ, A.IsNewtonSide u v →
          ∃ (C : AlgebraicSet.Curve
              (CharacterVariety.characterCoordinateRing (FundamentalGroup ↥T.exterior b)))
            (x' : AlgebraicSet.Place ℂ C.functionField)
            (D : AlgebraicSet.Curve
              (CharacterVariety.coordinateRing (FundamentalGroup ↥T.exterior b)))
            (y : AlgebraicSet.Place ℂ D.functionField) (F : Set ↥T.exterior),
            C.IsIdealPoint x' ∧
            (∀ i j : ℤ, CharacterVariety.curveTrace C (ℓ ^ i * μ ^ j) ∈ x'.ring ↔
              i * (v.2 - u.2) = j * (v.1 - u.1)) ∧
            (∃ (L : Type) (_ : Field L) (φ : C.functionField →+* L) (O : ValuationSubring L)
              (l m : L),
              O.comap φ = x'.ring ∧ l ≠ 0 ∧ m ≠ 0 ∧ MvPolynomial.aeval ![l, m] A = 0 ∧
              (∀ i j : ℤ, φ (CharacterVariety.curveTrace C (ℓ ^ i * μ ^ j)) =
                l ^ i * m ^ j + (l ^ i * m ^ j)⁻¹) ∧
              ∀ e ∈ A.support, l ^ ((e 0 : ℤ) - u.1) * m ^ ((e 1 : ℤ) - u.2) ∈ O ∧
                l ^ ((e 0 : ℤ) - v.1) * m ^ ((e 1 : ℤ) - v.2) ∈ O) ∧
            CharacterVariety.IsLift D y C x' ∧ D.IsIdealPoint y ∧
            Manifold3.IsEssentialSystem F ∧
            Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) b
              (CharacterVariety.curveTautologicalRep D) F ∧
            Manifold3.IsPi1Injective F ∧
            ∃ p q : ℤ, T.HasBoundarySlope (Manifold.sphereOrientation 3) F p q ∧
              Slope.ofSegment (0, 0) (q, p) = Slope.ofSegment u v := sorry

end APolynomial

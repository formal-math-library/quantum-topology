/-
Detection of the unknot by the coloured Jones polynomials, under the growth rate conjecture:
statement.
-/
import Canon.Diagram.Presents
import Canon.Knot.Framing
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.LinkPoly.ColoredJones
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.OrientedSurgery
import Canon.SU2Rep.GrowthExponent
import Canon.WRT.Normalized

/-!
# The growth rate conjecture and the detection of the unknot

Andersen observed that two conjectural statements together imply that the coloured Jones
polynomials detect the unknot.

* The first is the statement of the programme of Kronheimer and Mrowka: the fundamental group of
  the manifold obtained by `+1` surgery on a non-trivial knot in the 3-sphere has a non-trivial
  homomorphism to `SU(2)`.
* The second is the growth rate conjecture in its sharp form, for integral homology spheres: the
  absolute value of the quantum `SU(2)` invariant `Z_r(Y)`, normalised by `Z_r(S¹ × S²) = 1`,
  grows exactly like `r ^ d(Y)`, where `d(Y)` is half of the largest generic value of `h¹ - h⁰`
  on the irreducible components of `Hom(π₁(Y), SU(2))`: the number `SU2Rep.halfGenericMax` of
  the set of all homomorphisms from the fundamental group of `Y` to `SU(2)`.

The surgery formula writes `Z_r` of the surgered manifold through the coloured Jones polynomials
of the knot, and `d` of the 3-sphere is `-3/2`, while `d ≥ 0` for a manifold whose group has an
irreducible representation in `SU(2)`.
-/

open scoped Manifold ContDiff

namespace JonesUnknot

/-- Conditional detection of the unknot by the coloured Jones polynomials (Andersen).  Suppose
two things.

First, whenever `K` is a non-trivial knot in the 3-sphere and `(M, oM)` is obtained from the
3-sphere, with its standard orientation, by Dehn surgery along `K` with coefficient `+1`, the
coefficient being read in a zero-framed tube `T` around `K`, the fundamental group of `M`, at
any base point, has a non-trivial homomorphism to `SU(2)`.

Second, the growth rate conjecture holds in its sharp form for integral homology spheres: for
every closed oriented integral homology 3-sphere `(Y, o)`, with `d` half of the largest generic
value of `h¹ - h⁰` on the irreducible components of the set of all homomorphisms from its
fundamental group to `SU(2)`, and for every sequence `Z` whose terms `Z r`, `r ≥ 3`, are the
values of the quantum `SU(2)` invariant of `(Y, o)` in Witten's normalisation, the sequence
`|Z r| / r ^ d` is bounded and does not tend to `0` as `r` tends to infinity.

Then the coloured Jones polynomials detect the unknot.  Let `K` be a knot in the 3-sphere.  Both
`K` and the unknot have diagrams.  If `K` is the unknot, that is isotopic to the standard
unknotted circle of the 3-sphere, then for every `N ≥ 1` the `N`-th coloured Jones polynomial of
`K` is that of the unknot: the polynomial computed from any diagram of `K` is the polynomial
computed from any diagram of the unknot.  Conversely, if for every `N ≥ 1` the `N`-th coloured
Jones polynomial computed from some diagram of `K` is the one computed from some diagram of the
unknot, then `K` is the unknot.

First proved or stated (we believe): Andersen (2002), Problems on invariants of knots and 3-manifolds.
Catalogue: qt-prop-growth-rate-conjecture-kronheimer-mrowka-program-and-detecti -/
theorem isotopic_unknot_iff_coloredJones_eq_of_growthRate
    (hsurgery : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ¬ K.IsotopicB Knot.unknot.toSphere →
      ∀ T : Knot.Tube K, T.IsZeroFramed →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
          (fun _ => 1) oM →
        ∀ x : M, ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ, ρ ≠ 1)
    (hgrowth : ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y),
        Manifold3.IsIntegralHomologySphere (𝓡 3) Y →
        ∀ (y : Y) (Z : ℕ → ℂ), (∀ r : ℕ, 3 ≤ r → WRT.IsWittenValue r Y o (Z r)) →
          Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
              (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ SU2Rep.halfGenericMax
                (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
            ¬ Filter.Tendsto
              (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ SU2Rep.halfGenericMax
                (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ)))
              Filter.atTop (nhds 0))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      (∃ (P' : Diagram.PD) (o' : P'.Orientation),
        P'.IsDiagramOfSphere o' Knot.unknot.toSphere) ∧
      (K.IsotopicB Knot.unknot.toSphere →
        ∀ N : ℕ, 1 ≤ N → ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          ∀ (P' : Diagram.PD) (o' : P'.Orientation),
            P'.IsDiagramOfSphere o' Knot.unknot.toSphere →
              LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) ∧
      ((∀ N : ℕ, 1 ≤ N → ∃ (P : Diagram.PD) (o : P.Orientation) (P' : Diagram.PD)
          (o' : P'.Orientation), P.IsDiagramOfSphere o K ∧
            P'.IsDiagramOfSphere o' Knot.unknot.toSphere ∧
              LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) →
        K.IsotopicB Knot.unknot.toSphere) :=
  sorry

end JonesUnknot

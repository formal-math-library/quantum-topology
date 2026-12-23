/-
Statement of Thurston's classification of the hyperbolic Dehn surgeries on the figure-eight knot.
-/
import Canon.Hyperbolic.Manifold
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.Knot.Framing
import Canon.Manifold3.DehnSurgery
import Mathlib.RingTheory.Coprime.Basic

/-!
# Dehn surgery on the figure-eight knot: statement

The figure-eight knot in the 3-sphere is any knot isotopic to `Knot.figureEight.toSphere`. The
surgery coefficients `(μ, λ)` are measured in a tubular neighbourhood `T` of the knot whose
parallel is the null-homologous longitude (`Knot.Tube.IsZeroFramed`), and the surgered manifold is
any space `X` with `Manifold3.IsDehnSurgery T (fun _ => μ) (fun _ => λ) X`: the curve `μ` times
the meridian plus `λ` times the longitude bounds a disc of the new solid torus.

* `Hyperbolic.figureEight_dehnSurgery_hyperbolic_iff`: such a manifold has a hyperbolic structure
  exactly when `(|μ|, |λ|)` is not one of `(1, 0)`, `(0, 1)`, `(1, 1)`, `(2, 1)`, `(3, 1)`,
  `(4, 1)`.
-/

open scoped Manifold

namespace Hyperbolic

universe u

/-- **Dehn surgery on the figure-eight knot.** Let `K` be a figure-eight knot in the 3-sphere,
`T` a tubular neighbourhood of `K` whose parallel is null-homologous in the complement of `K`,
and `μ`, `l` coprime integers. A space `X` obtained from the 3-sphere by removing the open
tubular neighbourhood and gluing a solid torus back, so that its meridian is glued onto the curve
running `μ` times along the meridian and `l` times along the parallel of `T`, has a complete
hyperbolic structure if and only if `(|μ|, |l|)` is none of the six pairs `(1, 0)`, `(0, 1)`,
`(1, 1)`, `(2, 1)`, `(3, 1)`, `(4, 1)`.

Catalogue: qt-thm-thurston-s-hyperbolic-dehn-surgery-theorem-for-the-figure-ei
Convention: meridian and longitude are the meridian and the parallel of a tubular neighbourhood whose parallel is null-homologous in the knot complement; pairs are taken up to the signs of both entries through absolute values; a hyperbolic structure on the closed surgered manifold is a complete one.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds. -/
theorem figureEight_dehnSurgery_hyperbolic_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (μ l : ℤ) (hcop : IsCoprime μ l) (X : Type u) [TopologicalSpace X]
    (hX : Manifold3.IsDehnSurgery T (fun _ => μ) (fun _ => l) X) :
    Nonempty (CompleteStructure X) ↔
      (μ.natAbs, l.natAbs) ∉
        ({(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Set (ℕ × ℕ)) := sorry

end Hyperbolic

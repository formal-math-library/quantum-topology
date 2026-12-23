import Canon.EulerStructure.ChargeChernClass
import Canon.Manifold3.RationalHomologySphere
import Canon.Manifold.LinkingForm
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Common vocabulary for the GPPV statement

Abbreviations shared by the proof of `Manifold3.exists_series_sum_radialLimit_eq_wrt`.

* `ConjectureProofs.GPPV.H1 M`: the first singular homology with integer coefficients.
* `ConjectureProofs.GPPV.Euler M`: the smooth Euler structures of a closed three-manifold.
* `ConjectureProofs.GPPV.HasChargeClass o σ h`: some charge presents `σ` with Chern class `h`.
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.GPPV

universe u

/-- The first singular homology group with integer coefficients. -/
abbrev H1 (M : Type u) [TopologicalSpace M] : Type u :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The smooth Euler structures of a three-manifold without boundary. -/
abbrev Euler : Type u := SmoothEulerStructure (𝓡 3) M

variable {M}

/-- Some charge on a surgery link presents the structure `σ` with the Chern class `h`. -/
abbrev HasChargeClass (o : Manifold.Orientation (𝓡 3) M) (σ : Euler M) (h : H1 M) : Prop :=
  ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (k : Fin n → ℤ), Manifold3.IsChargeChernClass o Tb φ k σ h

end ConjectureProofs.GPPV

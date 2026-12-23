/-
The inversion relation for the Stokes matrices of a hyperbolic knot: statement.
-/
import Canon.Knot.Hyperbolic
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.TriangulationDatum
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.LaurentSeries

/-!
# Relations between the two Stokes matrices of a hyperbolic knot

The transseries at the critical points of the state integral of a hyperbolic knot are expected to
be resurgent.  Their Stokes constants are collected in two matrices of series, `S⁺` for the upper
and `S⁻` for the lower half of the Borel plane, which Garoufalidis, Gu and Mariño expect to
determine each other.

* `FurtherTheorems.StokesMatrices.transpose_upper_mul_lower`: the inversion relation.
-/

open scoped Manifold Matrix

namespace FurtherTheorems.StokesMatrices

open Classical in
/-- **The inversion relation** (conjecture of Garoufalidis, Gu and Mariño).  For a hyperbolic knot
let `Φ` be the vector of the transseries `Φ_σ` at the critical points `σ` of the state integral of
a triangulation that carries the complete hyperbolic structure.  These are the critical points of
the integrand, two for the knot `4₁`; the trivial flat connection does not belong to them.  Let `Φ`
be resurgent, and let `S` be its Stokes constants.  The critical points are finitely many, and there
are matrices `S⁺(q)` and `S⁻(q)` of Laurent series in one variable `q` such that, for
`q̃ = exp (-2 π i / τ)`, the Stokes automorphism of `Φ` across the upper half-plane is `S⁺(q̃)` and
that across the lower half-plane is `S⁻(q̃⁻¹)`.  They satisfy `S⁺(q)ᵀ S⁻(q) = 1`.
Another sign of a square root or another lift of a volume conjugates `S⁺(q)` by a diagonal matrix
and `S⁻(q)` by its inverse, so the relation does not depend on them.

As in the source, the critical values are labelled by `σ` and an integer.  A singular point in the
Borel plane then belongs to one transseries, and the Stokes constants are determined.  If critical
values coincide, as for `7₄`, where a symmetry of the knot exchanges critical points, the jumps fix
only sums of constants.

Catalogue: qt-thm-w-part-resurgence-quantum-knot-invariants-1
See more: ggm-resurgent-structure-quantum p.4
Convention: resurgence: `S` exists; `hV`: the critical values are labelled by `σ` and an integer, as in GGM (p. 3; not for `7₄`, where they define no Stokes constants); `T`: any ideal triangulation with non-degenerate shapes, as each hyperbolic knot has; `det B ≠ 0`; `σ`: neither trivial nor degenerate. -/
theorem transpose_upper_mul_lower
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) (N : Knot.Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior)
    (L : T.CuspLoop) (hL : N.IsMeridianLoop T L) (D : NeumannZagierDatum T.Tet)
    (hD : T.IsNeumannZagierDatum L D) (hgeom : T.IsGeometricShape D.z)
    (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) (hF : D.IsSolutionFamily F)
    (hV : ∀ σ σ' k, F.singularPoint σ σ' k = 0 → σ = σ')
    (S : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints → ℤ → ℂ)
    (hS : F.IsStokesData S) :
    ∃ (_ : Fintype D.nondegenerateCriticalPoints)
      (Splus Sminus : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints
        (LaurentSeries ℂ)),
      (∀ σ σ' n, (Splus σ σ').coeff n = F.upperStokesMatrix S σ σ' n) ∧
        (∀ σ σ' n, (Sminus σ σ').coeff n = F.lowerStokesMatrix S σ σ' (-n)) ∧
          Splusᵀ * Sminus = 1 :=
  sorry

end FurtherTheorems.StokesMatrices

/-
The Stokes matrices of a hyperbolic knot are determined by their constant terms and two fundamental
solutions: statement.
-/
import Canon.Knot.Hyperbolic
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.TriangulationDatum
import Canon.FurtherTheorems.StateIntegral

/-!
# Stokes matrices and their constant terms

Garoufalidis, Gu and Mariño expect that the Stokes matrices of a hyperbolic knot are known as soon
as one knows two fundamental solutions of the q-difference equations of its state integral, up to
matrices of numbers, which are the constant terms.

* `FurtherTheorems.StokesDetermination.stokesMatrices_determined`: the Stokes matrices are determined
  by their constant terms and two fundamental solutions.
-/

open FurtherTheorems.StateIntegral

open scoped Manifold Matrix

namespace FurtherTheorems.StokesDetermination

open Classical in
/-- **The Stokes matrices are uniquely determined by their constant terms and a pair of fundamental
solutions** (conjecture of Garoufalidis, Gu and Mariño).  For a hyperbolic knot let `Φ` be the
vector of the transseries at the critical points of the state integral of a triangulation that
carries the complete hyperbolic structure, resurgent with Stokes constants `S`.  The critical points
are those of the integrand, two for the knot `4₁`; the trivial flat connection does not belong to
them.  There are two fundamental solutions `W` and `W'` of the pair of linear q-difference equations
of the state integral, written as matrices with a row for each critical point, such that `S⁺(q)` is
the only matrix of power series of the form `W'(q) c W(q)ᵀ`, with a matrix `c` of numbers, that has
the constant term `S⁺(0)`.  In the same way `S⁻(q)` is determined by `S⁻(0)`, with `W` and `W'`
exchanged.  The entries of a row are the values of the solutions at one integral combination of the
parameters, and the lifts `μ` of the volumes are such that `S⁺` and `S⁻` consist of power series.
If the triangulation has a strict angle structure, then its state integral converges; every
hyperbolic knot has such triangulations.

As in the source, the critical values are labelled by `σ` and an integer.  A singular point in the
Borel plane then belongs to one transseries, and the Stokes constants are determined.  If critical
values coincide, as for `7₄`, where a symmetry of the knot exchanges critical points, the jumps fix
only sums of constants.

Catalogue: qt-thm-w-part-resurgence-quantum-knot-invariants-2
See more: ggm-resurgent-structure-quantum p.4
See more: ggm-resurgent-structure-quantum p.6
Convention: `S`: the only `W' c Wᵀ` with this constant term, for a pair like the source's (p. 6; other bases differ by q-series); resurgence: `S` exists; `hV`: critical values labelled by `σ` and an integer (p. 3; not for `7₄`); `T`: any ideal triangulation with non-degenerate shapes; `det B ≠ 0`. -/
theorem stokesMatrices_determined
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) (N : Knot.Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior)
    (L : T.CuspLoop) (hL : N.IsMeridianLoop T L) (D : NeumannZagierDatum T.Tet)
    (hD : T.IsNeumannZagierDatum L D) (hgeom : T.IsGeometricShape D.z)
    (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) (hF : D.IsSolutionFamily F)
    (hV : ∀ σ σ' k, F.singularPoint σ σ' k = 0 → σ = σ')
    (S : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints → ℤ → ℂ)
    (hS : F.IsStokesData S) :
    ∃ (r : ℕ) (W W' : Fin r → (T.Tet → ℤ) → LaurentSeries ℂ)
      (a b a' b' : D.nondegenerateCriticalPoints → (T.Tet → ℤ) →₀ ℤ)
      (Splus Sminus : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints
        (PowerSeries ℂ)) (μ : D.nondegenerateCriticalPoints → ℤ),
      let rows (W : Fin r → (T.Tet → ℤ) → LaurentSeries ℂ)
          (a : D.nondegenerateCriticalPoints → (T.Tet → ℤ) →₀ ℤ) :
          Matrix D.nondegenerateCriticalPoints (Fin r) (LaurentSeries ℂ) :=
        Matrix.of fun σ i => Finsupp.linearCombination ℤ (W i) (a σ)
      IsFundamentalPair D W W' ∧
        (∀ σ σ' n, (Splus σ σ' : LaurentSeries ℂ).coeff (n + μ σ - μ σ') =
          F.upperStokesMatrix S σ σ' n) ∧
        (∀ σ σ' n, (Sminus σ σ' : LaurentSeries ℂ).coeff (n + μ σ' - μ σ) =
          F.lowerStokesMatrix S σ σ' (-n)) ∧
        (∀ M : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints (PowerSeries ℂ),
          M = Splus ↔ M.map PowerSeries.constantCoeff = Splus.map PowerSeries.constantCoeff ∧
            ∃ c : Matrix (Fin r) (Fin r) ℂ,
              M.map (HahnSeries.ofPowerSeries ℤ ℂ) =
                rows W' a * c.map HahnSeries.C * (rows W b)ᵀ) ∧
        ∀ M : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints (PowerSeries ℂ),
          M = Sminus ↔ M.map PowerSeries.constantCoeff = Sminus.map PowerSeries.constantCoeff ∧
            ∃ c : Matrix (Fin r) (Fin r) ℂ,
              M.map (HahnSeries.ofPowerSeries ℤ ℂ) =
                rows W a' * c.map HahnSeries.C * (rows W' b')ᵀ :=
  sorry

end FurtherTheorems.StokesDetermination

/-
The Stokes matrices of a hyperbolic knot as bilinear functions of fundamental solutions: statement.
-/
import Canon.Knot.Hyperbolic
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.TriangulationDatum
import Canon.FurtherTheorems.StateIntegral

/-!
# The Stokes matrices of a hyperbolic knot and the q-difference equations of its state integral

The state integral of a triangulated hyperbolic knot satisfies linear q-difference equations in two
families of integer parameters, and in the quadrant `0 < arg b < π / 2` it is a bilinear function
of a fundamental solution at `q` and one at `q⁻¹`.  Garoufalidis, Gu and Mariño expect the same of
the Stokes matrices of its transseries.

* `FurtherTheorems.StateIntegral.stokesMatrices_bilinear`: the Stokes matrices are bilinear in the two
  fundamental solutions.
-/

open Complex

open scoped Manifold Real

namespace FurtherTheorems.StateIntegral

open Classical in
/-- **The Stokes matrices are bilinear functions of two fundamental solutions** (conjecture of
Garoufalidis, Gu and Mariño).  For a hyperbolic knot let `Φ` be the vector of the transseries at the
critical points of the state integral of a triangulation that carries the complete hyperbolic
structure, resurgent with Stokes constants `S`, and let `S⁺(q)` and `S⁻(q)` be its Stokes matrices.
The critical points are those of the integrand, two for the knot `4₁`; the trivial flat connection
does not belong to them.  There are two fundamental solutions `W` and `W'` of the pair of linear
q-difference equations of the state integral such that every entry of `S⁺(q)` and of `S⁻(q)` is a
linear combination, with constant coefficients, of products of a value of `W` and a value of `W'`.
No relation between the number of critical points and the order of the equations is assumed.  The
coefficient of `q^n` in `S⁻(q)` is that of `q̃^(-n)` in the Stokes automorphism, and another lift of
the volumes multiplies the entries by powers of `q`.  If the triangulation has a strict angle
structure, then its state integral converges; every hyperbolic knot has such triangulations.

As in the source, the critical values are labelled by `σ` and an integer.  A singular point in the
Borel plane then belongs to one transseries, and the Stokes constants are determined.  If critical
values coincide, as for `7₄`, where a symmetry of the knot exchanges critical points, the jumps fix
only sums of constants.

Catalogue: qt-thm-w-part-resurgence-quantum-knot-invariants-3
See more: ggm-resurgent-structure-quantum p.4
Convention: resurgence: `S` exists; `hV`: the critical values are labelled by `σ` and an integer, as in GGM (p. 3; not for `7₄`, where they define no Stokes constants); `T`: any ideal triangulation with non-degenerate shapes, as each hyperbolic knot has; `det B ≠ 0`; `σ`: neither trivial nor degenerate. -/
theorem stokesMatrices_bilinear
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) (N : Knot.Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior)
    (L : T.CuspLoop) (hL : N.IsMeridianLoop T L) (D : NeumannZagierDatum T.Tet)
    (hD : T.IsNeumannZagierDatum L D) (hgeom : T.IsGeometricShape D.z)
    (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) (hF : D.IsSolutionFamily F)
    (hV : ∀ σ σ' k, F.singularPoint σ σ' k = 0 → σ = σ')
    (S : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints → ℤ → ℂ)
    (hS : F.IsStokesData S) :
    ∃ (r : ℕ) (W W' : Fin r → (T.Tet → ℤ) → LaurentSeries ℂ)
      (Splus Sminus : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints
        (LaurentSeries ℂ)) (μ : D.nondegenerateCriticalPoints → ℤ),
      let q : LaurentSeries ℂ := HahnSeries.single 1 1
      let V : Submodule ℂ (LaurentSeries ℂ) :=
        Submodule.span ℂ {x | ∃ i j l l', x = W i l * W' j l'}
      IsFundamentalPair D W W' ∧
        (∀ σ σ' n, (Splus σ σ').coeff n = F.upperStokesMatrix S σ σ' n) ∧
          (∀ σ σ' n, (Sminus σ σ').coeff n = F.lowerStokesMatrix S σ σ' (-n)) ∧
            ∀ σ σ', q ^ (μ σ - μ σ') * Splus σ σ' ∈ V ∧ q ^ (μ σ' - μ σ) * Sminus σ σ' ∈ V :=
  sorry

end FurtherTheorems.StateIntegral

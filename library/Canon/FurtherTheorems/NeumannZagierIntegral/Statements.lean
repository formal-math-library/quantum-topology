/-
The Stokes matrices of a hyperbolic knot and the fundamental solutions of the linear q-difference
equations of its state integral: statements.
-/
import Canon.Knot.Hyperbolic
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.TriangulationDatum
import Canon.FurtherTheorems.FundamentalMatrix

/-!
# The Stokes matrices of a hyperbolic knot and the q-difference equations of its state integral

The state integral of a triangulated hyperbolic knot depends on integer parameters, in which it
satisfies linear q-difference equations, one system at `q` and one at `q̃`, and it is a bilinear
function of a fundamental solution of each.  Garoufalidis, Gu and Mariño expect the same of the
Stokes matrices of its asymptotic series.  They also expect that the Stokes matrices are known as
soon as one knows two fundamental solutions up to a matrix of numbers, which can be read off from
the constant terms.

* `FurtherTheorems.NeumannZagierIntegral.stokesMatrices_bilinear`: the Stokes matrices are bilinear in
  the two fundamental solutions.
* `FurtherTheorems.NeumannZagierIntegral.stokesMatrices_determined`: the Stokes matrices are determined
  by their constant terms and two fundamental solutions.
-/

open scoped Manifold Matrix

namespace FurtherTheorems.NeumannZagierIntegral

open Classical in
/-- **The Stokes matrices are bilinear functions of two fundamental solutions** (conjecture of
Garoufalidis, Gu and Mariño).  Take an ideal triangulation of the exterior of a hyperbolic knot with
a strict angle structure, that is, with positive angles `θ`, `π - θ - θ''` and `θ''` that satisfy
the gluing equations and that of the meridian, so that its state integral converges.  Let `Φ` be the
vector of the asymptotic expansions `Φ_σ` of the state integral at its critical points `σ`.  The
series are resurgent, and the pair of linear q-difference equations of the state integral has
fundamental solutions `W(q)` for `|q| < 1` and `W'(q)` for `|q| > 1`, through which the state
integral factorises, such that the matrices `S⁺(q)` and `S⁻(q)` of Stokes constants of `Φ` are
bilinear functions, with constant coefficients `a` and `a'`, of the matrices `U(q)` and `U'(q⁻¹)`.
These are the matrices of the values of the solutions at certain places, as many as there are
solutions.  In the code `W'` stands for the series `W'(q⁻¹)` in `q`.  The number of critical points
and the order of the equations need not be related.

The Stokes constants are unique if no series with the same exponent are linearly dependent.  For
some knots they are, as for `7₄`, where a symmetry of the knot exchanges critical points.  The jumps
then fix only sums of constants, and the claim is made for a suitable choice of them.

Catalogue: qt-thm-w-part-resurgence-quantum-knot-invariants-3
See more: ggm-resurgent-structure-quantum p.4
See more: ggm-resurgent-structure-quantum p.3; ggm-resurgent-structure-quantum p.7
Convention: the triangulation has a strict angle structure, as every geometric one has, else there is no state integral; degenerate critical points have no series `Φ_σ`; volumes have free lifts: another multiplies entries by powers of `q`, hence `q^(μ σ - μ σ')`; `W'` is the solution for `|q| > 1`, a series in `q⁻¹`, taken at `q⁻¹`; `S⁻(q)` has the coefficient of `q̃^(-n)` at `q^n`, as in GGM; points: theirs (p. 3), without the trivial connection; some `S` if not unique (`7₄`); `det B ≠ 0`. -/
theorem stokesMatrices_bilinear
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) (N : Knot.Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior)
    (L : T.CuspLoop) (hL : N.IsMeridianLoop T L) (D : NeumannZagierDatum T.Tet)
    (hD : T.IsNeumannZagierDatum L D) (θ θ'' : T.Tet → ℝ)
    (hθ : ∀ t, 0 < θ t ∧ 0 < θ'' t ∧ θ t + θ'' t < Real.pi)
    (hν : ∀ i, ∑ t, (D.A i t * θ t + D.B i t * θ'' t) = Real.pi * D.ν i)
    (Φ : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) (hΦ : D.IsSolutionFamily Φ) :
    ∃ (S : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints → ℤ → ℂ)
      (Splus Sminus : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints
        (LaurentSeries ℂ)) (μ : D.nondegenerateCriticalPoints → ℤ)
      (r : ℕ) (W W' : Fin r → (T.Tet → ℤ) → LaurentSeries ℂ) (l : Fin r → T.Tet → ℤ)
      (a a' : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints →
        Fin r → Fin r → Fin r → Fin r → ℂ),
      let q : LaurentSeries ℂ := HahnSeries.single 1 1
      let U : Matrix (Fin r) (Fin r) (LaurentSeries ℂ) := .of fun i j => W j (l i)
      let U' : Matrix (Fin r) (Fin r) (LaurentSeries ℂ) := .of fun i j => W' j (l i)
      Φ.IsStokesData S ∧
        (∀ σ σ' n, (Splus σ σ').coeff n = Φ.upperStokesMatrix S σ σ' n) ∧
        (∀ σ σ' n, (Sminus σ σ').coeff n = Φ.lowerStokesMatrix S σ σ' (-n)) ∧
        IsFundamentalPair D W W' ∧ FactorizesThrough D W W' ∧
        ∀ σ σ', q ^ (μ σ - μ σ') * Splus σ σ' =
            ∑ i, ∑ j, ∑ i', ∑ j', a σ σ' i j i' j' • (U i j * U' i' j') ∧
          q ^ (μ σ' - μ σ) * Sminus σ σ' =
            ∑ i, ∑ j, ∑ i', ∑ j', a' σ σ' i j i' j' • (U i j * U' i' j') :=
  sorry

open Classical in
/-- **The Stokes matrices are uniquely determined by their constant terms and a pair of fundamental
solutions** (conjecture of Garoufalidis, Gu and Mariño). Take an ideal triangulation of the exterior
of a hyperbolic knot with a strict angle structure, that is, with positive angles `θ`, `π - θ - θ''`
and `θ''` that satisfy the gluing equations and that of the meridian, so that its state integral
converges. Let `Φ` be the vector of the asymptotic expansions `Φ_σ` of the state integral at its
non-degenerate critical points `σ`; the others have no expansion. The series are resurgent, and the
pair of linear q-difference equations of the state integral has fundamental solutions, through which
the state integral factorises, with matrices `U(q)` for `|q| < 1` and `U'(q)` for `|q| > 1` of
values at certain integer vectors `l`, such that the Stokes matrices `P = S⁺` and `M = S⁻` of `Φ`
are the only matrices of power series that have the constant terms `S⁺(0)` and `S⁻(0)` and satisfy

`P(q) = Y'(q⁻¹) P(0) Y(q)ᵀ` and `M(q) = (Y'(q⁻¹)ᵀ)⁻¹ M(0) Y(q)⁻¹`.

Here `Y(q) = U(0)⁻¹ U(q)` and `Y'(q⁻¹) = U'(∞)⁻¹ U'(q⁻¹)` are the fundamental solutions normalised
at `q = 0`. In the code `U'` and `Y'` stand for the series `U'(q⁻¹)` and `Y'(q⁻¹)` in `q`. The
Stokes matrices of the figure-eight knot, which Garoufalidis, Gu and Mariño write as products of
their matrix `W₋₁(q)` and of matrices of numbers, have this form for a suitable basis of the
solutions. There can be more solutions than critical points; then the rows and columns of the
further ones are left out of `Y` and `Y'`.

The Stokes constants are unique unless series with the same exponent are linearly dependent. For
some knots there are such series, as for `7₄`, where a symmetry of the knot exchanges critical
points. The jumps then fix only sums of constants, and the claim is made for a suitable choice of
them.

Catalogue: qt-thm-w-part-resurgence-quantum-knot-invariants-2
See more: ggm-resurgent-structure-quantum p.7
See more: ggm-resurgent-structure-quantum p.4
Convention: some pair of solutions, as another basis changes the formula; some Stokes constants, if not unique (`7₄`); some lifts `μ` of the volumes; strict angles, meridian angle `0`, are asked for, else there is no state integral; no series at degenerate points; `n` solutions may have no point; `det B ≠ 0`. -/
theorem stokesMatrices_determined
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) (N : Knot.Tube K) (T : TuraevViro.GluedTetrahedra ↥N.exterior)
    (L : T.CuspLoop) (hL : N.IsMeridianLoop T L) (D : NeumannZagierDatum T.Tet)
    (hD : T.IsNeumannZagierDatum L D) (θ θ'' : T.Tet → ℝ)
    (hθ : ∀ t, 0 < θ t ∧ 0 < θ'' t ∧ θ t + θ'' t < Real.pi)
    (hν : ∀ i, ∑ t, (D.A i t * θ t + D.B i t * θ'' t) = Real.pi * D.ν i)
    (Φ : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) (hΦ : D.IsSolutionFamily Φ) :
    ∃ (_ : Fintype D.nondegenerateCriticalPoints)
      (S : D.nondegenerateCriticalPoints → D.nondegenerateCriticalPoints → ℤ → ℂ)
      (μ : D.nondegenerateCriticalPoints → ℤ)
      (Splus Sminus : Matrix D.nondegenerateCriticalPoints D.nondegenerateCriticalPoints
        (PowerSeries ℂ))
      (r n : ℕ) (W W' : Fin r → (T.Tet → ℤ) → LaurentSeries ℂ)
      (l : D.nondegenerateCriticalPoints ⊕ Fin n → T.Tet → ℤ)
      (U U' : Matrix (D.nondegenerateCriticalPoints ⊕ Fin n) (D.nondegenerateCriticalPoints ⊕ Fin n)
        (PowerSeries ℂ)),
      let Y := ((U.map PowerSeries.constantCoeff)⁻¹.map PowerSeries.C * U).toBlocks₁₁
      let Y' := ((U'.map PowerSeries.constantCoeff)⁻¹.map PowerSeries.C * U').toBlocks₁₁
      Φ.IsStokesData S ∧
        (∀ σ σ' k, (Splus σ σ' : LaurentSeries ℂ).coeff (k + μ σ - μ σ') =
          Φ.upperStokesMatrix S σ σ' k) ∧
        (∀ σ σ' k, (Sminus σ σ' : LaurentSeries ℂ).coeff (k + μ σ' - μ σ) =
          Φ.lowerStokesMatrix S σ σ' (-k)) ∧
        FactorizesThrough D W W' ∧
        IsFundamentalMatrixPair D W W' l (U.map (HahnSeries.ofPowerSeries ℤ ℂ))
          (U'.map (HahnSeries.ofPowerSeries ℤ ℂ)) ∧
        (IsUnit U ∧ IsUnit U') ∧
        (∀ P, P = Splus ↔ P.map PowerSeries.constantCoeff = Splus.map PowerSeries.constantCoeff ∧
          P = Y' * (P.map PowerSeries.constantCoeff).map PowerSeries.C * Yᵀ) ∧
        ∀ M, M = Sminus ↔ M.map PowerSeries.constantCoeff = Sminus.map PowerSeries.constantCoeff ∧
          M = Y'ᵀ⁻¹ * (M.map PowerSeries.constantCoeff).map PowerSeries.C * Y⁻¹ :=
  sorry

end FurtherTheorems.NeumannZagierIntegral

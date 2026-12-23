/-
State integrals, and the q-difference equations of those of ideal triangulations.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.KnotResurgence.RowParity
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShiftOperator
import Canon.StateIntegral.ComplexDilogarithm
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.RingTheory.LaurentSeries

/-!
# State integrals and their q-difference equations

The integrand of a state integral is a product of quantum dilogarithms times the exponential of a
quadratic and a linear form.  An ideal triangulation has such an integral, with a quantum
dilogarithm for each tetrahedron and the Neumann–Zagier matrices in the exponent.  Integers `l` and
`m` in the linear form are further parameters, in each of which the integral satisfies linear
q-difference equations.

## Main definitions

* `FurtherTheorems.StateIntegral.HasStateIntegral`: the value of a state integral.
* `FurtherTheorems.StateIntegral.tetrahedronDilog`: the quantum dilogarithm of a tetrahedron, as a
  function of its logarithmic shape.
* `FurtherTheorems.StateIntegral.solutions`: the solutions of the q-difference equations of the state
  integral of a triangulation.
* `FurtherTheorems.StateIntegral.IsFundamentalPair`: the two fundamental solutions of these equations
  through which it factorises.
-/

noncomputable section

open Complex MeasureTheory

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι]

/-- A **state integral** converges absolutely at `b`, and its value is `s`.  The integrand is
`∏ Φ_b(x_j)^(B_j) exp (- π i x · A x + 2 π ∑ (λ_j b - μ_j / b) x_j)`, a product of powers of
Faddeev's quantum dilogarithm times the exponential of a quadratic and a linear form.  Each `x_j`
runs through a line `ℝ + i ε_j` above the real one whose ends may be turned up: it consists of the
points `t + i (ε_j + δ_j |t|)`, where `δ_j ≥ 0`.  The line passes below the first pole
`i (b + b⁻¹) / 2` and is less steep than the cone of the other ones.  The value is the same for all
lines over which the integral converges absolutely, and there are such ones.  In one variable it is
enough that one such line gives it: `Supplements.StateIntegral.hasStateIntegral_unit_iff`.

See more: ggm-resurgent-structure-quantum p.9
See more: dimofte-garoufalidis-quantum-content-gluing p.25
Convention: GGM's integral has one variable and diverges over `ℝ + i ε` itself for some `λ`, `μ`, hence the turned up ends; DG's is the case `B = 1`, `Z = π i + ħ/2 - 2 π b x`, `ħ = 2 π i b²`, up to factors free of `Z`, the measure's too, on lines left open; `λ`, `μ` per variable; `Re b > 0`, so `b² ∉ (-∞, 0]`. -/
def HasStateIntegral (A : Matrix ι ι ℂ) (B : ι → ℕ) (l m : ι → ℂ) (b s : ℂ) : Prop :=
  let f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℂ := fun ε δ t =>
    let x : ι → ℂ := fun j => t j + (ε j + δ j * |t j|) * I
    (∏ j, faddeevPhiC b (x j) ^ B j * (1 + δ j * (t j).sign * I)) *
      exp (-(π * I * (x ⬝ᵥ A *ᵥ x)) + 2 * π * ∑ j, (l j * b - m j / b) * x j)
  let E : Set ((ι → ℝ) × (ι → ℝ)) := {(ε, δ) | (∀ j, 0 < ε j ∧ 0 ≤ δ j ∧ δ j * |b.im| < b.re ∧
    ε j + δ j * |(b + b⁻¹).im / 2| < (b + b⁻¹).re / 2) ∧ Integrable (f ε δ)}
  0 < b.re ∧ E.Nonempty ∧ ∀ p ∈ E, ∫ t, f p.1 p.2 t = s

/-- The **quantum dilogarithm** `ψ_ħ(Z)` of a tetrahedron with the logarithmic shape `Z`, where
`ħ = 2 π i b²`.  With `q = exp ħ` and `p = exp (4 π² / ħ)` it is, for `|q| < 1`, the product over
`r ≥ 1` of the quotients of `1 - q^r exp (-Z)` by `1 - p^(r - 1) exp (-2 π i Z / ħ)`, and for other
`ħ` the continuation of this function.

See more: dimofte-garoufalidis-quantum-content-gluing p.26
Convention: written with Faddeev's function, which DG's product equals where it converges, for `|exp ħ| < 1`; `ħ = 2 π i b²` with `Re b > 0`; for imaginary `b`, and so for `ħ = 0`, the value is the default `1`. -/
def tetrahedronDilog (b Z : ℂ) : ℂ :=
  faddeevPhiC b (I * (b + b⁻¹) / 2 - Z / (2 * π * b))

variable [DecidableEq ι]

/-- The factor of the integrand over the logarithmic shapes `Z` that is no quantum dilogarithm, for
`ħ = 2 π i b²`: the exponential of `(Z · B⁻¹A Z / 2 - (π i + ħ / 2) Z · B⁻¹ν) / ħ`, times that of
`m · Z / b² - l · Z` for the integer parameters `l` and `m`. -/
def gaussianFactor (D : NeumannZagierDatum ι) (b : ℂ) (l m : ι → ℤ) (Z : ι → ℂ) : ℂ :=
  let ħ : ℂ := 2 * π * I * b ^ 2
  exp ((Z ⬝ᵥ D.quadraticMatrix *ᵥ Z / 2 - (π * I + ħ / 2) *
    (Z ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ))) / ħ +
      ∑ j, (m j / b ^ 2 - l j) * Z j)

/-- The angles `θ` of the strict angle structures of a datum: there are angles `θ''` such that
`A θ + B θ'' = π ν` and all of `θ`, `θ''` and `π - θ - θ''` are positive. -/
def strictAngles (D : NeumannZagierDatum ι) : Set (ι → ℝ) :=
  {θ | ∃ θ'' : ι → ℝ, (∀ j, 0 < θ j ∧ 0 < θ'' j ∧ θ j + θ'' j < π) ∧
    D.A.map (Int.cast : ℤ → ℝ) *ᵥ θ + D.B.map (Int.cast : ℤ → ℝ) *ᵥ θ'' = fun i => π * D.ν i}

/-- The product of the factors `1 - q^(-s) E_j` over all `j` and all `0 ≤ s < b_j`. -/
def shiftFactors {K : Type*} [Field K] (q : K) (b : ι → ℤ) : MvPolynomial ι K :=
  ∏ j, ∏ s ∈ Finset.range (b j).toNat, (1 - MvPolynomial.C (q ^ s)⁻¹ * MvPolynomial.X j)

/-- The **solutions of the linear q-difference equations** of the state integral of a Neumann–Zagier
datum in the parameters `l`, with values in a field, at `q ≠ 0`. There is one equation for each
integral combination `u` of the gluing equations `A Z + B Z'' = π i ν`. With `b = u B` and the
shifts `E_j : l_j ↦ l_j + 1` it is
`∏ (1 - q^(-s) E_j) y (l) = (-1)^(u · ν) q^(e + l · b) ∏ (1 - q^(-s) E_j) y (l + u A)`, where the
first product is over the `j` with `b_j > 0` and `0 ≤ s < b_j`, the second one over those with
`b_j < 0` and `0 ≤ s < -b_j`, and `e` is half of the even number `u · ν + u A · b`. The state
integral satisfies them at `exp (2 π i b²)` (`FurtherTheorems.NeumannZagierIntegral.exists_solvesAt`),
and in the parameters `-m` at `exp (2 π i / b²)`
(`FurtherTheorems.NeumannZagierIntegral.exists_solvesAt_inv`). For the figure-eight knot they are all
its linear q-difference equations (`FurtherTheorems.StateIntegral.FigureEight.solutions_eq`) and amount
to the printed one, `y_(k+1) - (2 - q^k) y_k + y_(k-1) = 0`
(`FurtherTheorems.StateIntegral.FigureEight.bijOn_solutions`).

See more: ggm-resurgent-structure-quantum p.4
See more: ggm-resurgent-structure-quantum p.6
See more: dimofte-garoufalidis-quantum-content-gluing p.36
Convention: `q ≠ 0`, and at `q = 0` the default `0⁻¹ = 0`; the equations in the parameters of the state integral, divided by `(-1)^l q^(l/2)`, not the recursion of the coloured Jones polynomials; GGM print them for two knots, these are those of any datum, by DG's operators, with a parameter for each tetrahedron. 

A function solves them exactly when it extends to a solution of the equations of the translated
quantum dilogarithms (`FurtherTheorems.StateIntegral.mem_solutions_iff_existsUnique`). -/
def solutions (D : NeumannZagierDatum ι) {K : Type*} [Field K] (q : K) :
    Submodule K ((ι → ℤ) → K) where
  carrier := {y | ∀ u : ι → ℤ, ∃ e : ℤ, 2 * e = u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) ∧
    ∀ l : ι → ℤ, shiftOperator (shiftFactors q (u ᵥ* D.B)) y l =
      (-1) ^ (u ⬝ᵥ D.ν) * q ^ (e + l ⬝ᵥ (u ᵥ* D.B)) *
        shiftOperator (shiftFactors q (-(u ᵥ* D.B))) y (l + u ᵥ* D.A)}
  add_mem' {x y} hx hy u := by
    obtain ⟨e, he, hx⟩ := hx u
    obtain ⟨e', he', hy⟩ := hy u
    obtain rfl : e = e' := by omega
    refine ⟨e, he, fun l => ?_⟩
    simp only [map_add, Pi.add_apply, hx l, hy l, mul_add]
  zero_mem' u := (D.two_dvd_exponent u).imp fun e he => ⟨he.symm, fun l => by simp⟩
  smul_mem' c y hy u := (hy u).imp fun e h => ⟨h.1, fun l => by
    simp only [map_smul, Pi.smul_apply, h.2 l, smul_eq_mul]
    ring⟩

/-- `W` and `W'` are **two fundamental solutions to the pair of linear q-difference equations** of
the state integral of a Neumann–Zagier datum, in Laurent series in `q`: `W` is a basis of the
solutions at `q` and `W'` one of those at `q⁻¹`, which gives solutions for `|q| > 1`, and the state
integral factorises through them.  It has a quantum dilogarithm for each tetrahedron, the quadratic
form `B⁻¹ A` and, for integers `l` and `m`, the parameters `λ = l + w / 2` and `μ = m - w / 2`,
where `w = B⁻¹ (ν - A 1)`.  For `Im b² > 0`, `q = exp (2 π i b²)` and `q̃ = exp (-2 π i / b²)` its
value is `(-1)^(l - m) q^(l / 2) q̃^(m / 2)`, with the sums of the `l_j` and of the `m_j`, times the
sum of `aᵢⱼ b^(nᵢ + n'ⱼ) q^xᵢ Wᵢ(l; q) q̃^yⱼ W'ⱼ(-m; q̃)`.  Here the matrix `a` is invertible, and
it does not depend on `b`, `l` and `m`, nor do the exponents `n`, `n'`, `x`, `y`.  If no state
integral of the datum converges, this last condition is empty.  For the figure-eight knot solutions
that extend the series `G⁰` and `G¹`, at `q` and at `q⁻¹`, are such a pair
(`FurtherTheorems.StateIntegral.FigureEight.exists_isFundamentalPair`).

See more: ggm-resurgent-structure-quantum p.4
See more: ggm-resurgent-structure-quantum p.9
See more: dimofte-garoufalidis-quantum-content-gluing p.25
Convention: a basis over Laurent series is fixed only up to matrices of them; GGM's are the `q`- and `q̃`-series in which the state integral is bilinear, their property (b), so this is asked; the coefficients there are constants times powers of `b`, `q`, `q̃`; the state integral is that of DG, `det B ≠ 0`. -/
def IsFundamentalPair (D : NeumannZagierDatum ι) {r : ℕ}
    (W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ) : Prop :=
  let q : LaurentSeries ℂ := HahnSeries.single 1 1
  let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
  D.B.det ≠ 0 ∧
  (LinearIndependent (LaurentSeries ℂ) W ∧
    Submodule.span (LaurentSeries ℂ) (Set.range W) = solutions D q) ∧
  (LinearIndependent (LaurentSeries ℂ) W' ∧
    Submodule.span (LaurentSeries ℂ) (Set.range W') = solutions D q⁻¹) ∧
  ∃ (a : Matrix (Fin r) (Fin r) ℂ) (n n' : Fin r → ℤ) (x y : Fin r → ℚ), IsUnit a ∧
    ∀ (b : ℂ) (l m : ι → ℤ) (s : ℂ), 0 < (b ^ 2).im →
      HasStateIntegral D.quadraticMatrix 1 (fun j => l j + w j / 2) (fun j => m j - w j / 2) b s →
        ∃ g g' : Fin r → ℂ,
          (∀ i, HasSum (fun k : ℤ => (W i l).coeff k * exp (2 * π * I * b ^ 2 * (k + x i))) (g i)) ∧
          (∀ j, HasSum (fun k : ℤ => (W' j (-m)).coeff k *
            exp (-(2 * π * I) / b ^ 2 * (k + y j))) (g' j)) ∧
          s = exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) *
            ∑ i, ∑ j, a i j * b ^ (n i + n' j) * g i * g' j

end FurtherTheorems.StateIntegral

end

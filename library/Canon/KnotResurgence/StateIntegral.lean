/-
The state integral of a Neumann–Zagier datum with integer parameters, its linear q-difference
equations and the fundamental solutions of these.
-/
import Canon.FurtherTheorems.StateIntegral
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# The state integral of a triangulation and its linear q-difference equations

The state integral of an ideal triangulation has a quantum dilogarithm for each tetrahedron and the
Neumann–Zagier matrices in the exponent.  It depends on integer parameters `l` and `m`, and as a
function of them it satisfies linear q-difference equations.

## Main definitions

* `NeumannZagierDatum.HasStateIntegral`: the value of the state integral.
* `NeumannZagierDatum.qDifferenceSolutions`: the solutions of its linear q-difference equations.
* `NeumannZagierDatum.IsFundamentalPair`: two fundamental solutions of these equations.
* `NeumannZagierDatum.FactorizesThrough`: q-series in which the state integral is bilinear.
-/

noncomputable section

open Complex Function.Periodic

open scoped Matrix Real Topology UpperHalfPlane

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The **state integral** of a Neumann–Zagier datum with the integer parameters `l`, `m` has the
value `s` at `b`.  It has a quantum dilogarithm `Φ_b(xⱼ)` for each tetrahedron, the quadratic form
`B⁻¹A` and the parameters `λ = l + w` and `μ = m - w`, for `w = B⁻¹(ν - A 1) / 2`.  So it is the
integral of
`∏ Φ_b(xⱼ) exp (- π i x · B⁻¹A x + 2 π (b + b⁻¹) w · x + 2 π ∑ (lⱼ b - mⱼ / b) xⱼ)`.
This has to converge absolutely for small real multiples of `l` and `m`.  For `l` and `m` themselves
it is continued analytically along these multiples, and it has no value if there is a pole on the
way.  Where the integral of Dimofte and Garoufalidis converges, it is this one, up to the factor of
the poles and a number that depends on `b` alone:
`NeumannZagierDatum.hasReducedValue_of_hasStateIntegral`.  For the figure-eight knot and the
parameters `(k, 0)` and `(k', 0)` it is the one-dimensional integral of Garoufalidis, Gu and Mariño,
up to a factor: `NeumannZagierDatum.FigureEight.hasStateIntegral_pair_iff`.

See more: dimofte-garoufalidis-quantum-content-gluing p.25
See more: ggm-resurgent-structure-quantum p.9
Convention: DG's integral for `Z = π i + ħ/2 - 2 π b x`, `ħ = 2 π i b²`, without its factors free of `Z`, on GGM's contours (DG leave them open), with GGM's `λ`, `μ` per tetrahedron; where it diverges, continued from `l = m = 0` (GGM's, in one variable, never diverges); `Re b > 0`, `det B ≠ 0`. -/
def HasStateIntegral (b : ℂ) (l m : ι → ℤ) (s : ℂ) : Prop :=
  let w : ι → ℂ := (2⁻¹ : ℂ) • (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => D.ν i - ∑ j, D.A i j
  D.B.det ≠ 0 ∧ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Icc 0 1) ∧ F 1 = s ∧ ∀ᶠ t : ℝ in 𝓝 0,
    FurtherTheorems.StateIntegral.HasStateIntegral D.quadraticMatrix 1
      (fun j => t * l j + w j) (fun j => t * m j - w j) b (F t)

/-- The state integral is `s` times the factor `(-1)^(L - M) q^(L / 2) q̃^(M / 2)` that its poles
contribute, where `L` is the sum of the `lⱼ` and `M` that of the `mⱼ`, for `q = exp (2 π i b²)` and
`q̃ = exp (-2 π i / b²)`. -/
def HasReducedValue (b : ℂ) (l m : ι → ℤ) (s : ℂ) : Prop :=
  D.HasStateIntegral b l m (exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) * s)

/-- The **solutions of the linear q-difference equations** of the state integral along a line, with
values in a field, at `q ≠ 0`.  With the parameters `l e` and `m e`, for a fixed vector `e`, the
state integral depends on two integers `l` and `m`.  A linear q-difference equation for a function
`y` of `l` says that a finite sum of terms `c q^(k + j l) y(l + s)`, with integers `c`, `k`, `j`,
`s`, is zero for all `l`.  The equations of the state integral are all those that it satisfies as a
function of `l` with `q = exp (2 π i b²)`, for `Im b² > 0` and all `m`, wherever it has the values
in the equation.  Here it is divided by `(-1)^(L - M) q^(L / 2) q̃^(M / 2)`, for the sums `L`
and `M` of the entries of `l e` and `m e`.  For complex values this is the space of the common
solutions of its q-difference equations (`Supplements.mem_qDifferenceSolutions_iff`).  For the
figure-eight knot and `e = (1, 0)` all equations follow from GGM's,
`y(l + 1) - (2 - q^l) y(l) + y(l - 1) = 0`
(`NeumannZagierDatum.FigureEight.mem_qDifferenceSolutions_iff`).  If the state integral never
converges, zero is the only solution.

See more: ggm-resurgent-structure-quantum p.4
Convention: GGM print the equations of two knots; here: all linear homogeneous ones with integer coefficients, on a line of the integral's parameters, without GGM's factor (p. 10); their second one, in the lower half-plane: the same for `q⁻¹`; if the integral never converges, the space is zero. -/
def qDifferenceSolutions (e : ι → ℤ) {K : Type*} [Field K] (q : K) : Submodule K (ℤ → K) where
  carrier := {y | ∀ (n : ℕ) (c k j s : Fin n → ℤ),
    (∀ (τ : ℍ) (b : ℂ) (l m : ℤ) (v : Fin n → ℂ), b * b = τ →
      (∀ i, D.HasReducedValue b ((l + s i) • e) (m • e) (v i)) →
        ∑ i, c i * qParam 1 τ ^ (k i + j i * l) * v i = 0) →
    ∀ l, ∑ i, c i * q ^ (k i + j i * l) * y (l + s i) = 0}
  add_mem' {x y} hx hy n c k j s h l := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx n c k j s h l, hy n c k j s h l,
      add_zero]
  zero_mem' n c k j s h l := by simp
  smul_mem' a y hy n c k j s h l := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hy n c k j s h l,
      mul_zero]

/-- `W` and `W'` are **two fundamental solutions for the two linear q-difference equations** that
the state integral satisfies as a function of an integer `m`, along the line of the parameters
`m e`: `W` is a basis of the solutions at `q`, for `|q| < 1`, and `W'` one of those at `q⁻¹`, which
gives solutions for `|q| > 1`.  For the figure-eight knot `G⁰`, `G¹` and the same series at `-m` are
such solutions: `Supplements.FigureEight.isFundamentalPair_descendant`.

See more: ggm-resurgent-structure-quantum p.4
See more: ggm-resurgent-structure-quantum p.7
See more: ggm-resurgent-structure-quantum p.9
Convention: bases over the field of Laurent series in `q`, as the pages do not name the constants, so not only GGM's (for which see `FactorizesThrough`); rational series, as GGM's are; one integer `m`, as in GGM, on a line of the tetrahedra's parameters. -/
def IsFundamentalPair (e : ι → ℤ) {r : ℕ} (W W' : Fin r → ℤ → LaurentSeries ℚ) : Prop :=
  let q : LaurentSeries ℚ := HahnSeries.single 1 1
  (LinearIndependent (LaurentSeries ℚ) W ∧
    Submodule.span (LaurentSeries ℚ) (Set.range W) = D.qDifferenceSolutions e q) ∧
  (LinearIndependent (LaurentSeries ℚ) W' ∧
    Submodule.span (LaurentSeries ℚ) (Set.range W') = D.qDifferenceSolutions e q⁻¹)

/-- The state integral **factorises through** the q-series `W` and `W'`: along the line of the
parameters `l e` and `m e` it is bilinear in them, in the upper and in the lower half-plane of the
numbers `τ = b²`.  For `Im τ > 0`, `q = exp (2 π i τ)` and `q̃ = exp (-2 π i / τ)` it is the sum of
the `aᵢⱼ b^(nᵢ + n'ⱼ) Wᵢ(l; q) W'ⱼ(-m; q̃)`, times
`(-1)^(L - M) q^(L / 2) q̃^(M / 2) (q / q̃)^(x / 2)`.  Here `L` and `M` are the sums of the entries
of `l e` and `m e`, and the constants `aᵢⱼ` and the exponents `nᵢ`, `n'ⱼ`, `x` do not depend on
`b`, `l` and `m`.  For `Im τ < 0` it is the same with `b⁻¹`,
`-m` and `-l` in place of `b`, `l` and `m`.  If the state integral never converges, nothing is
asked.  For the figure-eight knot it factorises through the series `G⁰` and `G¹` of the source:
`Supplements.FigureEight.factorizesThrough_descendant`.

See more: ggm-resurgent-structure-quantum p.9
See more: ggm-resurgent-structure-quantum p.10
See more: dimofte-garoufalidis-quantum-content-gluing p.25
Convention: `W'` at `-m`, as GGM's `F̃_μ(q̃) = F_(-μ)(1/q̃)`; at `1/b` the parameters are `-μ`, `-λ` (p. 10 prints `λ`, `μ`); the coefficients, open on p. 9: constants times powers of `b` and one of `q/q̃`, with the factor of p. 10; rational series; one `l`, `m`, as in GGM, on a line of the parameters. -/
def FactorizesThrough (e : ι → ℤ) {r : ℕ} (W W' : Fin r → ℤ → LaurentSeries ℚ) : Prop :=
  ∃ (a : Matrix (Fin r) (Fin r) ℂ) (n n' : Fin r → ℤ) (x : ℚ),
    ∀ (τ : ℍ) (b : ℂ) (l m : ℤ) (s : ℂ), b * b = τ →
    D.HasStateIntegral b (l • e) (m • e) s ∨ D.HasStateIntegral b⁻¹ (-m • e) (-l • e) s →
      ∃ w w' : Fin r → ℂ, (∀ i, HasSum (fun k : ℤ => (W i l).coeff k * qParam 1 τ ^ k) (w i)) ∧
        (∀ j, HasSum (fun k : ℤ => (W' j (-m)).coeff k * qParam 1 (-1 / τ) ^ k) (w' j)) ∧
        s = (-1) ^ ((l - m) * ∑ i, e i) *
          exp (π * I * ((l * ∑ i, e i + x) * τ - (m * ∑ i, e i - x) / τ)) *
            ∑ i, ∑ j, a i j * b ^ (n i + n' j) * w i * w' j

end NeumannZagierDatum

end

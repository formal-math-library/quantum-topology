/-
State integrals with integer parameters, their linear q-difference equations and the fundamental
solutions of these.
-/
import Canon.FurtherTheorems.StateIntegral
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# State integrals and their linear q-difference equations

The state integral of an ideal triangulation is an integral over the logarithmic shapes `Z` of the
tetrahedra.  With a further factor `exp (- l · Z + m · Z / b²)` it depends on integers `l` and `m`,
and as a function of them it satisfies linear q-difference equations.

## Main definitions

* `FurtherTheorems.NeumannZagierIntegral.HasStateIntegral`: the value of the state integral.
* `FurtherTheorems.NeumannZagierIntegral.solutions`: the solutions of its linear q-difference
  equations.
* `FurtherTheorems.NeumannZagierIntegral.IsFundamentalPair`: two fundamental solutions of these
  equations.
* `FurtherTheorems.NeumannZagierIntegral.FactorizesThrough`: series in which the state integral is
  bilinear.
-/

noncomputable section

open Complex Function.Periodic MeasureTheory FurtherTheorems.StateIntegral

open scoped Matrix Real UpperHalfPlane

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factor of the state integral that does not depend on the shapes `Z = b t + const`, for the
measure `dt`, with `√(2 π i) b` as the root of `ħ = 2 π i b²`. -/
def prefactor (D : NeumannZagierDatum ι) (b : ℂ) : ℂ :=
  let ħ : ℂ := 2 * π * I * b ^ 2
  let r : ℂ := (2 * π * I) ^ (1 / 2 : ℂ) * b
  (8 * π ^ 3 / D.B.det) ^ (1 / 2 : ℂ) / r ^ 3 * (b / ((2 * π) ^ (1 / 2 : ℂ) * r)) ^ Fintype.card ι *
    exp ((π * I + ħ / 2) ^ 2 / (2 * ħ) *
      ((fun j => (D.f j : ℂ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)))

/-- The **state integral** of a Neumann–Zagier datum with the integer parameters `l`, `m` converges
absolutely at `b`, and its value is `s`.  For `ħ = 2 π i b²` and `N` tetrahedra it is the integral
of `√(8 π³ / (ħ³ det B)) (2 π ħ)^(-N/2)` times the exponential of
`((π i + ħ / 2)² f · B⁻¹ν / 2 - (π i + ħ / 2) Z · B⁻¹ν + Z · B⁻¹A Z / 2) / ħ`, the product of the
`ψ_ħ(Zⱼ)` and `exp (- l · Z + m · Z / b²)`, where `Zⱼ` runs through the line
`i (1 + b²) θⱼ + b ℝ`, for the angles `θ` of a strict angle structure.  The value is the same for
all those at which the integral converges absolutely, and there are such ones.  Up to an eighth root
of unity it is `NeumannZagierDatum.stateIntegral` with the monomials `-l` and `m`:
`FurtherTheorems.NeumannZagierIntegral.exists_hasStateIntegral_iff`.

See more: dimofte-garoufalidis-quantum-content-gluing p.25
See more: ggm-resurgent-structure-quantum p.9
Convention: DG's integral, on Andersen–Kashaev's lines at positive angles (DG leave them open), with GGM's `λ`, `μ` per tetrahedron, their factor divided by `(-1)^(λ-μ) q^(λ/2) q̃^(μ/2)`; GGM's for `A = 1`, `B = 2` is that of the figure-eight knot, up to a factor; `√ħ = √(2 π i) b`, `Re b > 0`, `det B ≠ 0`. -/
def HasStateIntegral (D : NeumannZagierDatum ι) (b : ℂ) (l m : ι → ℤ) (s : ℂ) : Prop :=
  let f : (ι → ℝ) → (ι → ℝ) → ℂ := fun θ t =>
    let Z : ι → ℂ := fun j => I * (1 + b ^ 2) * θ j + b * t j
    gaussianFactor D b l m Z * ∏ j, tetrahedronDilog b (Z j)
  let Θ : Set (ι → ℝ) := {θ ∈ strictAngles D | Integrable (f θ)}
  0 < b.re ∧ D.B.det ≠ 0 ∧ Θ.Nonempty ∧ ∀ θ ∈ Θ, prefactor D b * ∫ t, f θ t = s

/-- The **solutions of the linear q-difference equations** of the state integral, functions of the
integer parameters `l` with values in a field over `ℂ`, at `q ≠ 0`.  A linear q-difference equation
says that a finite sum of terms `c q^(k + e · l) y(l + s)`, with complex `c` and integers `k`, `e`,
`s`, is zero for all `l`.  The equations of the state integral are all those that it satisfies as a
function of `l` with `q = exp (2 π i b²)`, for `Im b² > 0` and all `m`, wherever the integrals in
the equation converge.  For the figure-eight knot and `l = (k, 0)` they amount to
`y_(k+1) - (2 - q^k) y_k + y_(k-1) = 0`.  As a function of `-m` the state integral satisfies the
same equations with `q = exp (2 π i / b²)`.  If it never converges, zero is the only solution.

See more: ggm-resurgent-structure-quantum p.4
Convention: GGM print the equations of two knots; for any datum these are all linear homogeneous ones, in the parameters of the state integral; their second equation, in the lower half-plane, is the same for `q⁻¹` in place of `q`; if the integral never converges, the space is zero. -/
def solutions (D : NeumannZagierDatum ι) {K : Type*} [Field K] [Algebra ℂ K] (q : K) :
    Submodule K ((ι → ℤ) → K) where
  carrier := {y | ∀ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → ℤ) (e s : Fin n → ι → ℤ),
    (∀ (τ : ℍ) (b : ℂ) (l m : ι → ℤ) (v : Fin n → ℂ), b * b = τ →
      (∀ i, HasStateIntegral D b (l + s i) m (v i)) →
        ∑ i, c i * qParam 1 τ ^ (k i + e i ⬝ᵥ l) * v i = 0) →
    ∀ l, ∑ i, algebraMap ℂ K (c i) * q ^ (k i + e i ⬝ᵥ l) * y (l + s i) = 0}
  add_mem' {x y} hx hy n c k e s h l := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx n c k e s h l, hy n c k e s h l,
      add_zero]
  zero_mem' n c k e s h l := by simp
  smul_mem' a y hy n c k e s h l := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hy n c k e s h l,
      mul_zero]

/-- The state integral is **bilinear in the series** `W` and `W'`, in the half-plane of the numbers
`b² = ε τ` with `Im τ > 0`, for a sign `ε`.  For `q = exp (2 π i τ)` and `q̃ = exp (-2 π i / τ)` its
value with the parameters `l`, `m` is the sum of `aᵢⱼ b^(nᵢ + n'ⱼ) q^xᵢ Wᵢ(l; q) q̃^yⱼ W'ⱼ(-m; q̃)`,
with an invertible matrix `a` and exponents `n`, `n'` and `x`, `y` that do not depend on `b`, `l`
and `m`. -/
def IsBilinear (D : NeumannZagierDatum ι) (ε : ℤˣ) {r : ℕ}
    (W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ) : Prop :=
  ∃ (a : Matrix (Fin r) (Fin r) ℂ) (n n' : Fin r → ℤ) (x y : Fin r → ℚ), IsUnit a ∧
    ∀ (τ : ℍ) (b : ℂ) (l m : ι → ℤ) (v : ℂ), b * b = ε • (τ : ℂ) → HasStateIntegral D b l m v →
      ∃ w w' : Fin r → ℂ,
        (∀ i, HasSum (fun k : ℤ => (W i l).coeff k * exp (2 * π * I * τ * (k + x i))) (w i)) ∧
        (∀ j, HasSum (fun k : ℤ => (W' j (-m)).coeff k * exp (-(2 * π * I) / τ * (k + y j)))
          (w' j)) ∧
        v = ∑ i, ∑ j, a i j * b ^ (n i + n' j) * w i * w' j

/-- `W` and `W'` are **two fundamental solutions to the pair of linear q-difference equations** of
the state integral, in Laurent series in `q`: `W` is a basis of the solutions at `q`, for `|q| < 1`,
and `W'` one of those at `q⁻¹`, which gives solutions for `|q| > 1`.

See more: ggm-resurgent-structure-quantum p.4
See more: ggm-resurgent-structure-quantum p.7
Convention: the bases are over the field of Laurent series in `q`, as the pages do not name the constants. -/
def IsFundamentalPair (D : NeumannZagierDatum ι) {r : ℕ}
    (W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ) : Prop :=
  let q : LaurentSeries ℂ := HahnSeries.single 1 1
  (LinearIndependent (LaurentSeries ℂ) W ∧
    Submodule.span (LaurentSeries ℂ) (Set.range W) = solutions D q) ∧
  LinearIndependent (LaurentSeries ℂ) W' ∧
    Submodule.span (LaurentSeries ℂ) (Set.range W') = solutions D q⁻¹

/-- The state integral **factorises through** `W` and `W'`: in both half-planes it is bilinear in
q-series and q̃-series that they give.  For `q = exp (2 π i b²)` and `q̃ = exp (-2 π i / b²)` these
are the `Wᵢ(l; q)` and the `W'ⱼ(-m; q̃)` in the upper half-plane `Im b² > 0`, and the `W'ⱼ(l; q⁻¹)`
and the `Wᵢ(-m; q̃⁻¹)` in the lower one.

See more: ggm-resurgent-structure-quantum p.9
See more: ggm-resurgent-structure-quantum p.10
Convention: the coefficients, which p. 9 leaves open, are constants times powers of `b`, `q` and `q̃`, and the matrix of these constants is invertible. -/
def FactorizesThrough (D : NeumannZagierDatum ι) {r : ℕ}
    (W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ) : Prop :=
  IsBilinear D 1 W W' ∧ IsBilinear D (-1) W' W

end FurtherTheorems.NeumannZagierIntegral

end

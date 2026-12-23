/-
Recursions of coloured Jones functions and descendant solutions of q-difference equations.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# q-difference equations and their descendant solutions

A linear recursion in `N` with coefficients in `ℤ[q^{±1}, q^{±N}]` is a linear q-difference
equation in `x = q^N`.  At a nome `q` its solutions are sequences `m ↦ y(q^m; q)`.  The
holomorphic blocks and their descendants give solutions whose entries are q-series: Nahm sums
deformed by a parameter `ε`, of which one takes consecutive derivatives in `ε`.

## Main definitions

* `QDifference.IsRecursion`, `QDifference.IsMinimalRecursion`: recursions of a function of the
  colour.
* `QDifference.IsSolution`: solutions at a nome.
* `QDifference.Factor.value`, `QDifference.DeformedSum.summand`: the reciprocal q-Pochhammer
  symbols and the summands of the deformed Nahm sums; `QDifference.DeformedSum.prefactor`: the
  infinite products by which the sums are multiplied.
* `QDifference.IsFundamentalSystem`: bases of solutions on a set of nomes.
* `QDifference.HasDerivatives`: the `ε`-derivatives of the total of deformed sums.
* `QDifference.IsFundamentalSystemOfDeformedSums`: fundamental systems whose columns are these
  derivatives, on both sides of the unit circle.
-/

noncomputable section

open Complex Filter LaurentPolynomial

open scoped Real Topology

namespace QDifference

/-- The coefficient `c` of a q-difference equation at units `q` and `x`; `c` is a Laurent
polynomial in `x` over those in `q`. -/
def coefficientAt {R : Type*} [CommRing R] (q x : Rˣ) (c : ℤ[T;T⁻¹][T;T⁻¹]) : R :=
  eval₂ (eval₂ (Int.castRingHom R) q) x c

/-- `a` is a **recursion** of the function `J` of the colour: with `q = T ^ 4`,
`∑ aⱼ(q^N, q) J(N + j) = 0` for every `N ≥ 1`, the `aⱼ` being Laurent polynomials in `x` and `q`
that are not all zero. Once a power of `x` has made the coefficients polynomials, this is a
recursion polynomial of the sequence `J 1, J 2, …`: `QDifference.isRecursion_iff_qHolonomic`. The
coloured Jones polynomials of every knot satisfy one
(`FurtherProofs.StokesIntegrality.exists_isRecursion`).

See more: ggm-resurgent-structure-quantum p.4
Convention: `J` takes values in `ℤ[T, T⁻¹]` with `T = q^{1/4}`, as the coloured Jones polynomial; a recursion is a non-zero operator, and it is imposed at the colours `N ≥ 1` alone. -/
def IsRecursion {r : ℕ} (J : ℕ → ℤ[T;T⁻¹]) (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]) : Prop :=
  a ≠ 0 ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ j : Fin (r + 1),
      coefficientAt (isUnit_T (4 : ℤ)).unit (isUnit_T (4 * (N : ℤ))).unit (a j) * J (N + j) = 0

/-- A recursion is **minimal** when its order `r` is the least: there is no recursion of lower
order.  The coloured Jones polynomials of every knot have a minimal recursion
(`FurtherProofs.StokesIntegrality.exists_isMinimalRecursion`).  Two minimal recursions are
proportional (`QDifference.IsMinimalRecursion.mul_eq_mul`).

See more: ggm-resurgent-structure-quantum p.4
Convention: minimal refers to the order alone, as in GGM, so such a recursion is unique up to a common factor and no normalisation of the operator, such as that of the non-commutative A-polynomial, is chosen. -/
def IsMinimalRecursion {r : ℕ} (J : ℕ → ℤ[T;T⁻¹]) (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]) : Prop :=
  IsRecursion J a ∧ ∀ s < r, ∀ b : Fin (s + 1) → ℤ[T;T⁻¹][T;T⁻¹], ¬ IsRecursion J b

/-- The sequence `y`, with `y m` standing for `y(q^m; q)`, **solves** the homogeneous linear
q-difference equation `a` at the non-zero nome `q`: `∑ aⱼ(q^m, q) y(m + j) = 0` for every integer
`m`.  These are the equations satisfied by the q-series of the figure-eight knot
(`QDifference.Sanity.isSolution_figureEight`) and of `5₂`
(`FurtherTheory.FiveTwoDescendant.isSolution_hZero`).  Where the outer coefficients do not vanish,
the solutions are the combinations of a fundamental system with unique coefficients
(`QDifference.isFundamentalSystem_iff_existsUnique`).  For the coefficients of the knots `4₁` and
`5₂` this says that `y (m + 1) - (2 - q ^ m) y m + y (m - 1) = 0` and
`y m - 3 y (m + 1) + (3 - q ^ (2 + m)) y (m + 2) - y (m + 3) = 0` for all `m`
(`QDifference.isSolution_figureEight_iff`, `QDifference.isSolution_fiveTwo_iff`).

See more: ggm-resurgent-structure-quantum p.6 ; ggm-resurgent-structure-quantum p.7
Convention: homogeneous equations of any order, as the source's equations for the 4₁ and 5₂ q-series; the inhomogeneous equation of the descendant Kashaev invariants is another notion; `x` is evaluated at `q^m` at the first term `y(m)`. -/
def IsSolution {r : ℕ} (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]) (q : ℂˣ) (y : ℤ → ℂ) : Prop :=
  ∀ m : ℤ, ∑ j : Fin (r + 1), coefficientAt q (q ^ m) (a j) * y (m + j) = 0

/-- One factor of a deformed sum: the power `power` of the reciprocal q-Pochhammer symbol
`1 / (p e^(slope ε); p)_L`, where `L` is `form` applied to the summation indices plus `shift`.
With `L = n` and `slope = 1` it is the denominator of the `n`-th term of the series of the state
integral, its `power` being `B`. For `p ≠ 0` its value is this power of the reciprocal of the symbol
`(p e^(slope ε); p)_L` (`QDifference.Factor.value_eq_zpow`).

See more: ggm-resurgent-structure-quantum p.10 ; ggm-resurgent-structure-quantum p.18
Convention: the common form of the factors of the sums `F_{A,B,λ}` deformed by the residue variable; at `ε = 0` it is `1 / (p; p)_L` to the power `power`. -/
structure Factor (s : ℕ) where
  /-- The linear part of `L`. -/
  form : Fin (s + 1) → ℤ
  /-- The constant part of `L`. -/
  shift : ℤ
  /-- The coefficient of `ε`. -/
  slope : ℤ
  /-- The exponent of the factor. -/
  power : ℤ

/-- The **value of a factor** at the nome `p`, the parameter `ε` and the indices `v`: with
`L = form·v + shift` and `x = e^(slope ε)`, the power `power` of `1 / (p x; p)_L`, the symbol
`(y; p)_L` being `(1 - y) ⋯ (1 - y p^(L-1))` for `L ≥ 0` and continued to `L < 0` by the rule
`(y; p)_{L+1} = (y; p)_L (1 - y p^L)`.  For `L = k`, `slope = 1` and `power = B` it is the
`1 / (q x; q)_k^B` of the terms `g_k(x, q)` of the series of the state integral.  It is a power of
the symbol `(p x; p)_L` (theorem `QDifference.Factor.value_eq_zpow`).

See more: garoufalidis-kashaev-evaluation-state-integrals p.3 ; ggm-resurgent-structure-quantum p.10
Convention: only the `1/(qx;q)_k^B` of `g^±`, to any power; the rest is in `summand`. Any integer `L`: standard `(y;p)_L = 1/∏_{i=1}^{-L}(1 - y p^(-i))` for `L < 0`. Defaults: `1/0` and a negative power of `0` are `0`, at `p = 0` too. -/
def Factor.value {s : ℕ} (F : Factor s) (p ε : ℂ) (v : Fin (s + 1) → ℤ) : ℂ :=
  let L := ∑ i, F.form i * v i + F.shift
  let x := exp (F.slope * ε)
  ((∏ i ∈ Finset.range (-L).toNat, (1 - p ^ (-(i : ℤ)) * x)) /
    ∏ i ∈ Finset.range L.toNat, (1 - p ^ (i + 1) * x)) ^ F.power

/-- The data of an **`ε`-deformed Nahm sum**: with `v = (k, n₁, …, nₛ)`, the sum over natural
numbers `n` of `coeff (-1)^(sign·v) p^(Q v) e^(weight·v ε)` times the values of the factors,
where `Q` is a quadratic polynomial with integer values; the coefficients in `ε` are taken after
multiplication by its prefactor. The series `F_{A,B,k}` of the state integrals are of this form
(`FurtherTheory.FiveTwoDescendant.summand_stateIntegralSum`). One of the sums with one index is the
series of the state integral: at `x = e^ε` its summands are the terms `g_k(x, q)`, with
`q^(λ k) x^λ` for the descendants (`FurtherTheory.FiveTwoDescendant.summand_stateIntegralSum_exp`).

See more: ggm-resurgent-structure-quantum p.10 ; ggm-resurgent-structure-quantum p.18 ; ggm-resurgent-structure-quantum p.6
Convention: the data of the sums `F_{A,B,λ}` deformed by the residue variable: the series is `∑_{n ∈ ℕ^s}` of `summand` at `v = (k, n)`, `k` the exponent of `x`; `quad`, `lin`, `const` give its exponent `∑ quad i i vᵢ(vᵢ+1)/2 + ∑_{i<j} quad i j vᵢ vⱼ + ∑ lin i vᵢ + const`. -/
structure DeformedSum where
  /-- The number of summation indices. -/
  s : ℕ
  /-- The rational factor. -/
  coeff : ℚ
  /-- The quadratic part of the exponent. -/
  quad : Fin (s + 1) → Fin (s + 1) → ℤ
  /-- The linear part of the exponent. -/
  lin : Fin (s + 1) → ℤ
  /-- The constant part of the exponent. -/
  const : ℤ
  /-- The linear form in the sign. -/
  sign : Fin (s + 1) → ℤ
  /-- The linear form that multiplies `ε`. -/
  weight : Fin (s + 1) → ℤ
  /-- The infinite products. -/
  factors : List (Factor s)

/-- The product `(p e^z; p)_∞` divided by its leading term at `z = 0`.  For `|p| < 1` it is
`(p e^z; p)_∞ / (p; p)_∞`.  For `|p| > 1` the symbol is continued by
`(y; p)_∞ = 1 / (p⁻¹ y; p⁻¹)_∞`, and the quotient is `z / (e^z - 1)`, read as `1` at `z = 0`, times
`(p⁻¹; p⁻¹)_∞ / (p⁻¹ e^z; p⁻¹)_∞`. -/
def normalisedProduct (p z : ℂ) : ℂ :=
  if ‖p‖ < 1 then (∏' j : ℕ, (1 - p ^ (j + 1) * exp z)) / ∏' j : ℕ, (1 - p ^ (j + 1))
  else (dslope exp 0 z)⁻¹ *
    ((∏' j : ℕ, (1 - p⁻¹ ^ (j + 1))) / ∏' j : ℕ, (1 - p⁻¹ ^ (j + 1) * exp z))

namespace DeformedSum

variable (D : DeformedSum)

/-- The exponent `Q v` of the nome. -/
def exponent (v : Fin (D.s + 1) → ℤ) : ℤ :=
  ∑ i, D.quad i i * (v i * (v i + 1) / 2) +
    ∑ i, ∑ j ∈ Finset.Ioi i, D.quad i j * v i * v j + ∑ i, D.lin i * v i + D.const

/-- The **summand of a deformed sum** at `v = (k, n₁, …, nₛ)`, the nome `p` and the parameter
`ε`: `coeff (-1)^(sign·v) p^(Q v) e^(ε weight·v)` times the values of the factors.  With one
index, `Q v = A n(n+1)/2 + k n` and one factor of power `B` it is, at `x = e^ε`, the summand of
the series `F_{A,B,k}(q, x)` for slope `0` (`QDifference.DeformedSum.summand_nahmSum`) and the term
`g_n(x, q)`, times `q^(k n) x^k`, for slope `1`
(`QDifference.DeformedSum.summand_stateIntegralSum`).

See more: ggm-resurgent-structure-quantum p.10 ; garoufalidis-kashaev-evaluation-state-integrals p.3 ; ggm-resurgent-structure-quantum p.18
Convention: at `x = e^ε` the form of the summands of `F_{A,B,λ}` (slope 0) and of `g^±` (slope 1, `λ = 0`), allowing several indices, a rational factor and any linear forms and slopes. Outside the domain `0 < |p| < 1` defaults: `1/0` and a negative power of `0` are `0`. -/
def summand (p ε : ℂ) (v : Fin (D.s + 1) → ℤ) : ℂ :=
  (D.coeff : ℂ) * (-1) ^ (∑ i, D.sign i * v i) * p ^ D.exponent v *
    exp (ε * ∑ i, (D.weight i * v i : ℂ)) * (D.factors.map fun F => F.value p ε v).prod

/-- The **prefactor** of a deformed sum: the product over its factors of the power `power` of
`(p x; p)_∞`, `x = e^(slope ε)`, divided by its leading term at `ε = 0`.  It does not depend on the
indices and is `1` at `ε = 0`; times a summand it turns each `1 / (p x; p)_L` into
`(p^(L+1) x; p)_∞ / (p; p)_∞`, the `φ_L / (p; p)_L` of the residue formula. -/
def prefactor (p ε : ℂ) : ℂ :=
  (D.factors.map fun F => normalisedProduct p (F.slope * ε) ^ F.power).prod

/-- The indices at `k`: `k` followed by the natural numbers `n`. -/
def index (k : ℤ) (n : Fin D.s → ℕ) : Fin (D.s + 1) → ℤ :=
  Fin.cons k fun i => (n i : ℤ)

end DeformedSum

/-- `c` lists the derivatives of order `0, …, r - 1` at `ε = 0` of the total of the deformed sums
`sums` at the nome `p` and the exponent `k` of `x`: near `ε = 0` the sums converge absolutely, their
total, each times its prefactor, extends to a function holomorphic at `0`, and `c j` is the
derivative of order `j` of that function. -/
def HasDerivatives {r : ℕ} (sums : List DeformedSum) (p : ℂ) (k : ℤ) (c : Fin r → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    (∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      (∀ D ∈ sums, Summable fun v : Fin D.s → ℕ => ‖D.summand p ε (D.index k v)‖) ∧
      (sums.map fun D => D.prefactor p ε * ∑' v : Fin D.s → ℕ, D.summand p ε (D.index k v)).sum =
        g ε) ∧
    ∀ j : Fin r, c j = iteratedDeriv j g 0

/-- `f` is a **fundamental system** of the equation `a` of order `r` on the set `U` of nomes: the
outer coefficients are non-zero, and at every non-zero `q` in `U` the `r` members are linearly
independent solutions of `a` that give the values of every solution on any `r` consecutive
arguments as a linear combination.  So the Casoratian `det (f j q (m + i))` is non-zero wherever
solutions can have arbitrary values at `m, …, m + r - 1`; where the outer coefficients vanish
nowhere on `q^ℤ`, this is every `m`, and the fundamental systems are the bases of all solutions
(`QDifference.isFundamentalSystem_iff_existsUnique`).  There it is enough that the matrix of the
values `f j q (m + i)` is invertible for one `m`
(`QDifference.isFundamentalSystem_iff_exists_det_ne_zero`).

See more: ggm-resurgent-structure-quantum p.6 ; ggm-resurgent-structure-quantum p.4
Convention: a basis of the solutions where no outer coefficient vanishes on `q^ℤ`, as for GGM's (outer ones `±1`). Where one does, the solution space may not have dimension `r`, so a basis of the solutions' values on each window of `r` arguments is asked; the Casoratian may vanish where these are forced. -/
def IsFundamentalSystem {r : ℕ} (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹]) (U : Set ℂ)
    (f : Fin r → ℂ → ℤ → ℂ) : Prop :=
  (a 0 ≠ 0 ∧ a (Fin.last r) ≠ 0) ∧
    ∀ q : ℂˣ, (q : ℂ) ∈ U →
      (∀ j, IsSolution a q (f j q)) ∧
        LinearIndependent ℂ (fun j => f j q) ∧
          ∀ y : ℤ → ℂ, IsSolution a q y → ∀ m : ℤ,
            ∃ c : Fin r → ℂ, ∀ i : Fin r, y (m + i) = ∑ j, c j * f j q (m + i)

/-- `W` is the **fundamental system of the deformed sums** `sums` for the equation `a`: `W j q m` is
its entry in column `j` at the nome `q` and at `x = q^m`, its rows being consecutive values of `m`.
At every non-zero `q` off the unit circle it is the derivative of order `j` at `ε = 0` of the total
of the sums, so a q-series for `|q| < 1` and a q⁻¹-series for `|q| > 1`, and the columns are a
fundamental system of `a`.  The matrices of GGM for `4₁` and `5₂`, made of descendant q-series, are
of this kind as printed (`FurtherTheory.FigureEightMatrix.isFundamentalSystemOfDeformedSums_matrix`,
`FurtherTheory.FiveTwoMatrix.isFundamentalSystemOfDeformedSums_matrix`); constants in them, such as
the `-1/6` of `5₂`, take several sums with rational factors.

See more: ggm-resurgent-structure-quantum p.4 ; ggm-resurgent-structure-quantum p.7 ; ggm-resurgent-structure-quantum p.6
Convention: GGM's property of their matrices for `4₁` and `5₂`, for any equation and any deformed sums. One list of sums gives both sides of the unit circle: `(y; q)_∞` is `1 / (q⁻¹y; q⁻¹)_∞` for `|q| > 1`, and `(q x; q)_∞` is divided by its leading term in `ε`, so that its derivatives give `E₁`, `E₂`. -/
def IsFundamentalSystemOfDeformedSums {r : ℕ} (a : Fin (r + 1) → ℤ[T;T⁻¹][T;T⁻¹])
    (sums : List DeformedSum) (W : Fin r → ℂ → ℤ → ℂ) : Prop :=
  (∀ q : ℂ, q ≠ 0 → ‖q‖ ≠ 1 → ∀ m : ℤ, HasDerivatives sums q m fun j => W j q m) ∧
    IsFundamentalSystem a {q | ‖q‖ ≠ 1} W

end QDifference

end

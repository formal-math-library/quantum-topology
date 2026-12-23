/-
The surgery sum of U(N) Chern–Simons theory on a Seifert homology sphere and its integral term.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Basic
import Canon.NumberTheory.ArithmeticFunction.DedekindSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The eigenvalue integral of a Seifert fibred manifold

After the colours of the exceptional fibres are summed, the `U(N)` invariant of a Seifert fibred
manifold is a signed sum of finite sums of one function `f (β, x)` over the weights `β` of a period
that lie off the walls.  The integral of the same signed sum over a contour through the origin is
the contribution of the trivial connection; the shift of the contour leaves residue terms.  In
eigenvalues the contribution is an integral of Gaussians against ratios of hyperbolic sines.

## Main definitions

* `ChernSimons.seifertH`, `ChernSimons.seifertPhi`: the numbers `H` and `φ`.
* `ChernSimons.seifertSurgerySummand`: the term of the first display, with products of sines.
* `ChernSimons.seifertWeightFunction`: the function `f (β, x)`.
* `ChernSimons.seifertWalls`: the images of the wall of the alcove, left out of the sums.
* `ChernSimons.seifertSurgerySum`: the sum of `f (β, x)` over the weights off the walls.
* `ChernSimons.seifertSurgeryPrefactor`: the prefactor of the reducible connections.
* `ChernSimons.rotatedContourIntegral`: the integral over a power of a line through the origin.
* `ChernSimons.seifertTrivialContribution`: the term of the trivial connection.
* `ChernSimons.seifertResidueTerms`: the residue terms that the shift of the contour leaves.
* `ChernSimons.seifertEigenvalueIntegrand`: the integrand in eigenvalues.
-/

open Finset MeasureTheory
open scoped Real

namespace ChernSimons

variable {n N : ℕ}

/-- The number `H = P ∑ q_j / p_j`, `P = ∏ p_j`, of the surgery data `p_j / q_j`: an integer, up to
sign the order of the first homology of the surgery on the star link of the page
(`ChernSimons.firstHomologyOrder_eq_natAbs_seifertH`). The manifold is a rational homology sphere if
and only if `H ≠ 0` (`ChernSimons.isRationalHomologySphere_iff_seifertH_ne_zero`). For positive
`p_j` it is the integer with `H / P = ∑ q_j / p_j`: `ChernSimons.seifertH_div_eq_sum`.

See more: marino-chern-simons-theory p.9
Convention: computed as `∑ q_j (P / p_j)`; for a `p_j = 0`, outside the domain, that term is `0`. -/
def seifertH (p : Fin n → ℕ) (q : Fin n → ℤ) : ℤ :=
  ∑ j, q j * (((∏ m, p m) / p j : ℕ) : ℤ)

/-- The number `φ = 3 sign (H / P) + ∑ (12 s(q_j, p_j) - q_j / p_j)` of Lawrence and Rozansky,
`s` the Dedekind sum. For Seifert homology spheres it is the number in the phase of the contribution
of the trivial connection (`ChernSimons.exists_seifertTrivialContribution_eq_eigenvalueIntegral`),
and the mirror image has the opposite one (`FurtherTheory.seifertPhi_neg`).

See more: marino-chern-simons-theory p.12
Convention: for positive `p_j`, where `sign (H / P) = sign H`. -/
def seifertPhi (p : Fin n → ℕ) (q : Fin n → ℤ) : ℚ :=
  3 * ((seifertH p q).sign : ℚ) + ∑ j, (12 * dedekindSum (q j) (p j) - (q j : ℚ) / (p j : ℚ))

/-- The term under the sum over `β` in the first display of the page (labelled `almostfin`),
for `U(N)` at level `k` and the data `p_j / q_j`, as a function of the weight `β` in the orthonormal
basis: with `l = k + N`, `P = ∏ p_m`, `H = P ∑ q_j / p_j` and the positive roots `e_i - e_j`,
`i < j`, it is `exp (-iπ H |β|² / (l P))` times the product over the positive roots `α` of
`∏_m (-2i) sin (π (β·α) / (l p_m))`, divided by `(sin (π (β·α) / l))^(n-2)`. It is a power of `2i`
times the signed sum over `x` of the functions `f(β, x)` of the source, by
`FurtherTheory.seifertSurgerySummand_eq_sum_weightFunction`. For pairwise coprime `p_j ≥ 2` and
`H = ±1` its sum over the weights off the walls is, up to the constants of the page, the partition
function of the Seifert manifold, by `ChernSimons.unitaryPlumbingValue_seifertStar`.

See more: marino-chern-simons-theory p.11
Convention: the first display's factor under the sum, without the constants in front: `sin^(n-2)` below, unlike `f(β,x)` with `(2i sin)^(n-2)`: it is `(2i)^((n-2)D)` times their signed sum over `x`; `β` may be complex; zero denominators: division by zero, the limit at `β·α = 0` for `p_m > 0`, `n ≥ 3`. -/
noncomputable def seifertSurgerySummand (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (β : Fin N → ℂ) :
    ℂ :=
  Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * ∑ i, β i ^ 2) /
      (((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ))) *
    ∏ i, ∏ j ∈ Ioi i,
      (∏ m, -2 * Complex.I * Complex.sin (π * (β i - β j) / (((k + N : ℕ) : ℂ) * (p m : ℂ)))) /
        Complex.sin (π * (β i - β j) / ((k + N : ℕ) : ℂ)) ^ ((n : ℤ) - 2)

/-- The function `f (β, x)` of the second display of the page (labelled `aga`), for `U(N)` at level
`k` and the data `p_j / q_j`, in the orthonormal basis: with `l = k + N`, `P = ∏ p_m` and
`H = P ∑ q_j / p_j` it is `exp (-iπ H β² / (l P)) exp (2πi β·x / l)` over the product, over the
positive roots `α = e_i - e_j`, `i < j`, of `(exp (πi β·α / l) - exp (-πi β·α / l))^(n-2)`. The term
of the first display is a signed sum of these functions over the Weyl group elements of the fibres:
`FurtherTheory.seifertSurgerySummand_eq_sum_weightFunction`. Divided by `∏ (1 - exp (-2πi β_i))` it
is the page's `h (β, x)`, and it has its periodicity in `β`, the display labelled `period`:
`ChernSimons.seifertWeightFunction_add_mul_root`.

See more: marino-chern-simons-theory p.11; marino-chern-simons-theory p.13
Convention: `U(N)` in the orthonormal basis of p.13, where both lattices are `ℤ^N`; at its poles, where the page's `f` has no value, it is `0`. -/
noncomputable def seifertWeightFunction (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (β x : Fin N → ℂ) : ℂ :=
  Complex.exp (-(π * Complex.I * (seifertH p q : ℂ) * ∑ i, β i ^ 2) /
      (((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ))) *
    Complex.exp (2 * π * Complex.I / ((k + N : ℕ) : ℂ) * ∑ i, β i * x i) /
    ∏ i, ∏ j ∈ Ioi i,
      (Complex.exp (π * Complex.I / ((k + N : ℕ) : ℂ) * (β i - β j)) -
        Complex.exp (-(π * Complex.I / ((k + N : ℕ) : ℂ) * (β i - β j)))) ^ ((n : ℤ) - 2)

/-- The set `M` of walls for `U(N)` at the shifted level `l`.  The closed alcove of `U(N)` consists
of the non-decreasing tuples of spread at most `l`; its wall is where two coordinates of such a
tuple are equal or differ by `l`.  `M` consists of the images of that wall under the permutations
of the coordinates and the translations by `l ℤ^N`.  So it consists of the tuples with two
coordinates congruent modulo `l`, the zeros of the denominator of the sum over the weights
(`FurtherTheory.mem_seifertWalls_iff`, `FurtherTheory.mem_seifertWalls_iff_prod_sin_eq_zero`).
Translations by the multiples of `l P` alone would leave out such zeros
(`FurtherTheory.zero_mem_seifertWalls_two_and_notMem`).

See more: marino-chern-simons-theory p.10; marino-chern-simons-theory p.13
Convention: the walls of the affine Weyl group `W ⋉ l ℤ^N`: we read the page's `l P α` as a likely misprint for `l α`, as its range `p + l α` suggests; as printed and as we read it, the `SU(2)` sum would have a zero denominator at `β = 0`, so our formal reading gives it no meaning there; in `U(N)`, `α ∈ ℤ^N`, upper and lower walls; real points, met with the weights by the sum. -/
def seifertWalls (N l : ℕ) : Set (Fin N → ℝ) :=
  {β | ∃ (w : Equiv.Perm (Fin N)) (t : Fin N → ℤ) (a : Fin N → ℝ),
    (Monotone a ∧ ∀ i j, a j - a i ≤ (l : ℝ)) ∧
      (∃ i j, i < j ∧ (a i = a j ∨ a j - a i = (l : ℝ))) ∧
      ∀ i, β (w i) = a i + (l : ℝ) * (t i : ℝ)}

open Classical in
/-- The left side of the last display of the page (labelled `residua`), the finite surgery sum for
one `x`: the sum of `f (n, x)` over the weights `n` of `Λ_w / l P Λ_r` outside the walls `M`.  The
signed sum of these sums over the Weyl group elements of the fibres is the surgery sum of the first
display: `FurtherTheory.sum_seifertSurgerySum_eq_sum_summand`.  For `U(N)` both lattices are `ℤ^N`,
and `[0, l P)^N` represents the quotient; for Seifert homology spheres and the `x` of these elements
other representatives give the same sum: `FurtherTheory.seifertSurgerySum_eq_sum_representatives`.

See more: marino-chern-simons-theory p.11; marino-chern-simons-theory p.13
Convention: `U(N)`: `Λ_w = Λ_r = ℤ^N` in the orthonormal basis of p.13, the quotient by its representatives in `[0, l P)^N`. -/
noncomputable def seifertSurgerySum (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (x : Fin N → ℂ) : ℂ :=
  ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
      (fun i => ((m i : ℕ) : ℝ)) ∉ seifertWalls N (k + N),
    seifertWeightFunction k p q (fun i => ((m i : ℕ) : ℂ)) x

/-- The prefactor of the contribution of the reducible connections for `U(N)` at level `k` in
the canonical framing, `d = N²`, `D = N (N - 1) / 2` positive roots, `g_s = 2πi / l`:
`(-1)^D / (N! (2πi)^N) exp (iπ d sign (H) / 4) exp (g_s Φ) / P^(N/2)`, `Φ = -N (N² - 1) φ / 24`.
It is the constant of the surgery formula: for pairwise coprime `p_j ≥ 2` and `H = ±1` the partition
function in the canonical framing is this prefactor times `(2πi / l)^N`, a power of `i / 2` and the
sum of `ChernSimons.seifertSurgerySummand` over the weights of a period off the walls, translated by
`0` or `1 / 2` (`ChernSimons.unitaryPlumbingValue_seifertStar`).

See more: marino-chern-simons-theory p.12
Convention: for positive `p_j`; for `U(N)` `ℤ^N` takes the place of both lattices, the ratio of their volumes `1`; `d` and `d y` add up over `SU(N)` (`d = N² - 1`, `y = N`) and `U(1)` (`d = 1`, `y = 0`), so `d y / 12 = N (N² - 1) / 12`, the page's `ρ²`, and `exp (-iπ d y φ / (12 l)) = exp (g_s Φ)`. -/
noncomputable def seifertSurgeryPrefactor (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) : ℂ :=
  (-1) ^ (N * (N - 1) / 2) *
      Complex.exp (π * Complex.I * ((seifertH p q).sign : ℂ) * (N : ℂ) ^ 2 / 4) *
      Complex.exp (2 * π * Complex.I / ((k + N : ℕ) : ℂ) *
        (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) /
    ((N.factorial : ℂ) * (2 * π * Complex.I) ^ N *
      ((Real.sqrt ((∏ m, p m : ℕ) : ℝ) : ℂ)) ^ N)

/-- The integral of `F` over `C^N`, `C` the line `ω ℝ` oriented by increasing real parameter:
`ω^N ∫_{ℝ^N} F (ω u) du`. In one variable this is the limit of Mathlib's curve integrals over the
segments of the line (`ChernSimons.tendsto_curveIntegral_rotatedContourIntegral`), and in several
variables an iterated integral (`ChernSimons.rotatedContourIntegral_succ`). It depends on the
direction of `ω` alone (`ChernSimons.rotatedContourIntegral_real_mul`).

See more: marino-chern-simons-theory p.11
Convention: a generalisation in the direction: the page's line from `(-1+i)∞` to `(1-i)∞` is `ω = exp (-iπ/4)`, its image in eigenvalues `exp (iπ/4)`; meant for `‖ω‖ = 1`, any `ω ≠ 0` of that direction giving the same value; where the integrand is not integrable the value is `0`. -/
noncomputable def rotatedContourIntegral (ω : ℂ) (F : (Fin N → ℂ) → ℂ) : ℂ :=
  ω ^ N * ∫ u : Fin N → ℝ, F fun i => ω * (u i : ℂ)

/-- The contribution of the trivial connection to the `U(N)` partition function at level `k` of the
Seifert manifold with the data `p_j / q_j`: the term `t = 0` of the display labelled `fians`.  It is
the prefactor of the reducible connections times the integral over `C^N` of the signed sum of
`f (β, x)` over the Weyl group elements `w_1, …, w_n` of the fibres, `x = ∑ w_m(ρ) / p_m`.  The
contour `C` is the line through the origin that the sign of `H` fixes, of the direction
`exp (-iπ/4)` for `H > 0` and `exp (iπ/4)` for `H < 0`; another direction `ω` may be given.  The
factor `(2πi / l)^N` is the Jacobian of `β ↦ 2πi β / l`, which turns the signed sum into the
eigenvalue integrand at `t = 0`: in these variables it is the display itself, by
`FurtherTheory.seifertTrivialContribution_eq_eigenvalues`.  For `H = ±1` and pairwise coprime
`p_j ≥ 2` the partition function is this contribution less the residues at the walls:
`ChernSimons.unitaryPlumbingValue_seifertStar_eq_trivialContribution_sub`.

Convention: for `H ≠ 0`. `C` is the page's line, fixed by the sign of `H`, unless another direction `ω` is given. It runs by increasing real part for either sign of `H`, which gives the term of the partition function: for `H < 0` `(-1)^N` times the page's value. In full, with that line: For `H < 0` the value is the complex conjugate of that of the mirror image. Read over `C` turned clockwise by `π/2`, the formula is `(-1)^N` times it: by that the 3-sphere, `X(1/±1)`, has two values, `±1/√l` for `U(1)`, and, read that way, the identity `residua` would fail. 

For the mirror image and the conjugate line it is the complex conjugate
(`FurtherTheory.seifertTrivialContribution_neg`).  All lines in the open quadrant of `C` give the
same value (`ChernSimons.seifertTrivialContribution_eq_of_direction`).

See more: marino-chern-simons-theory p.11; marino-chern-simons-theory p.12 -/
noncomputable def seifertTrivialContribution (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (ω : ℂ := Complex.exp (-(π * Complex.I * ((seifertH p q).sign : ℂ)) / 4)) : ℂ :=
  seifertSurgeryPrefactor N k p q * (2 * π * Complex.I / ((k + N : ℕ) : ℂ)) ^ N *
    rotatedContourIntegral (N := N) ω fun β =>
      ∑ w : Fin n → Equiv.Perm (Fin N), (∏ m, ((Equiv.Perm.sign (w m) : ℤ) : ℂ)) *
        seifertWeightFunction k p q β fun i =>
          ∑ m, (((N : ℂ) - 1) / 2 - ((w m i : ℕ) : ℂ)) / (p m : ℂ)

/-- The residue of a function of `r` variables at a point, in one variable after another, the first
variable first. -/
noncomputable def iteratedResidue : {r : ℕ} → ((Fin r → ℂ) → ℂ) → (Fin r → ℂ) → ℂ
  | 0, h, a => h a
  | _ + 1, h, a => iteratedResidue
      (fun β => TopologicalRecursion.residue (fun z => h (Fin.cons z β)) (a 0)) (Fin.tail a)

/-- The residue terms of the last display of the page (labelled `residua`): `(2πi)^r` times the sum,
over the points `n` of `M`, of the residues at `β = n` of `h (β) = f (β) / ∏ (1 - exp (-2πi β_i))`.
In one variable that display holds for these terms:
`FurtherTheory.SeifertRankOne.sum_add_residueTerms_eq_sum_integrals`. In every rank the surgery sums
are the contour integral less the integrals of the residue terms of one coordinate at a time:
`FurtherTheory.SeifertSplitting.sum_seifertSurgerySum_eq_integral_sub_residueTerms`. Off the walls
the terms are those of the page, `(2πi)^r` times the sum of the limits of `∏ (β_i - n_i) h (β)`, by
`ChernSimons.seifertResidueTerms_eq_sum_limits`; in the sum over all points on the walls the order
of the variables is harmless, by `ChernSimons.seifertResidueTerms_fibreSum_comp_perm`.

See more: marino-chern-simons-theory p.11
Convention: meant for meromorphic `f`, arbitrary for others; one variable after another, `β_1` first: where walls meet the point, the page's limit diverges and the order matters, but not in the sum over all walls of a function that the Weyl group fixes; elsewhere it is the page's limit. -/
noncomputable def seifertResidueTerms {r : ℕ} (f : (Fin r → ℂ) → ℂ) (M : Finset (Fin r → ℂ)) : ℂ :=
  (2 * π * Complex.I) ^ r * ∑ a ∈ M,
    iteratedResidue (fun β => f β / ∏ i, (1 - Complex.exp (-(2 * π * Complex.I) * β i))) a

/-- The eigenvalue integrand of the reducible connection `t ∈ ℤ^N` at the shifted level `l`:
`exp (-|β|² / (2 ĝ) - l ⟨t, β⟩) ∏_{i<j} ∏_m 2 sinh (β_{ij} / (2 p_m)) / (2 sinh (β_{ij} / 2))^(n-2)`;
the trivial connection is `t = 0`. Up to a constant factor its integral for `t = 0` is the
contribution of the trivial connection, for Seifert homology spheres:
`ChernSimons.exists_seifertTrivialContribution_eq_eigenvalueIntegral`. A reducible connection is
given by `t` modulo `H`: when the eigenvalues move by `2πi P s`, the integrand of `t` becomes that
of `t + H s`, up to a sign (`ChernSimons.exists_seifertEigenvalueIntegrand_add_smul`).

See more: marino-chern-simons-theory p.12
See more: marino-chern-simons-theory p.13
Convention: meant for `g ≠ 0` and positive `p_m`, a quotient by zero being `0` outside; where two eigenvalues coincide it gives `0`, the limit for `n ≥ 3`, on a null set of the contour; the measure factor `(2π)^(-N)` is not included. -/
noncomputable def seifertEigenvalueIntegrand (p : Fin n → ℕ) (g : ℂ) (l : ℕ) (t : Fin N → ℤ)
    (β : Fin N → ℂ) : ℂ :=
  Complex.exp (-(∑ i, β i ^ 2) / (2 * g) - (l : ℂ) * ∑ i, (t i : ℂ) * β i) *
    ∏ i, ∏ j ∈ Ioi i,
      (∏ m, 2 * Complex.sinh ((β i - β j) / (2 * (p m : ℂ)))) /
        (2 * Complex.sinh ((β i - β j) / 2)) ^ ((n : ℤ) - 2)

end ChernSimons

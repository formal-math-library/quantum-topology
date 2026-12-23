/-
Tests for the operator of a connection on a three-manifold and its spectral flow modulo eight.
-/
import Canon.Gauge.SpectralFlow
import Canon.Analysis.SpectralFlow.Sanity
import Canon.Gauge.Connection.Sanity
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Gauge.TwistedCohomology.Sanity
import Canon.Manifold.HodgeStar.Sanity
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.HantzscheWendtCohomology
import Canon.Lemmas.Gauge.SpectralFlowConjugation
import Canon.Lemmas.Gauge.SpectralFlowTorusShift
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.SpectralFlow.Flow
import Canon.Lemmas.SpectralFlow.Negation
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.HalfTurn
import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Lemmas.Analysis.TorusCrossSystem
import Canon.Lemmas.Analysis.TorusFourierDeriv

/-!
# Tests for `Gauge.IsSpectralFlow`

The count of eigenvalues passing through zero on which the definition rests
(`SpectralFlow.IsSpectralFlow`) is first tested by itself, on paths of operators whose
eigenvalues are known: one eigenvalue rising or falling through zero, staying on one side,
starting or ending at zero, or jumping; a path of symmetric matrices with turning eigenvectors;
an infinite family of eigenvalues; and the sum of the signatures of the crossing operators, which
is the form of the spectral flow for differentiable paths.  It adds up along a path made of two
pieces, vanishes for a constant path, changes sign when the path is run backwards, and is even
for complex-linear operators.

The operator `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)` is computed on Euclidean three-space, where for
the trivial connection it is `(a, b) ↦ (curl a - grad b, div a)`, and explicit eigenvectors are
given for every real number.  The path `t ↦ t • A` of the definition runs from the trivial
connection to `A`, and for a given metric and orientation a connection has at most one spectral
flow modulo eight.  An eigenvalue zero counts as non-negative at the start of the path and as
negative at its end: the class is that of the integer counted by partitions less the
multiplicity of the eigenvalue zero of the operator of `A`, and the two agree when zero is not
an eigenvalue there.  The class is zero for a group with zero Lie algebra; for the trivial
connection and for an abelian group nothing flows, and the class is minus that multiplicity;
there is none in dimension one, nor on Euclidean three-space.

Reversing the orientation changes the sign of the operator.  It sends the spectral flow modulo
eight `i` of a connection to `-i` less the multiplicities of the eigenvalue zero of the
operators of the connection and of the trivial connection, and so it conjugates the factor
`exp(-2πi (h_θ / 8 + I_A / 4 + h_A / 8))` with which the connection enters the formula of the
source, `h_θ` and `h_A` being these two multiplicities.

The rule for the eigenvalue zero is forced by this symmetry.  Among the rules that take off `c`
times the multiplicity of zero at the connection and add `c'` times that at the trivial
connection, the rule of the definition, `c = 1` and `c' = 0`, makes the integer
`2 I_A + h_A + h_θ` of the source's exponent change sign with the orientation, for every
connection; and it is the only one that does so for the flat `SU(2)`-connections on the
half-turn manifold.

The term `h_θ / 8` of this exponent is the constant of the source.  The formula of Freed and
Gompf (Ohtsuki p.102) has the constant `exp(-3πi (1 + b¹(M)) / 4)` before its sum, and the
eigenvalue zero of the operator of the trivial `SU(2)`-connection has the multiplicity
`3 (1 + b¹(M))`, the dimension of the space of harmonic forms with values in `su(2)`: twelve on
the torus, six on the half-turn manifold, three on the Hantzsche–Wendt manifold.  With the
constant written as in the source, the trivial connection enters the formula with the phase
one; where `b¹ = 0` and the multiplicity is three, as on the three-sphere, whose invariant is
positive, it does so for the rule of the definition alone among the four rules that count an
eigenvalue zero as non-negative or as negative at each end of the path.

On the flat three-torus `ℝ³ / ℤ³`, a closed oriented three-manifold, the operator of the trivial
connection is computed through the covering by `ℝ³`: by Fourier analysis its eigenvalues of
absolute value less than `2π` reduce to zero, with the pairs of forms with constant coefficients
in the Lie algebra as eigenvectors, a space of four times the dimension of the Lie algebra:
twelve for `SU(2)`.  Hence the spectral flow modulo eight of the trivial connection is the
class of minus four times the dimension of the Lie algebra there, for every group of matrices in
a finite-dimensional algebra: four for `SU(2)`, the class of `-12`.

For an arbitrary connection the operator is computed on Euclidean three-space and on the torus
in terms of the covariant derivatives `∂ⱼ + [A eⱼ, ·]`.  For the flat `SU(2)`-connection
`diag(i, -i) dx₀` on the torus this gives a spectral flow modulo eight equal to zero, and to
nothing else: along the path `t ↦ t diag(i, -i) dx₀` the twelve zero eigenvalues of the start
become four eigenvalues `0`, four eigenvalues `2 t` and four eigenvalues `-2 t`, the other
eigenvalues staying outside `[-3, 3]`, so that the operators have the spectral flow
`8 - 12 = -4`, and the four eigenvalues zero of the end are taken off: `-4 - 4 = -8`.  The same
integer `-4` is found along every path `t ↦ c t diag(i, -i) dx₀` from the trivial connection to
`diag(i, -i) dx₀` with `|c t| ≤ 1`.

On the torus every eigenspace has a dimension divisible by four, and every class is its own
negative.  The half-turn manifold, the quotient of the torus by
`(x, y, z) ↦ (x + 1/2, -y, -z)`, is a closed flat three-manifold on which this fails: the
operator of a connection there is the operator of the pulled-back connection on the torus,
restricted to the pairs of forms which the half turn preserves.  For the flat `SU(2)`-connection
`diag(i, -i) dx₀` the six zero eigenvalues of the start become two eigenvalues `0`, two
eigenvalues `2 t` and two eigenvalues `-2 t`, the operators have the spectral flow `4 - 6 = -2`
along the path and `2` along the reversed path, and the spectral flow modulo eight is four, the
class of `-2 - 2`, and nothing else; that of the trivial connection is two, the class of `-6`,
which is not its own negative.

On the Hantzsche–Wendt manifold, the quotient of the torus by the screw motions
`(x, y, z) ↦ (x + 1/2, -y + 1/2, -z)` and `(x, y, z) ↦ (-x, y + 1/2, -z + 1/2)`, a closed flat
three-manifold, each of the forms `dx₀`, `dx₁`, `dx₂` is reversed by one of the screw motions.
There the kernel of the operator of the trivial connection contains no one-form: it consists
of the three-forms with a constant coefficient in the Lie algebra, a space of dimension three
for `SU(2)`; nothing flows, and the spectral flow modulo eight of the trivial connection is
five, the class of `-3`, and nothing else.  The cohomology of degree one of the trivial
connection vanishes there, and that of degree zero has dimension three for `SU(2)`.

Conjugation by an element `u` of the group, a gauge transformation which is constant on the
manifold, does not change the spectral flow modulo eight: the operators of `u⁻¹ A u` along its
path are those of `A` carried over by a linear equivalence of the pairs of forms, which commutes
with the Hodge star.  So the connection `diag(-i, i) dx₀`, the transform of `diag(i, -i) dx₀`
by the element `[[0, 1], [-1, 0]]` of `SU(2)`, has the class zero on the torus and four on the
half-turn manifold, as `diag(i, -i) dx₀` has.

A gauge transformation carries the operator of a connection to that of its transform, so the
two operators have the same eigenvalues with the same multiplicities; unless it is constant, it
need not carry the straight path of the one connection to that of the other.  On the torus the
connection `2π diag(i, -i) dx₀` is gauge equivalent to the trivial connection, being its
transform by `cos (2π x₀) + sin (2π x₀) diag(i, -i)`.  The operators of `x diag(i, -i) dx₀` and
of `(x - π) diag(i, -i) dx₀` are conjugate by the function `diag(e^{2πi x₀}, 1)`, so the path
`t ↦ 2π t diag(i, -i) dx₀` is followed through the window `[-3, 3]` near `t = 0`, `1/2` and `1`
and through the window `[-1, 1]` in between.  The operators have the spectral flow `-4` up to
`t = 1/4`, where the twelve zero eigenvalues of the start split as before, zero from `t = 1/4`
to `t = 3/4`, although the eigenvalue zero has the multiplicity twelve again at `t = 1/2`, and
`4` from `t = 3/4` on.  So they have the spectral flow zero along the path, the eigenvalue zero
of its end has the multiplicity twelve, and the spectral flow modulo eight is four and nothing
else, as for the trivial connection.

The flat connections `π diag(i, -i) dx₀` and `(π / 2) diag(i, -i) dx₀` on the torus show that the
whole path from the trivial connection to the connection counts, and nothing beyond it.  The
operators of the connections `x diag(i, -i) dx₀` have the spectral flow `-4` from `x = 0` to
`x = π / 2` and `4` from there to `x = π`.  So the class of `π diag(i, -i) dx₀` is four, the class
of `0 - 12`, and not that of `-4 - 12`, which half of the path gives; that of
`(π / 2) diag(i, -i) dx₀` is zero, the class of `-4 - 4`, and not that of `0 - 4`, which the path of
twice the length gives.

On the Hantzsche–Wendt manifold, where the eigenvalue zero of the operator of the trivial
connection has the multiplicity three, as on the three-sphere, the rule for the eigenvalue zero
is the only one of the four rules, which count it as non-negative or as negative at each end of
the path, for which the trivial connection enters the formula of the source with the phase one.

The connection `(E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2` on the torus, where `E₀ = diag(i, -i)`,
`E₁ = [[0, 1], [-1, 0]]` and `E₂ = [[0, i], [i, 0]]`, is an example which tells the operator from
its negative.  In the coordinates of `su(2)` in which the brackets with the `Eⱼ / 2` are cross
products, the operators along its path act on the twelve-dimensional space of the pairs of forms
with constant coefficients as the multiples `t L` of an operator `L` with `L ^ 2 = L + 2`, whose
eigenvalues are `2`, four times, and `-1`, eight times; by Fourier analysis they have no other
eigenvalues in `[-3, 3]`.  So four of the twelve zero eigenvalues of the start move up and eight
move down: the operators have the spectral flow `4 - 12 = -8`, zero is not an eigenvalue at the
end, and the spectral flow modulo eight is zero and nothing else.  For the reversed orientation,
whose operators are the negatives, it is four, the class of `8 - 12`.
-/

namespace Gauge

open scoped Manifold ContDiff
open Module
open IsSpectralFlow (oddSignatureOperator)

set_option maxSynthPendingDepth 3

/-- Euclidean three-space, the model space of the three-manifolds of these tests. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Count

/-- A family of linear operators defined on the whole of a real vector space, as a family of
partially defined operators.  On such families, with known eigenvalues, the count of eigenvalues
passing through zero on which `Gauge.IsSpectralFlow` rests is tested. -/
def IsSpectralFlow.family {V : Type*} [AddCommGroup V] [Module ℝ V] (D : ℝ → End ℝ V) (t : ℝ) :
    V →ₗ.[ℝ] V :=
  (D t).toPMap ⊤

/-- One eigenvalue moving continuously: the spectral flow over `[α, β]` of the operators
`x ↦ c t • x` on the real line is `1` if `c` passes from negative to non-negative, `-1` if it
passes from non-negative to negative, and `0` otherwise, and it is no other integer. -/
theorem IsSpectralFlow.family_smul_one_iff {c : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn c (Set.Icc α β)) (n : ℤ) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family fun t => c t • (1 : End ℝ ℝ)) α β n ↔
      n = (if 0 ≤ c β then 1 else 0) - (if 0 ≤ c α then 1 else 0) :=
  SpectralFlow.isSpectralFlow_smul_one_iff hαβ hc n

/-- An eigenvalue rising through zero gives spectral flow one. -/
theorem IsSpectralFlow.family_rising (n : ℤ) :
    SpectralFlow.IsSpectralFlow
      (IsSpectralFlow.family fun t => (t - 1 / 2) • (1 : End ℝ ℝ)) 0 1 n ↔ n = 1 :=
  SpectralFlow.isSpectralFlow_rising n

/-- An eigenvalue falling through zero gives spectral flow minus one. -/
theorem IsSpectralFlow.family_falling (n : ℤ) :
    SpectralFlow.IsSpectralFlow
      (IsSpectralFlow.family fun t => (1 / 2 - t) • (1 : End ℝ ℝ)) 0 1 n ↔ n = -1 :=
  SpectralFlow.isSpectralFlow_falling n

/-- An eigenvalue that stays positive gives spectral flow zero. -/
theorem IsSpectralFlow.family_positive (n : ℤ) :
    SpectralFlow.IsSpectralFlow
      (IsSpectralFlow.family fun t => (t + 1) • (1 : End ℝ ℝ)) 0 1 n ↔ n = 0 := by
  rw [IsSpectralFlow.family_smul_one_iff (c := fun t => t + 1) zero_le_one (by fun_prop)]
  norm_num

/-- An eigenvalue that rises above zero and falls below it again gives spectral flow zero. -/
theorem IsSpectralFlow.family_arch (n : ℤ) :
    SpectralFlow.IsSpectralFlow
      (IsSpectralFlow.family fun t => (1 / 4 - (t - 1) ^ 2) • (1 : End ℝ ℝ)) 0 2 n ↔ n = 0 :=
  SpectralFlow.isSpectralFlow_arch_iff n

/-- An eigenvalue zero at the start counts as non-negative: an eigenvalue that starts at zero
and becomes positive gives spectral flow zero, one that becomes negative gives minus one. -/
theorem IsSpectralFlow.family_from_zero (n : ℤ) :
    (SpectralFlow.IsSpectralFlow (IsSpectralFlow.family fun t => t • (1 : End ℝ ℝ)) 0 1 n ↔
        n = 0) ∧
      (SpectralFlow.IsSpectralFlow (IsSpectralFlow.family fun t => (-t) • (1 : End ℝ ℝ)) 0 1 n ↔
        n = -1) :=
  ⟨SpectralFlow.isSpectralFlow_from_zero_up n, SpectralFlow.isSpectralFlow_from_zero_down n⟩

/-- An eigenvalue zero at the end counts as non-negative: an eigenvalue that starts negative and
ends at zero gives spectral flow one, one that starts positive and ends at zero gives zero. -/
theorem IsSpectralFlow.family_to_zero (n : ℤ) :
    (SpectralFlow.IsSpectralFlow
        (IsSpectralFlow.family fun t => (t - 1) • (1 : End ℝ ℝ)) 0 1 n ↔ n = 1) ∧
      (SpectralFlow.IsSpectralFlow
        (IsSpectralFlow.family fun t => (1 - t) • (1 : End ℝ ℝ)) 0 1 n ↔ n = 0) :=
  ⟨SpectralFlow.isSpectralFlow_up_to_zero n, SpectralFlow.isSpectralFlow_down_to_zero n⟩

/-- **Zero at the end, with its multiplicity taken off.** When the multiplicity of the eigenvalue
zero at the end of the path is taken off the count, as `Gauge.IsSpectralFlow` does, an
eigenvalue zero at the end counts as negative: an eigenvalue that starts negative and ends at
zero gives zero, one that starts positive and ends at zero gives minus one. -/
theorem IsSpectralFlow.family_to_zero_sub_eigenCount (n : ℤ) :
    (SpectralFlow.IsSpectralFlow
        (IsSpectralFlow.family fun t => (t - 1) • (1 : End ℝ ℝ)) 0 1 n ↔
      n - SpectralFlow.eigenCount
        (IsSpectralFlow.family (fun t => (t - 1) • (1 : End ℝ ℝ)) 1) {0} = 0) ∧
      (SpectralFlow.IsSpectralFlow
        (IsSpectralFlow.family fun t => (1 - t) • (1 : End ℝ ℝ)) 0 1 n ↔
      n - SpectralFlow.eigenCount
        (IsSpectralFlow.family (fun t => (1 - t) • (1 : End ℝ ℝ)) 1) {0} = -1) := by
  have h1 : SpectralFlow.eigenCount
      (IsSpectralFlow.family (fun t => (t - 1) • (1 : End ℝ ℝ)) 1) {0} = 1 := by
    unfold IsSpectralFlow.family
    rw [SpectralFlow.eigenCount_scalar]
    simp
  have h2 : SpectralFlow.eigenCount
      (IsSpectralFlow.family (fun t => (1 - t) • (1 : End ℝ ℝ)) 1) {0} = 1 := by
    unfold IsSpectralFlow.family
    rw [SpectralFlow.eigenCount_scalar]
    simp
  rw [h1, h2]
  refine ⟨(IsSpectralFlow.family_to_zero n).1.trans ?_,
    (IsSpectralFlow.family_to_zero n).2.trans ?_⟩
  · constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

/-- A family whose eigenvalue jumps from zero to one has no spectral flow. -/
theorem IsSpectralFlow.not_family_jump (n : ℤ) :
    ¬ SpectralFlow.IsSpectralFlow
      (IsSpectralFlow.family fun t => (if t < 1 / 2 then (0 : ℝ) else 1) • (1 : End ℝ ℝ))
      0 1 n :=
  SpectralFlow.not_isSpectralFlow_jump n

/-- A continuous path of symmetric operators on a finite-dimensional inner product space has
exactly one spectral flow: the number of non-negative eigenvalues of the last operator minus
that of the first, each counted with multiplicity. -/
theorem IsSpectralFlow.family_iff_of_isSymmetric {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {D : ℝ → W →ₗ[ℝ] W} {α β : ℝ} (hαβ : α ≤ β)
    (hsymm : ∀ t ∈ Set.Icc α β, (D t).IsSymmetric)
    (hcont : ∀ v, ContinuousOn (fun t => D t v) (Set.Icc α β)) (n : ℤ) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family D) α β n ↔
      n = (SpectralFlow.eigenCount ((D β).toPMap ⊤) (Set.Ici 0) : ℤ) -
        SpectralFlow.eigenCount ((D α).toPMap ⊤) (Set.Ici 0) :=
  SpectralFlow.isSpectralFlow_iff_of_isSymmetric hαβ hsymm hcont n

/-- The path of symmetric matrices `!![t, 1 - t²; 1 - t², -2]`, whose eigenvectors turn with
`t`, runs from a matrix with eigenvalues `-1, -2` to one with eigenvalues `1, -2`: its spectral
flow over `[-1, 1]` is one. -/
theorem IsSpectralFlow.family_turning (n : ℤ) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family fun t : ℝ =>
      Matrix.toEuclideanLin (!![t, 1 - t ^ 2; 1 - t ^ 2, -2] : Matrix (Fin 2) (Fin 2) ℝ))
      (-1) 1 n ↔ n = 1 :=
  SpectralFlow.isSpectralFlow_turning_iff n

/-- Infinitely many eigenvalues: the operators with eigenvalues `i + t`, `i ∈ ℤ`, on finitely
supported sequences (`-√-1 d/dθ + t` on the circle, in Fourier coefficients) have spectral flow
one over `[0, 1]`, where the eigenvalue `-1 + t` arrives at zero. -/
theorem IsSpectralFlow.family_shift (n : ℤ) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family SpectralFlow.shiftFamily) 0 1 n ↔
      n = 1 :=
  SpectralFlow.isSpectralFlow_shiftFamily_iff n

/-- The sum of the signatures of the crossing operators.  Let the operators `D t` be diagonal in
a fixed finite basis, with eigenvalues `lam i t` continuous in `t`, and let `ε > 0` be such that
no `lam i α + ε'` and no `lam i β + ε'` with `0 < ε' ≤ ε` vanishes and the derivative of `lam i`
does not vanish where `lam i t + ε = 0`.  Then the spectral flow is the sum, over the times `t`
in the open interval at which `D t + ε` has a kernel, of the signs of the derivatives of the
eigenvalues that vanish there: the signature of the crossing operator of `D + ε` at `t`. -/
theorem IsSpectralFlow.family_iff_finsum_sign_deriv {V ι : Type*} [AddCommGroup V]
    [Module ℝ V] [Fintype ι] (b : Basis ι ℝ V) {D : ℝ → End ℝ V} (lam : ι → ℝ → ℝ)
    (hD : ∀ t i, D t (b i) = lam i t • b i) {α β ε : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) (hε : 0 < ε)
    (hα : ∀ i, ∀ ε' ∈ Set.Ioc 0 ε, lam i α + ε' ≠ 0)
    (hβ : ∀ i, ∀ ε' ∈ Set.Ioc 0 ε, lam i β + ε' ≠ 0)
    (htrans : ∀ i, ∀ t ∈ Set.Icc α β, lam i t + ε = 0 → deriv (lam i) t ≠ 0) (n : ℤ) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family D) α β n ↔
      n = ∑ i, ∑ᶠ t ∈ {t ∈ Set.Ioo α β | lam i t + ε = 0},
        (SignType.sign (deriv (lam i) t) : ℤ) :=
  SpectralFlow.isSpectralFlow_iff_finsum_sign_deriv_of_diag b lam hD hαβ hc hε hα hβ htrans n

/-- Spectral flows over adjacent intervals add up: the spectral flow of a path joined from two
is the sum of theirs. -/
theorem IsSpectralFlow.family_trans {V : Type*} [AddCommGroup V] [Module ℝ V] {D : ℝ → End ℝ V}
    {α β γ : ℝ} {n m : ℤ}
    (h₁ : SpectralFlow.IsSpectralFlow (IsSpectralFlow.family D) α β n)
    (h₂ : SpectralFlow.IsSpectralFlow (IsSpectralFlow.family D) β γ m) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family D) α γ (n + m) :=
  h₁.trans h₂

/-- The spectral flow of a constant path is zero. -/
theorem IsSpectralFlow.family_const {V : Type*} [AddCommGroup V] [Module ℝ V] {T : End ℝ V}
    {α β : ℝ} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (IsSpectralFlow.family fun _ => T) α β n) : n = 0 :=
  SpectralFlow.IsSpectralFlow.eq_zero_of_const h

/-- Running a path backwards changes the sign of the spectral flow. -/
theorem IsSpectralFlow.family_reverse {V : Type*} [AddCommGroup V] [Module ℝ V] {D : ℝ → End ℝ V}
    {α β : ℝ} {n : ℤ} (h : SpectralFlow.IsSpectralFlow (IsSpectralFlow.family D) α β n) :
    SpectralFlow.IsSpectralFlow (IsSpectralFlow.family fun t => D (-t)) (-β) (-α) (-n) :=
  h.reverse

/-- The number of eigenvalues of an operator in `{μ}`, counted with multiplicity, is the
multiplicity of the eigenvalue `μ`: the dimension of its eigenspace. -/
theorem eigenCount_singleton {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ.[ℝ] V) (μ : ℝ) :
    SpectralFlow.eigenCount T {μ} = finrank ℝ (SpectralFlow.eigenspace T μ) := by
  unfold SpectralFlow.eigenCount SpectralFlow.spectralSubspace
  rw [iSup_singleton]

/-- The number of eigenvalues in a set of reals of a complex-linear operator, each counted with
the real dimension of its eigenspace, is even: the eigenspaces are complex subspaces. -/
theorem even_eigenCount_of_complex {V : Type*} [AddCommGroup V] [Module ℂ V] (T : End ℂ V)
    (s : Set ℝ) :
    Even (SpectralFlow.eigenCount ((T.restrictScalars ℝ).toPMap ⊤) s) := by
  have hspec : SpectralFlow.spectralSubspace ((T.restrictScalars ℝ).toPMap ⊤) s =
      (⨆ μ ∈ s, T.eigenspace ((μ : ℝ) : ℂ)).restrictScalars ℝ := by
    unfold SpectralFlow.spectralSubspace
    rw [Submodule.restrictScalars_iSup]
    refine iSup_congr fun μ => ?_
    rw [Submodule.restrictScalars_iSup]
    refine iSup_congr fun _ => ?_
    ext x
    rw [SpectralFlow.eigenspace_toPMap, End.mem_eigenspace_iff, Submodule.restrictScalars_mem,
      End.mem_eigenspace_iff, LinearMap.restrictScalars_apply, Complex.coe_smul]
  unfold SpectralFlow.eigenCount
  rw [hspec]
  have h2 := finrank_real_of_complex (⨆ μ ∈ s, T.eigenspace ((μ : ℝ) : ℂ) : Submodule ℂ V)
  have h3 : finrank ℝ ((⨆ μ ∈ s, T.eigenspace ((μ : ℝ) : ℂ)).restrictScalars ℝ : Submodule ℝ V) =
      finrank ℝ (⨆ μ ∈ s, T.eigenspace ((μ : ℝ) : ℂ) : Submodule ℂ V) := rfl
  rw [h3, h2]
  exact even_two_mul _

/-- **Complex-linear operators.** The spectral flow of a family of complex-linear operators is
even: every eigenvalue is counted with the real dimension of its eigenspace, which is a complex
subspace. -/
theorem IsSpectralFlow.family_even_of_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    {D : ℝ → End ℂ V} {α β : ℝ} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (IsSpectralFlow.family fun t => (D t).restrictScalars ℝ) α β n) : Even n := by
  obtain ⟨k, t, a, -, -, -, rfl⟩ := h.isPartitionCount
  refine Finset.even_sum _ fun i _ => ?_
  have h1 := even_eigenCount_of_complex (D (t (i + 1))) (Set.Icc 0 (a i))
  have h2 := even_eigenCount_of_complex (D (t i)) (Set.Icc 0 (a i))
  exact ((Int.even_coe_nat _).mpr h1).sub ((Int.even_coe_nat _).mpr h2)

end Count

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

/-! ### The operator -/

/-- A pair `(a, b)` lies in the domain of the operator exactly when `a` is a smooth one-form and
`b` a smooth three-form with values in the Lie algebra whose Hodge duals are smooth forms with
values in the Lie algebra. -/
theorem Connection.mem_domain_oddSignatureOperator {A : Connection I M G}
    {p : ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A g o).domain ↔
      p.1 ∈ lieAlgebraForms I M G 1 ∧ p.2 ∈ lieAlgebraForms I M G 3 ∧
        Manifold.hodgeStar g o 2 p.1 ∈ lieAlgebraForms I M G 2 ∧
        Manifold.hodgeStar g o 0 p.2 ∈ lieAlgebraForms I M G 0 := by
  simp only [oddSignatureOperator, Submodule.mem_inf, Submodule.mem_prod,
    Submodule.mem_comap, LinearMap.prodMap_apply, and_assoc]

/-- The value of the operator on a pair `(a, b)` of its domain is
`(⋆d_A a - d_A ⋆b, d_A ⋆a)`. -/
theorem IsSpectralFlow.oddSignatureOperator_apply (A : Connection I M G)
    (p : (oddSignatureOperator A g o).domain) :
    oddSignatureOperator A g o p =
      (Manifold.hodgeStar g o 1 (A.covariantExtDeriv p.1.1) -
          A.covariantExtDeriv (Manifold.hodgeStar g o 0 p.1.2),
        A.covariantExtDeriv (Manifold.hodgeStar g o 2 p.1.1)) :=
  rfl

/-- The domain of the operator does not depend on the connection. -/
theorem Connection.domain_oddSignatureOperator (A B : Connection I M G) :
    (oddSignatureOperator A g o).domain = (oddSignatureOperator B g o).domain :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- For the trivial connection the covariant exterior derivative is the exterior derivative. -/
theorem Connection.covariantExtDeriv_trivial_eq_extDeriv {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    (Connection.trivial I M G).covariantExtDeriv η = Manifold.extDeriv I η := by
  change Manifold.extDeriv I η + Manifold.wedgeOne I (commutator 𝔸)
    (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) η = _
  rw [Manifold.wedgeOne_zero_left, add_zero]

/-- For the trivial connection the operator is `(a, b) ↦ (⋆da - d⋆b, d⋆a)`. -/
theorem IsSpectralFlow.oddSignatureOperator_trivial_apply
    (p : (oddSignatureOperator (Connection.trivial I M G) g o).domain) :
    oddSignatureOperator (Connection.trivial I M G) g o p =
      (Manifold.hodgeStar g o 1 (Manifold.extDeriv I p.1.1) -
          Manifold.extDeriv I (Manifold.hodgeStar g o 0 p.1.2),
        Manifold.extDeriv I (Manifold.hodgeStar g o 2 p.1.1)) := by
  rw [IsSpectralFlow.oddSignatureOperator_apply]
  simp only [Connection.covariantExtDeriv_trivial_eq_extDeriv]

omit [FiniteDimensional ℝ E] in
/-- In a commutative algebra the bracket vanishes, and the covariant exterior derivative of any
connection is the exterior derivative. -/
theorem Connection.covariantExtDeriv_eq_extDeriv_of_commutative {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (A : Connection I M G) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    A.covariantExtDeriv η = Manifold.extDeriv I η := by
  have h0 : commutator 𝔸 = 0 := by
    ext X Y
    simp [commutator]
  funext x
  ext v
  change (Manifold.extDeriv I η x + Manifold.wedgeOne I (commutator 𝔸) A.toFun η x) v = _
  rw [ContinuousAlternatingMap.add_apply, Manifold.wedgeOne_apply, h0]
  simp

/-- For an abelian group, inside a commutative algebra, the operator is the same for all
connections. -/
theorem IsSpectralFlow.oddSignatureOperator_eq_of_commutative {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (A B : Connection I M G) :
    oddSignatureOperator A g o = oddSignatureOperator B g o := by
  refine LinearPMap.ext rfl fun p hp hq => ?_
  rw [IsSpectralFlow.oddSignatureOperator_apply, IsSpectralFlow.oddSignatureOperator_apply]
  simp only [Connection.covariantExtDeriv_eq_extDeriv_of_commutative]

/-- In dimensions other than three the Hodge stars vanish and the operator is zero on its
domain. -/
theorem IsSpectralFlow.oddSignatureOperator_apply_of_finrank_ne (h : finrank ℝ E ≠ 3)
    (A : Connection I M G) (p : (oddSignatureOperator A g o).domain) :
    oddSignatureOperator A g o p = 0 := by
  have h0 : A.covariantExtDeriv (0 : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸) = 0 :=
    (A.covariantExtDerivLinear 0).map_zero
  have h2 : A.covariantExtDeriv (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] 𝔸) = 0 :=
    (A.covariantExtDerivLinear 2).map_zero
  rw [IsSpectralFlow.oddSignatureOperator_apply,
    Manifold.hodgeStar_of_ne g o (l := 1) (k := 2) (by omega),
    Manifold.hodgeStar_of_ne g o (l := 0) (k := 3) (by omega),
    Manifold.hodgeStar_of_ne g o (l := 2) (k := 1) (by omega), h0, h2, sub_zero]
  rfl

end General

section LowDegree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exterior derivative of a function, on a vector. -/
theorem extDeriv_zero_form_apply {f : X → X [⋀^Fin 0]→L[ℝ] V} {x : X}
    (hf : DifferentiableAt ℝ f x) (u : X) :
    extDeriv f x ![u] = fderiv ℝ (fun y => f y ![]) x u := by
  rw [extDeriv_apply hf, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have r0 : Fin.removeNth (0 : Fin 1) ![u] = ![] := Subsingleton.elim _ _
  simp [r0]

/-- The exterior derivative of a one-form `a`, on two vectors: `da (u, v) = ∂ᵤ (a v) - ∂ᵥ (a u)`. -/
theorem extDeriv_one_form_apply {a : X → X [⋀^Fin 1]→L[ℝ] V} {x : X}
    (ha : DifferentiableAt ℝ a x) (u v : X) :
    extDeriv a x ![u, v] =
      fderiv ℝ (fun y => a y ![v]) x u - fderiv ℝ (fun y => a y ![u]) x v := by
  rw [extDeriv_apply ha, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  have r0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j; fin_cases j; rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j; fin_cases j; rfl
  simp [r0, r1, sub_eq_add_neg]

/-- The exterior derivative of a two-form `β`, on three vectors:
`dβ (u, v, w) = ∂ᵤ (β (v, w)) - ∂ᵥ (β (u, w)) + ∂_w (β (u, v))`. -/
theorem extDeriv_two_form_apply {β : X → X [⋀^Fin 2]→L[ℝ] V} {x : X}
    (hβ : DifferentiableAt ℝ β x) (u v w : X) :
    extDeriv β x ![u, v, w] =
      fderiv ℝ (fun y => β y ![v, w]) x u - fderiv ℝ (fun y => β y ![u, w]) x v +
        fderiv ℝ (fun y => β y ![u, v]) x w := by
  rw [extDeriv_apply hβ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  have r0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j; fin_cases j <;> rfl
  have r1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext j; fin_cases j <;> rfl
  have r2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext j; fin_cases j <;> rfl
  simp [r0, r1, r2, sub_eq_add_neg, add_assoc]

end LowDegree

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On Euclidean three-space `⋆da` is the curl of the one-form `a`: its value on `eᵢ` is
`∂ᵢ₊₁ aᵢ₊₂ - ∂ᵢ₊₂ aᵢ₊₁`, indices modulo three. -/
theorem hodgeStar_extDeriv_one_form_euclidean
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] V}
    (ha : ContDiff ℝ ∞ a) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) 1 (Manifold.extDeriv (𝓡 3) a) x
        ![EuclideanSpace.single i 1] =
      fderiv ℝ (fun y => a y ![EuclideanSpace.single (i + 2) 1]) x
          (EuclideanSpace.single (i + 1) 1) -
        fderiv ℝ (fun y => a y ![EuclideanSpace.single (i + 1) 1]) x
          (EuclideanSpace.single (i + 2) 1) := by
  refine (Manifold.hodgeStar_two_form_euclidean _ x i).trans ?_
  rw [Manifold.extDeriv_self]
  exact extDeriv_one_form_apply (ha.differentiable (by simp)).differentiableAt _ _

/-- On Euclidean three-space `d⋆b` is the gradient of the coefficient of the three-form `b`: its
value on a vector `u` is the derivative along `u` of the function `b (e₀, e₁, e₂)`. -/
theorem extDeriv_hodgeStar_three_form_euclidean
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] V}
    (hb : ContDiff ℝ ∞ b) (x u : EuclideanSpace ℝ (Fin 3)) :
    Manifold.extDeriv (𝓡 3)
        (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 0 b) x ![u] =
      fderiv ℝ (fun y => b y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1]) x u := by
  obtain ⟨f, hf⟩ : ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] V,
      f = fun y => Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) 0 b y := ⟨_, rfl⟩
  have hs : ContDiff ℝ ∞ f := by
    rw [hf]
    exact (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := 0) _).mp
      (Manifold.IsSmoothForm.hodgeStar_euclidean ((Manifold.isSmoothForm_self_iff
        (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := 3) b).mpr hb))
  have h0 : Manifold.extDeriv (𝓡 3)
      (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) 0 b) x = _root_.extDeriv f x := by
    rw [hf]
    exact congrFun
      (Manifold.extDeriv_self (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := 0) _) x
  have hval : (fun y => f y ![]) = fun y => b y ![EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := by
    funext y
    rw [hf]
    exact Manifold.hodgeStar_three_form_euclidean b y
  refine (congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] V => ζ ![u]) h0).trans ?_
  rw [extDeriv_zero_form_apply (hs.differentiable (by simp)).differentiableAt u, hval]

/-- On Euclidean three-space `d⋆a` is the divergence of the one-form `a` times the volume form:
its value on the standard basis is `∂₀ a₀ + ∂₁ a₁ + ∂₂ a₂`. -/
theorem extDeriv_hodgeStar_one_form_euclidean
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] V}
    (ha : ContDiff ℝ ∞ a) (x : EuclideanSpace ℝ (Fin 3)) :
    Manifold.extDeriv (𝓡 3)
        (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 2 a) x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      ∑ i : Fin 3, fderiv ℝ (fun y => a y ![EuclideanSpace.single i 1]) x
        (EuclideanSpace.single i 1) := by
  obtain ⟨β, hβ⟩ : ∃ β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] V,
      β = fun y => Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) 2 a y := ⟨_, rfl⟩
  have hs : ContDiff ℝ ∞ β := by
    rw [hβ]
    exact (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := 2) _).mp
      (Manifold.IsSmoothForm.hodgeStar_euclidean ((Manifold.isSmoothForm_self_iff
        (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := 1) a).mpr ha))
  have h0 : Manifold.extDeriv (𝓡 3)
      (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) 2 a) x = _root_.extDeriv β x := by
    rw [hβ]
    exact congrFun
      (Manifold.extDeriv_self (E := EuclideanSpace ℝ (Fin 3)) (V := V) (k := 2) _) x
  have h12 : (fun y => β y ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) =
      fun y => a y ![EuclideanSpace.single 0 1] := by
    funext y
    rw [hβ]
    exact Manifold.hodgeStar_one_form_euclidean_basis a y 0
  have h01 : (fun y => β y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) =
      fun y => a y ![EuclideanSpace.single 2 1] := by
    funext y
    rw [hβ]
    exact Manifold.hodgeStar_one_form_euclidean_basis a y 2
  have h02 : (fun y => β y ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1]) =
      fun y => -a y ![EuclideanSpace.single 1 1] := by
    funext y
    rw [ContinuousAlternatingMap.map_vec2_swap, hβ]
    exact congrArg Neg.neg (Manifold.hodgeStar_one_form_euclidean_basis a y 1)
  refine (congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] V =>
    ζ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
    h0).trans ?_
  rw [extDeriv_two_form_apply (hs.differentiable (by simp)).differentiableAt, h12, h01, h02,
    Fin.sum_univ_three, fderiv_fun_neg]
  simp [sub_eq_add_neg]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On Euclidean three-space the domain of the operator consists of all pairs of a smooth
one-form and a smooth three-form with values in the Lie algebra: their Hodge duals are smooth
forms with values in the Lie algebra of themselves. -/
theorem Connection.mem_domain_oddSignatureOperator_euclidean
    {A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G}
    {p : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸) ×
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3)).domain ↔
      p.1 ∈ lieAlgebraForms (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G 1 ∧
        p.2 ∈ lieAlgebraForms (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G 3 := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3⟩,
      ⟨Manifold.IsSmoothForm.hodgeStar_euclidean h1.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h1.2 x) v⟩,
      ⟨Manifold.IsSmoothForm.hodgeStar_euclidean h3.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h3.2 x) v⟩⟩

/-- On Euclidean three-space, for the trivial connection, the one-form part of the value of the
operator on `(a, b)` is the curl of `a` minus the gradient of the coefficient of `b`: on `eᵢ` it
is `∂ᵢ₊₁ aᵢ₊₂ - ∂ᵢ₊₂ aᵢ₊₁ - ∂ᵢ b (e₀, e₁, e₂)`, indices modulo three. -/
theorem IsSpectralFlow.oddSignatureOperator_trivial_euclidean_fst
    (p : (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)).domain)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3) p).1 x
        ![EuclideanSpace.single i 1] =
      fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 2) 1]) x
          (EuclideanSpace.single (i + 1) 1) -
        fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 1) 1]) x
          (EuclideanSpace.single (i + 2) 1) -
        fderiv ℝ (fun y => p.1.2 y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1]) x (EuclideanSpace.single i 1) := by
  obtain ⟨⟨a₀, b₀⟩, hp⟩ := p
  obtain ⟨a, rfl⟩ : ∃ a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸,
    a = a₀ := ⟨a₀, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸,
    b = b₀ := ⟨b₀, rfl⟩
  have ha : ContDiff ℝ ∞ a := (Manifold.isSmoothForm_self_iff
    (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 1) a).mp hp.1.1.1
  have hb : ContDiff ℝ ∞ b := (Manifold.isSmoothForm_self_iff
    (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 3) b).mp hp.1.2.1
  rw [IsSpectralFlow.oddSignatureOperator_trivial_apply]
  exact congrArg₂ (· - ·) (hodgeStar_extDeriv_one_form_euclidean ha x i)
    (extDeriv_hodgeStar_three_form_euclidean hb x _)

/-- On Euclidean three-space, for the trivial connection, the three-form part of the value of the
operator on `(a, b)` is the divergence of `a` times the volume form: on `(e₀, e₁, e₂)` it is
`∂₀ a₀ + ∂₁ a₁ + ∂₂ a₂`. -/
theorem IsSpectralFlow.oddSignatureOperator_trivial_euclidean_snd
    (p : (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)).domain)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3) p).2 x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      ∑ i : Fin 3, fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single i 1]) x
        (EuclideanSpace.single i 1) := by
  obtain ⟨⟨a₀, b⟩, hp⟩ := p
  obtain ⟨a, rfl⟩ : ∃ a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸,
    a = a₀ := ⟨a₀, rfl⟩
  have ha : ContDiff ℝ ∞ a := (Manifold.isSmoothForm_self_iff
    (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 1) a).mp hp.1.1.1
  rw [IsSpectralFlow.oddSignatureOperator_trivial_apply]
  exact extDeriv_hodgeStar_one_form_euclidean ha x

/-- On Euclidean three-space, a pair `(a, b)` of the domain is an eigenvector of the operator of
the trivial connection for the number `μ` exactly when `curl a - grad b = μ a` and
`div a = μ b`, in terms of the coefficients `aᵢ = a eᵢ` and `b (e₀, e₁, e₂)`. -/
theorem IsSpectralFlow.oddSignatureOperator_trivial_euclidean_eq_smul_iff
    (p : (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)).domain)
    (μ : ℝ) :
    oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3) p =
        μ • p.1 ↔
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
        fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 2) 1]) x
            (EuclideanSpace.single (i + 1) 1) -
          fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 1) 1]) x
            (EuclideanSpace.single (i + 2) 1) -
          fderiv ℝ (fun y => p.1.2 y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) x (EuclideanSpace.single i 1) =
          μ • p.1.1 x ![EuclideanSpace.single i 1]) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin 3, fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single i 1]) x
          (EuclideanSpace.single i 1) =
          μ • p.1.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] := by
  constructor
  · intro h
    refine ⟨fun x i => ?_, fun x => ?_⟩
    · rw [← IsSpectralFlow.oddSignatureOperator_trivial_euclidean_fst, h]
      rfl
    · rw [← IsSpectralFlow.oddSignatureOperator_trivial_euclidean_snd, h]
      rfl
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · refine ContinuousAlternatingMap.ext_one_form
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
      rw [Manifold.euclidean_three_basis]
      exact (IsSpectralFlow.oddSignatureOperator_trivial_euclidean_fst p x i).trans (h1 x i)
    · refine ContinuousAlternatingMap.ext_three_form
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
      rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
        Manifold.euclidean_three_basis]
      exact (IsSpectralFlow.oddSignatureOperator_trivial_euclidean_snd p x).trans (h2 x)

/-- On Euclidean three-space, for any connection `B`, the one-form part of the value of the
operator on `(a, b)` is the covariant curl of `a` minus the covariant gradient of the coefficient
of `b`: with `∇ⱼ = ∂ⱼ + [B eⱼ, ·]`, its value on `eᵢ` is
`∇ᵢ₊₁ aᵢ₊₂ - ∇ᵢ₊₂ aᵢ₊₁ - ∇ᵢ b (e₀, e₁, e₂)`, indices modulo three. -/
theorem IsSpectralFlow.oddSignatureOperator_euclidean_fst
    (B : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
    (p : (oddSignatureOperator B
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)).domain)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (oddSignatureOperator B
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3) p).1 x
        ![EuclideanSpace.single i 1] =
      (fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 2) 1]) x
            (EuclideanSpace.single (i + 1) 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single (i + 1) 1])
            (p.1.1 x ![EuclideanSpace.single (i + 2) 1])) -
        (fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 1) 1]) x
            (EuclideanSpace.single (i + 2) 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single (i + 2) 1])
            (p.1.1 x ![EuclideanSpace.single (i + 1) 1])) -
        (fderiv ℝ (fun y => p.1.2 y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) x (EuclideanSpace.single i 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single i 1])
            (p.1.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
              EuclideanSpace.single 2 1])) := by
  obtain ⟨⟨a₀, b₀⟩, hp⟩ := p
  obtain ⟨a, rfl⟩ : ∃ a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸,
    a = a₀ := ⟨a₀, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸,
    b = b₀ := ⟨b₀, rfl⟩
  have ha : ContDiff ℝ ∞ a := (Manifold.isSmoothForm_self_iff
    (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 1) a).mp hp.1.1.1
  have hb : ContDiff ℝ ∞ b := (Manifold.isSmoothForm_self_iff
    (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 3) b).mp hp.1.2.1
  rw [IsSpectralFlow.oddSignatureOperator_apply]
  -- the curl part
  have e1 : Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3) 1 (B.covariantExtDeriv a) x
      ![EuclideanSpace.single i 1] =
      (fderiv ℝ (fun y => a y ![EuclideanSpace.single (i + 2) 1]) x
            (EuclideanSpace.single (i + 1) 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single (i + 1) 1])
            (a x ![EuclideanSpace.single (i + 2) 1])) -
        (fderiv ℝ (fun y => a y ![EuclideanSpace.single (i + 1) 1]) x
            (EuclideanSpace.single (i + 2) 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single (i + 2) 1])
            (a x ![EuclideanSpace.single (i + 1) 1])) := by
    refine (Manifold.hodgeStar_two_form_euclidean _ x i).trans ?_
    have h2 : B.covariantExtDeriv a x ![EuclideanSpace.single (i + 1) 1,
        EuclideanSpace.single (i + 2) 1] =
        Manifold.extDeriv (𝓡 3) a x ![EuclideanSpace.single (i + 1) 1,
          EuclideanSpace.single (i + 2) 1] +
        Manifold.wedgeOne (𝓡 3) (commutator 𝔸) B.toFun a x ![EuclideanSpace.single (i + 1) 1,
          EuclideanSpace.single (i + 2) 1] := rfl
    have hd : Manifold.extDeriv (𝓡 3) a x ![EuclideanSpace.single (i + 1) 1,
        EuclideanSpace.single (i + 2) 1] =
        fderiv ℝ (fun y => a y ![EuclideanSpace.single (i + 2) 1]) x
            (EuclideanSpace.single (i + 1) 1) -
          fderiv ℝ (fun y => a y ![EuclideanSpace.single (i + 1) 1]) x
            (EuclideanSpace.single (i + 2) 1) := by
      rw [Manifold.extDeriv_self]
      exact extDeriv_one_form_apply (ha.differentiable (by simp)).differentiableAt _ _
    have hw : Manifold.wedgeOne (𝓡 3) (commutator 𝔸) B.toFun a x
        ![EuclideanSpace.single (i + 1) 1, EuclideanSpace.single (i + 2) 1] =
        commutator 𝔸 (B x ![EuclideanSpace.single (i + 1) 1])
            (a x ![EuclideanSpace.single (i + 2) 1]) -
          commutator 𝔸 (B x ![EuclideanSpace.single (i + 2) 1])
            (a x ![EuclideanSpace.single (i + 1) 1]) :=
      Manifold.wedgeOne_apply_one (commutator 𝔸) B.toFun a x _ _
    exact h2.trans ((congrArg₂ (· + ·) hd hw).trans (by abel))
  -- the gradient part
  have e2 : B.covariantExtDeriv (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3) 0 b) x ![EuclideanSpace.single i 1] =
      fderiv ℝ (fun y => b y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) x (EuclideanSpace.single i 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single i 1])
            (b x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
              EuclideanSpace.single 2 1]) := by
    have hw : Manifold.wedgeOne (𝓡 3) (commutator 𝔸) B.toFun
        (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 0 b) x ![EuclideanSpace.single i 1] =
        commutator 𝔸 (B x ![EuclideanSpace.single i 1])
          (b x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) :=
      (Manifold.wedgeOne_apply_zero (commutator 𝔸) B.toFun _ x _).trans
        (congrArg (commutator 𝔸 (B x ![EuclideanSpace.single i 1]))
          (Manifold.hodgeStar_three_form_euclidean b x))
    exact congrArg₂ (· + ·) (extDeriv_hodgeStar_three_form_euclidean hb x _) hw
  exact congrArg₂ (· - ·) e1 e2

/-- On Euclidean three-space, for any connection `B`, the three-form part of the value of the
operator on `(a, b)` is the covariant divergence of `a` times the volume form: with
`∇ⱼ = ∂ⱼ + [B eⱼ, ·]`, its value on `(e₀, e₁, e₂)` is `∇₀ a₀ + ∇₁ a₁ + ∇₂ a₂`. -/
theorem IsSpectralFlow.oddSignatureOperator_euclidean_snd
    (B : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
    (p : (oddSignatureOperator B
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)).domain)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (oddSignatureOperator B
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3) p).2 x
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      ∑ i : Fin 3, (fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single i 1]) x
          (EuclideanSpace.single i 1) +
        commutator 𝔸 (B x ![EuclideanSpace.single i 1])
          (p.1.1 x ![EuclideanSpace.single i 1])) := by
  obtain ⟨⟨a₀, b⟩, hp⟩ := p
  obtain ⟨a, rfl⟩ : ∃ a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸,
    a = a₀ := ⟨a₀, rfl⟩
  have ha : ContDiff ℝ ∞ a := (Manifold.isSmoothForm_self_iff
    (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 1) a).mp hp.1.1.1
  rw [IsSpectralFlow.oddSignatureOperator_apply]
  have h12 : Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3) 2 a x
      ![EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      a x ![EuclideanSpace.single 0 1] := Manifold.hodgeStar_one_form_euclidean_basis a x 0
  have h01 : Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3) 2 a x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
      a x ![EuclideanSpace.single 2 1] := Manifold.hodgeStar_one_form_euclidean_basis a x 2
  have h02 : Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3) 2 a x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 2 1] =
      -a x ![EuclideanSpace.single 1 1] :=
    (ContinuousAlternatingMap.map_vec2_swap (W := EuclideanSpace ℝ (Fin 3))
      (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] 𝔸 from
        Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 2 a x) _ _).trans
      (congrArg Neg.neg (Manifold.hodgeStar_one_form_euclidean_basis a x 1))
  have hw : Manifold.wedgeOne (𝓡 3) (commutator 𝔸) B.toFun
      (Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) 2 a) x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      commutator 𝔸 (B x ![EuclideanSpace.single 0 1]) (a x ![EuclideanSpace.single 0 1]) -
        commutator 𝔸 (B x ![EuclideanSpace.single 1 1]) (-a x ![EuclideanSpace.single 1 1]) +
        commutator 𝔸 (B x ![EuclideanSpace.single 2 1]) (a x ![EuclideanSpace.single 2 1]) :=
    (Manifold.wedgeOne_apply_two (commutator 𝔸) B.toFun _ x _ _ _).trans
      (congrArg₂ (· + ·) (congrArg₂ (· - ·)
        (congrArg (commutator 𝔸 (B x ![EuclideanSpace.single 0 1])) h12)
        (congrArg (commutator 𝔸 (B x ![EuclideanSpace.single 1 1])) h02))
        (congrArg (commutator 𝔸 (B x ![EuclideanSpace.single 2 1])) h01))
  have fin : ∀ (d c : Fin 3 → 𝔸) (c' : 𝔸), c' = -c 1 →
      (∑ i, d i) + (c 0 - c' + c 2) = ∑ i, (d i + c i) := by
    intro d c c' h
    rw [h, Fin.sum_univ_three, Fin.sum_univ_three]
    abel
  exact (congrArg₂ (· + ·) (extDeriv_hodgeStar_one_form_euclidean ha x) hw).trans
    (fin (fun i => fderiv ℝ (fun y => a y ![EuclideanSpace.single i 1]) x
        (EuclideanSpace.single i 1))
      (fun i => commutator 𝔸 (B x ![EuclideanSpace.single i 1])
        (a x ![EuclideanSpace.single i 1])) _ (map_neg _ _))

/-- On Euclidean three-space, a pair `(a, b)` of the domain is an eigenvector for the number `μ`
of the operator of a connection `B` exactly when `curl_B a - grad_B b = μ a` and
`div_B a = μ b`, where the covariant curl, gradient and divergence are those of the usual
system with every `∂ⱼ` replaced by `∂ⱼ + [B eⱼ, ·]`. -/
theorem IsSpectralFlow.oddSignatureOperator_euclidean_eq_smul_iff
    (B : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
    (p : (oddSignatureOperator B
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)).domain)
    (μ : ℝ) :
    oddSignatureOperator B
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3) p =
        μ • p.1 ↔
      (∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
        (fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 2) 1]) x
              (EuclideanSpace.single (i + 1) 1) +
            commutator 𝔸 (B x ![EuclideanSpace.single (i + 1) 1])
              (p.1.1 x ![EuclideanSpace.single (i + 2) 1])) -
          (fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single (i + 1) 1]) x
              (EuclideanSpace.single (i + 2) 1) +
            commutator 𝔸 (B x ![EuclideanSpace.single (i + 2) 1])
              (p.1.1 x ![EuclideanSpace.single (i + 1) 1])) -
          (fderiv ℝ (fun y => p.1.2 y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
              EuclideanSpace.single 2 1]) x (EuclideanSpace.single i 1) +
            commutator 𝔸 (B x ![EuclideanSpace.single i 1])
              (p.1.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
                EuclideanSpace.single 2 1])) =
          μ • p.1.1 x ![EuclideanSpace.single i 1]) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin 3, (fderiv ℝ (fun y => p.1.1 y ![EuclideanSpace.single i 1]) x
            (EuclideanSpace.single i 1) +
          commutator 𝔸 (B x ![EuclideanSpace.single i 1])
            (p.1.1 x ![EuclideanSpace.single i 1])) =
          μ • p.1.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] := by
  constructor
  · intro h
    refine ⟨fun x i => ?_, fun x => ?_⟩
    · rw [← IsSpectralFlow.oddSignatureOperator_euclidean_fst, h]
      rfl
    · rw [← IsSpectralFlow.oddSignatureOperator_euclidean_snd, h]
      rfl
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · refine ContinuousAlternatingMap.ext_one_form
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
      rw [Manifold.euclidean_three_basis]
      exact (IsSpectralFlow.oddSignatureOperator_euclidean_fst B p x i).trans (h1 x i)
    · refine ContinuousAlternatingMap.ext_three_form
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
      rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
        Manifold.euclidean_three_basis]
      exact (IsSpectralFlow.oddSignatureOperator_euclidean_snd B p x).trans (h2 x)

end Euclidean

section Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### The path of the definition, and uniqueness -/

omit [FiniteDimensional ℝ E] in
/-- The form of the connection `t • A` is `t` times the form of `A`. -/
theorem Connection.smul_apply (t : ℝ) (A : Connection I M G) (x : M)
    (v : Fin 1 → TangentSpace I x) : (t • A) x v = t • A x v :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- The path `t ↦ t • A` of the definition starts at the trivial connection. -/
theorem Connection.zero_smul (A : Connection I M G) :
    (0 : ℝ) • A = Connection.trivial I M G :=
  Connection.ext_apply fun x v => _root_.zero_smul ℝ (A x ![v])

omit [FiniteDimensional ℝ E] in
/-- The path `t ↦ t • A` of the definition ends at the connection `A`. -/
theorem Connection.one_smul (A : Connection I M G) : (1 : ℝ) • A = A :=
  Connection.ext_apply fun x v => _root_.one_smul ℝ (A x ![v])

omit [FiniteDimensional ℝ E] in
/-- Every multiple of the trivial connection is the trivial connection: its path is constant. -/
theorem Connection.smul_trivial (t : ℝ) :
    t • Connection.trivial I M G = Connection.trivial I M G :=
  Connection.ext_apply fun _ _ => smul_zero t

/-- **The spectral flow modulo eight is a number.** For a given Riemannian metric and a given
orientation, a connection has at most one spectral flow modulo eight. -/
theorem IsSpectralFlow.unique
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {i j : ZMod 8}
    (hi : IsSpectralFlow g o A i) (hj : IsSpectralFlow g o A j) : i = j := by
  obtain ⟨n, hn, rfl⟩ := hi
  obtain ⟨m, hm, rfl⟩ := hj
  rw [hn.unique hm]

/-- **The integer and the class.** If the operators along the path have the spectral flow `n`,
counted by partitions, then the spectral flow modulo eight of `A` is the class of `n` less the
multiplicity of the eigenvalue zero of the operator of `A`, and no other class. -/
theorem isSpectralFlow_iff_of_isSpectralFlow
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n)
    (i : ZMod 8) :
    IsSpectralFlow g o A i ↔
      i = (n : ZMod 8) - (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ZMod 8) := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [hm.unique h]
    push_cast
    ring
  · rintro rfl
    exact ⟨n, h, by push_cast; ring⟩

/-- **No eigenvalue zero at `A`.** If zero is not an eigenvalue of the operator of `A`, the
spectral flow modulo eight of `A` is the class of the spectral flow of the operators along the
path as the partitions count it: the way in which an eigenvalue zero is counted at `A` plays no
role.  By Hodge theory this is the case for a flat connection on a closed manifold when the
cohomology of `d_A` vanishes in degrees zero and one. -/
theorem isSpectralFlow_iff_of_eigenspace_zero_eq_bot
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G}
    (h0 : SpectralFlow.eigenspace (oddSignatureOperator A g o) 0 = ⊥) (i : ZMod 8) :
    IsSpectralFlow g o A i ↔ ∃ n : ℤ, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n ∧ (n : ZMod 8) = i := by
  have hcount : SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} = 0 := by
    rw [eigenCount_singleton, h0, finrank_bot]
  unfold IsSpectralFlow
  rw [hcount]
  simp

/-- **The multiplicity is finite.** If a connection has a spectral flow modulo eight, the kernel
of its operator is finite-dimensional, so the multiplicity of the eigenvalue zero that is taken
off is its dimension and no default value. -/
theorem IsSpectralFlow.finiteDimensional_eigenspace_zero
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {i : ZMod 8}
    (h : IsSpectralFlow g o A i) :
    FiniteDimensional ℝ (SpectralFlow.eigenspace (oddSignatureOperator A g o) 0) := by
  obtain ⟨n, hsf, -⟩ := h
  obtain ⟨a, σ, -, hσ, hgap⟩ := hsf.exists_isGapLevel_right zero_lt_one
  have ha : (0 : ℝ) < a := hgap.1
  have hfin : FiniteDimensional ℝ (SpectralFlow.spectralSubspace
      (oddSignatureOperator ((1 : ℝ) • A) g o) (Set.Icc (-a) a)) :=
    (hgap.2 1 ⟨hσ.le, le_rfl⟩).2.2.1
  rw [Connection.one_smul] at hfin
  have h0 : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, ha.le⟩
  exact Submodule.finiteDimensional_of_le (SpectralFlow.eigenspace_le_spectralSubspace _ h0)

/-- **The trivial connection.** The path of the trivial connection is constant, so nothing
flows along it, and its spectral flow modulo eight, if there is one, is minus the multiplicity
of the eigenvalue zero of its operator: the eigenvalue zero counts as non-negative at the start
of the path and as negative at its end. -/
theorem IsSpectralFlow.eq_neg_eigenCount_trivial
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {i : ZMod 8}
    (h : IsSpectralFlow g o (Connection.trivial I M G) i) :
    i = -(SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ZMod 8) := by
  obtain ⟨n, hsf, rfl⟩ := h
  simp only [Connection.smul_trivial] at hsf
  rw [hsf.eq_zero_of_constant]
  push_cast
  ring

/-! ### Reversing the orientation -/

/-- **Reversing the orientation changes the sign of the operator.** The operator of a connection
for the reversed orientation is the negative of its operator: the Hodge star changes sign. -/
theorem IsSpectralFlow.oddSignatureOperator_neg_orientation (A : Connection I M G)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) :
    oddSignatureOperator A g (-o) = -oddSignatureOperator A g o := by
  have hdom : (oddSignatureOperator A g (-o)).domain = (oddSignatureOperator A g o).domain := by
    ext p
    rw [Connection.mem_domain_oddSignatureOperator, Connection.mem_domain_oddSignatureOperator,
      Manifold.hodgeStar_neg_orientation, Manifold.hodgeStar_neg_orientation,
      Submodule.neg_mem_iff, Submodule.neg_mem_iff]
  refine LinearPMap.ext hdom fun p hp hq => ?_
  have hq0 : p ∈ (oddSignatureOperator A g o).domain := hq
  have hq' := (Connection.mem_domain_oddSignatureOperator (A := A)).mp hq0
  have h2 := (A.covariantExtDerivLinear 2).map_neg ⟨_, hq'.2.2.1⟩
  have h0 := (A.covariantExtDerivLinear 0).map_neg ⟨_, hq'.2.2.2⟩
  simp only [Connection.covariantExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk] at h2 h0
  rw [LinearPMap.neg_apply, IsSpectralFlow.oddSignatureOperator_apply,
    IsSpectralFlow.oddSignatureOperator_apply]
  simp only [Manifold.hodgeStar_neg_orientation]
  have h2' : A.covariantExtDeriv (-(Manifold.hodgeStar g o 2) p.1) =
      -A.covariantExtDeriv ((Manifold.hodgeStar g o 2) p.1) := h2
  have h0' : A.covariantExtDeriv (-(Manifold.hodgeStar g o 0) p.2) =
      -A.covariantExtDeriv ((Manifold.hodgeStar g o 0) p.2) := h0
  rw [h2', h0', Prod.neg_mk]
  congr 1
  abel

/-- **The negatives of the operators.** If the operators along the path have the spectral flow
`n`, their negatives have the spectral flow `-n`, plus the multiplicity of the eigenvalue zero
of the operator of `A`, minus that of the operator of the trivial connection: for the negatives
the eigenvalue zero of the operators counts as negative, not as non-negative, at both ends.  So
the spectral flow of the negatives is minus the spectral flow only if the two multiplicities
agree. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_neg
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => -oddSignatureOperator (t • A) g o) 0 1
      (-n + (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ℤ) -
        (SpectralFlow.eigenCount
          (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℤ)) := by
  have hneg := h.neg_family
  simp only [Connection.one_smul, Connection.zero_smul] at hneg
  exact hneg

/-- **Reversing the orientation.** If `i` is the spectral flow modulo eight of `A`, then for the
reversed orientation it is `-i`, less the multiplicities of the eigenvalue zero of the operators
of `A` and of the trivial connection: the operators change sign, so that the integer counted
along the path becomes its negative plus the multiplicity of zero at `A` minus that at the
trivial connection, and the multiplicity at `A` is taken off once more. -/
theorem IsSpectralFlow.neg_orientation
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {i : ZMod 8}
    (h : IsSpectralFlow g o A i) :
    IsSpectralFlow g (-o) A
      (-i - (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ZMod 8) -
        (SpectralFlow.eigenCount
          (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ZMod 8)) := by
  obtain ⟨n, hsf, rfl⟩ := h
  have hneg := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_neg hsf
  refine ⟨-n + (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ℤ) -
    (SpectralFlow.eigenCount (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℤ),
    ?_, ?_⟩
  · simp only [IsSpectralFlow.oddSignatureOperator_neg_orientation]
    exact hneg
  · rw [IsSpectralFlow.oddSignatureOperator_neg_orientation,
      SpectralFlow.eigenCount_neg_singleton_zero]
    push_cast
    ring

/-- **Reversing the orientation conjugates the phase.** Let `h_θ` and `h_A` be the
multiplicities of the eigenvalue zero of the operators of the trivial connection and of `A`
(they do not depend on the orientation), and let `i` and `j` be the spectral flows modulo eight
of `A` for an orientation and for the reversed one.  Then the factor
`exp(-2πi (h_θ / 8 + I_A / 4 + h_A / 8))`, with which the connection `A` enters the formula of
the source, is for the reversed orientation the complex conjugate of what it is for the
orientation.  This rests on the rule that an eigenvalue zero counts as non-negative at the
trivial connection and as negative at `A`. -/
theorem IsSpectralFlow.exp_neg_orientation
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {i j : ZMod 8}
    (hi : IsSpectralFlow g o A i) (hj : IsSpectralFlow g (-o) A j) :
    Complex.exp (-2 * Real.pi * Complex.I *
        ((SpectralFlow.eigenCount
            (oddSignatureOperator (Connection.trivial I M G) g (-o)) {0} : ℂ) / 8 +
          (j.val : ℂ) / 4 +
          (SpectralFlow.eigenCount (oddSignatureOperator A g (-o)) {0} : ℂ) / 8)) =
      (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I *
        ((SpectralFlow.eigenCount
            (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℂ) / 8 +
          (i.val : ℂ) / 4 +
          (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ℂ) / 8))) := by
  have hj' := IsSpectralFlow.unique hj hi.neg_orientation
  rw [IsSpectralFlow.oddSignatureOperator_neg_orientation,
    IsSpectralFlow.oddSignatureOperator_neg_orientation,
    SpectralFlow.eigenCount_neg_singleton_zero, SpectralFlow.eigenCount_neg_singleton_zero]
  set a : ℕ := SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} with ha
  set b : ℕ := SpectralFlow.eigenCount
    (oddSignatureOperator (Connection.trivial I M G) g o) {0} with hb
  have hcast : ((j.val : ℤ) : ZMod 8) = ((-(i.val : ℤ) - a - b : ℤ) : ZMod 8) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hj']
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (j.val : ℤ) = -(i.val : ℤ) - a - b + 8 * m := by
    have h8 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mp hcast.symm
    obtain ⟨m, hm⟩ := h8
    exact ⟨m, by push_cast at hm ⊢; linarith⟩
  have hmC : (j.val : ℂ) = -(i.val : ℂ) - a - b + 8 * m := by exact_mod_cast hm
  rw [← Complex.exp_conj, hmC]
  have hconj : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((b : ℂ) / 8 + (i.val : ℂ) / 4 +
      (a : ℂ) / 8)) = 2 * Real.pi * Complex.I * ((b : ℂ) / 8 + (i.val : ℂ) / 4 + (a : ℂ) / 8) := by
    simp only [map_mul, map_add, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hsplit : -2 * Real.pi * Complex.I *
      ((b : ℂ) / 8 + (-(i.val : ℂ) - a - b + 8 * m) / 4 + (a : ℂ) / 8) =
      2 * Real.pi * Complex.I * ((b : ℂ) / 8 + (i.val : ℂ) / 4 + (a : ℂ) / 8) +
        (-2 * m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### The rule for the eigenvalue zero -/

/-- The integer `2 I + h_A + h_θ` of a rule for the eigenvalue zero.  Here `n` stands for the
integer that the partitions count along the path, with the eigenvalue zero non-negative at both
ends, `h_A` and `h_θ` are the multiplicities of the eigenvalue zero of the operators of `A` and
of the trivial connection, and the rule with the integer coefficients `c` and `c'` is
`I = n - c h_A + c' h_θ`.  The source's formula multiplies the term of `A` by
`exp(-2πi (2 I + h_A + h_θ) / 8)`.  The definition `Gauge.IsSpectralFlow` is the rule `c = 1`,
`c' = 0`. -/
noncomputable def IsSpectralFlow.phaseExponent (c c' : ℤ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (A : Connection I M G) (n : ℤ) : ℤ :=
  2 * (n - c * SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} +
      c' * SpectralFlow.eigenCount (oddSignatureOperator (Connection.trivial I M G) g o) {0}) +
    SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} +
    SpectralFlow.eigenCount (oddSignatureOperator (Connection.trivial I M G) g o) {0}

/-- **The rule of the definition makes the exponent odd.** With the rule of the definition, an
eigenvalue zero non-negative at the trivial connection and negative at `A`, the integer
`2 I + h_A + h_θ` changes sign when the orientation is reversed, for every connection whose
operators have a spectral flow: it is the sum of the count with the eigenvalue zero non-negative
at both ends and of the count with it negative at both ends, and reversing the orientation
exchanges the two counts with a change of sign. -/
theorem IsSpectralFlow.phaseExponent_neg_orientation
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G} {n n' : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n)
    (h' : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g (-o)) 0 1 n') :
    IsSpectralFlow.phaseExponent 1 0 g (-o) A n' = -IsSpectralFlow.phaseExponent 1 0 g o A n := by
  have hneg := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_neg h
  simp only [IsSpectralFlow.oddSignatureOperator_neg_orientation] at h'
  have hn' := h'.unique hneg
  unfold IsSpectralFlow.phaseExponent
  rw [IsSpectralFlow.oddSignatureOperator_neg_orientation,
    IsSpectralFlow.oddSignatureOperator_neg_orientation,
    SpectralFlow.eigenCount_neg_singleton_zero, SpectralFlow.eigenCount_neg_singleton_zero, hn']
  ring

/-- **The trivial connection enters with the phase one.** If `i` is the spectral flow modulo
eight of the trivial connection and `h_θ` the multiplicity of the eigenvalue zero of its
operator, the factor `exp(-2πi (h_θ / 8 + I / 4 + h_θ / 8))` with which the trivial connection
enters the formula of the source is `1`: its term is positive.  For the three-sphere, where the
trivial connection is the only flat one and `h_θ = 3`, this is what the invariant of the
sphere, `√(2 / r) sin(π / r)`, asks of the formula.  With the eigenvalue zero non-negative at
both ends of the path, or negative at both, the class would be zero and the factor would be
`exp(-2πi h_θ / 4)`, which is `i` for the three-sphere. -/
theorem IsSpectralFlow.exp_trivial
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {i : ZMod 8}
    (h : IsSpectralFlow g o (Connection.trivial I M G) i) :
    Complex.exp (-2 * Real.pi * Complex.I *
      ((SpectralFlow.eigenCount
          (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℂ) / 8 +
        (i.val : ℂ) / 4 +
        (SpectralFlow.eigenCount
          (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℂ) / 8)) = 1 := by
  have hi := h.eq_neg_eigenCount_trivial
  set a : ℕ := SpectralFlow.eigenCount
    (oddSignatureOperator (Connection.trivial I M G) g o) {0} with ha
  have hcast : ((i.val : ℤ) : ZMod 8) = ((-(a : ℤ) : ℤ) : ZMod 8) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hi]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (i.val : ℤ) = -(a : ℤ) + 8 * m := by
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mp hcast.symm
    exact ⟨m, by push_cast at hm ⊢; linarith⟩
  have hmC : (i.val : ℂ) = -(a : ℂ) + 8 * m := by exact_mod_cast hm
  have hsplit : -2 * Real.pi * Complex.I * ((a : ℂ) / 8 + (-(a : ℂ) + 8 * m) / 4 + (a : ℂ) / 8) =
      (-2 * m : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hmC, hsplit, Complex.exp_int_mul_two_pi_mul_I]

/-! ### The constant of the source -/

/-- The phase of the term of a flat `SU(2)`-connection in the formula of the source (Ohtsuki
p.102): the constant `exp(-3πi (1 + b) / 4)` that stands before the sum, where `b` is the first
Betti number of the manifold, times the factor `exp(-2πi (I / 4 + h / 8))` of the connection,
where `I` is its spectral flow and `h` the multiplicity of the eigenvalue zero of its
operator. -/
noncomputable def IsSpectralFlow.sourcePhase (b : ℕ) (I : ℤ) (h : ℕ) : ℂ :=
  Complex.exp (-3 * Real.pi * Complex.I * (1 + b) / 4) *
    Complex.exp (-2 * Real.pi * Complex.I * ((I : ℂ) / 4 + (h : ℂ) / 8))

omit [FiniteDimensional ℝ E] in
/-- The number `exp(-2πi k / 8)` is `1` exactly when eight divides the integer `k`. -/
theorem exp_neg_two_pi_mul_div_eight_eq_one_iff (k : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) / 8) = 1 ↔ (8 : ℤ) ∣ k := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : -(k : ℂ) / 8 * (2 * Real.pi * Complex.I) = m * (2 * Real.pi * Complex.I) := by
      rw [← hm]
      ring
    have h2 : -(k : ℂ) / 8 = m := mul_right_cancel₀ hpi h1
    have h3 : (k : ℂ) = ((-8 * m : ℤ) : ℂ) := by
      push_cast
      linear_combination -8 * h2
    exact ⟨-m, by have := Int.cast_injective (α := ℂ) h3; linarith⟩
  · rintro ⟨j, rfl⟩
    exact ⟨-j, by push_cast; ring⟩

/-- **The constant of the source is the term `h_θ / 8`.** When the eigenvalue zero of the
operator of the trivial connection has the multiplicity `3 (1 + b)`, the dimension of the space
of harmonic forms with values in `su(2)` on a closed connected three-manifold with first Betti
number `b`, the phase of the source for the rule that takes off `c` times the multiplicity of
the eigenvalue zero at `A` and adds `c'` times that at the trivial connection is
`exp(-2πi (2 I + h_A + h_θ) / 8)`. -/
theorem IsSpectralFlow.sourcePhase_eq_exp_phaseExponent (c c' : ℤ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (A : Connection I M G) (n : ℤ) {b : ℕ}
    (hb : SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial I M G) g o) {0} = 3 * (1 + b)) :
    IsSpectralFlow.sourcePhase b
        (n - c * SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} +
          c' * SpectralFlow.eigenCount
            (oddSignatureOperator (Connection.trivial I M G) g o) {0})
        (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0}) =
      Complex.exp (-2 * Real.pi * Complex.I *
        (IsSpectralFlow.phaseExponent c c' g o A n : ℂ) / 8) := by
  unfold IsSpectralFlow.sourcePhase IsSpectralFlow.phaseExponent
  rw [← Complex.exp_add]
  congr 1
  have hb' : (SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℂ) = 3 * (1 + b) := by
    exact_mod_cast hb
  push_cast
  rw [hb']
  ring

/-- **The trivial connection enters the formula of the source with the phase one.** If `i` is
the spectral flow modulo eight of the trivial connection and the eigenvalue zero of its
operator has the multiplicity `3 (1 + b)`, the constant of the source times the factor of the
trivial connection is `1`. -/
theorem IsSpectralFlow.sourcePhase_trivial
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {i : ZMod 8} {b : ℕ}
    (h : IsSpectralFlow g o (Connection.trivial I M G) i)
    (hb : SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial I M G) g o) {0} = 3 * (1 + b)) :
    IsSpectralFlow.sourcePhase b (i.val : ℤ)
      (SpectralFlow.eigenCount (oddSignatureOperator (Connection.trivial I M G) g o) {0}) =
        1 := by
  have hb' : (SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial I M G) g o) {0} : ℂ) = 3 * (1 + b) := by
    exact_mod_cast hb
  rw [← IsSpectralFlow.exp_trivial h]
  unfold IsSpectralFlow.sourcePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  rw [hb']
  ring

/-- **The rule, from the phase of the trivial connection.** On a manifold whose first Betti
number is zero and where the eigenvalue zero of the operator of the trivial connection has the
multiplicity three, as for `SU(2)` on the three-sphere, let a rule take off `c` times the
multiplicity of the eigenvalue zero at the connection and add `c'` times that at the trivial
connection, with `c` and `c'` zero or one: the four rules that count an eigenvalue zero as
non-negative or as negative at each end of the path.  The constant of the source times the
factor of the trivial connection is `1`, as the positive invariant `√(2 / r) sin(π / r)` of the
three-sphere requires of its only flat connection, for the rule of the definition, `c = 1` and
`c' = 0`, and for no other of the four. -/
theorem IsSpectralFlow.sourcePhase_trivial_eq_one_iff {c c' : ℤ} (hc : c = 0 ∨ c = 1)
    (hc' : c' = 0 ∨ c' = 1)
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => oddSignatureOperator (t • Connection.trivial I M G) g o) 0 1 n)
    (h3 : SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial I M G) g o) {0} = 3) :
    IsSpectralFlow.sourcePhase 0
        (n - c * SpectralFlow.eigenCount
            (oddSignatureOperator (Connection.trivial I M G) g o) {0} +
          c' * SpectralFlow.eigenCount
            (oddSignatureOperator (Connection.trivial I M G) g o) {0})
        (SpectralFlow.eigenCount (oddSignatureOperator (Connection.trivial I M G) g o) {0}) =
        1 ↔ c = 1 ∧ c' = 0 := by
  simp only [Connection.smul_trivial] at hn
  have h0 : n = 0 := hn.eq_zero_of_constant
  subst h0
  rw [IsSpectralFlow.sourcePhase_eq_exp_phaseExponent c c' g o _ 0 (b := 0) (by rw [h3]),
    exp_neg_two_pi_mul_div_eight_eq_one_iff]
  unfold IsSpectralFlow.phaseExponent
  rw [h3]
  omega

/-! ### A group with zero Lie algebra -/

omit [FiniteDimensional ℝ E] in
/-- If the Lie algebra of the group is zero, every form with values in it vanishes. -/
theorem lieAlgebraForms_eq_bot (hG : lieAlgebra G ⊆ {0}) (k : ℕ) :
    lieAlgebraForms I M G k = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  rw [Submodule.mem_bot]
  have hspan : Submodule.span ℝ (lieAlgebra G) = ⊥ :=
    Submodule.span_eq_bot.mpr fun X hX => hG hX
  funext x
  ext v
  have hv := hη.2 x v
  rw [hspan] at hv
  exact (Submodule.mem_bot ℝ).mp hv

/-- If the Lie algebra of the group is zero, the domain of the operator is zero. -/
theorem Connection.domain_oddSignatureOperator_eq_bot (hG : lieAlgebra G ⊆ {0})
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (A : Connection I M G) :
    (oddSignatureOperator A g o).domain = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  have h1 : p.1 ∈ lieAlgebraForms I M G 1 := hp.1.1
  have h3 : p.2 ∈ lieAlgebraForms I M G 3 := hp.1.2
  rw [lieAlgebraForms_eq_bot hG, Submodule.mem_bot] at h1 h3
  exact (Submodule.mem_bot ℝ).mpr (Prod.ext h1 h3)

/-- For a group with zero Lie algebra, such as a finite group, on a manifold with a Riemannian
metric: the only connection is the trivial one, there are no forms for the operators to act on,
and the spectral flow modulo eight is zero and nothing else. -/
theorem isSpectralFlow_iff_of_lieAlgebra_subset_zero (hG : lieAlgebra G ⊆ {0})
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (A : Connection I M G) (i : ZMod 8) :
    IsSpectralFlow g o A i ↔ i = 0 := by
  have hconst : (fun t : ℝ => oddSignatureOperator (t • A) g o) =
      fun _ => oddSignatureOperator A g o := by
    funext t
    refine LinearPMap.ext rfl fun p hp hq => ?_
    have hp0 : p = 0 := by
      have h := hp
      rw [Connection.domain_oddSignatureOperator_eq_bot hG] at h
      exact (Submodule.mem_bot ℝ).mp h
    subst hp0
    exact ((oddSignatureOperator (t • A) g o).map_zero).trans
      ((oddSignatureOperator A g o).map_zero).symm
  have hdom := Connection.domain_oddSignatureOperator_eq_bot hG g o A
  have heig : ∀ μ : ℝ, SpectralFlow.eigenspace (oddSignatureOperator A g o) μ = ⊥ := fun μ =>
    eq_bot_iff.mpr ((SpectralFlow.eigenspace_le _ μ).trans hdom.le)
  have hspec : SpectralFlow.spectralSubspace (oddSignatureOperator A g o) (Set.Icc (-1) 1) = ⊥ :=
    eq_bot_iff.mpr (iSup₂_le fun μ _ => (heig μ).le)
  have hflow : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 0 := by
    rw [hconst]
    refine SpectralFlow.isSpectralFlow_constant zero_le_one one_pos (heig 1) (heig (-1)) ?_
    rw [hspec]
    infer_instance
  have hcount : SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} = 0 := by
    rw [eigenCount_singleton, heig 0, finrank_bot]
  constructor
  · rintro ⟨n, hsf, rfl⟩
    rw [hsf.unique hflow, hcount]
    simp
  · rintro rfl
    exact ⟨0, hflow, by rw [hcount]; simp⟩

/-! ### Abelian groups -/

/-- For an abelian group, inside a commutative algebra, the operators of all connections are the
same for a given metric, so nothing flows along the path, and the spectral flow modulo eight, if
there is one, is minus the multiplicity of the eigenvalue zero of that operator. -/
theorem IsSpectralFlow.eq_neg_eigenCount_of_commutative {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A : Connection I M G}
    {i : ZMod 8} (h : IsSpectralFlow g o A i) :
    i = -(SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ZMod 8) := by
  obtain ⟨n, hsf, rfl⟩ := h
  have hconst : (fun t : ℝ => oddSignatureOperator (t • A) g o) =
      fun _ => oddSignatureOperator A g o :=
    funext fun t => IsSpectralFlow.oddSignatureOperator_eq_of_commutative (t • A) A
  rw [hconst] at hsf
  rw [hsf.eq_zero_of_constant]
  push_cast
  ring

/-! ### Other dimensions -/

/-- In a dimension other than three the operators are zero, every pair of forms is in their
kernel, and no spectral flow exists as soon as the space of one-forms with values in the Lie
algebra is infinite-dimensional: the relation has no meaning there. -/
theorem not_isSpectralFlow_of_finrank_ne (h : finrank ℝ E ≠ 3)
    (hinf : ¬ FiniteDimensional ℝ (lieAlgebraForms I M G 1))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (A : Connection I M G) (i : ZMod 8) :
    ¬ IsSpectralFlow g o A i := by
  rintro ⟨n, hsf, -⟩
  obtain ⟨a, ha, -, -, hfin⟩ := hsf.exists_isGapLevel_left zero_lt_one
  apply hinf
  have hmem : ∀ η : lieAlgebraForms I M G 1,
      ((η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸),
        (0 : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)) ∈
        SpectralFlow.spectralSubspace (oddSignatureOperator ((0 : ℝ) • A) g o)
          (Set.Icc (-a) a) := by
    intro η
    have hdom : ((η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸),
        (0 : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)) ∈
        (oddSignatureOperator ((0 : ℝ) • A) g o).domain := by
      refine Connection.mem_domain_oddSignatureOperator.mpr
        ⟨η.2, Submodule.zero_mem _, ?_, ?_⟩
      · rw [Manifold.hodgeStar_of_ne g o (l := 2) (k := 1) (by omega)]
        exact Submodule.zero_mem _
      · rw [Manifold.hodgeStar_of_ne g o (l := 0) (k := 3) (by omega)]
        exact Submodule.zero_mem _
    have heig : ((η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸),
        (0 : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)) ∈
        SpectralFlow.eigenspace (oddSignatureOperator ((0 : ℝ) • A) g o) 0 :=
      SpectralFlow.mem_eigenspace.mpr ⟨hdom, by
        rw [zero_smul]
        exact IsSpectralFlow.oddSignatureOperator_apply_of_finrank_ne h _ _⟩
    exact (le_iSup₂ (f := fun μ (_ : μ ∈ Set.Icc (-a) a) =>
      SpectralFlow.eigenspace (oddSignatureOperator ((0 : ℝ) • A) g o) μ) 0
      ⟨by linarith, by linarith⟩) heig
  let φ : lieAlgebraForms I M G 1 →ₗ[ℝ]
      SpectralFlow.spectralSubspace (oddSignatureOperator ((0 : ℝ) • A) g o)
        (Set.Icc (-a) a) :=
    { toFun := fun η => ⟨_, hmem η⟩
      map_add' := fun η η' => Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun c η => Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  have hφ : Function.Injective φ := fun η η' hηη' =>
    Subtype.ext (congrArg (fun q => q.1.1) hηη')
  exact FiniteDimensional.of_injective φ hφ

/-- On the real line the one-forms with values in the Lie algebra of the multiplicative group of
the reals are not a finite-dimensional space: the forms `q(t) dt`, `q` a polynomial, are linearly
independent. -/
theorem not_finiteDimensional_lieAlgebraForms_line :
    ¬ FiniteDimensional ℝ (lieAlgebraForms 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ) 1) := by
  intro hfin
  have hsm : ∀ q : Polynomial ℝ, Manifold.IsSmoothForm 𝓘(ℝ, ℝ) (fun t : ℝ =>
      Polynomial.aeval t q • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ ℝ)) := fun q =>
    (Manifold.isSmoothForm_self_iff (E := ℝ) (V := ℝ) (k := 1) _).mpr
      ((q.contDiff_aeval ∞).fun_smul contDiff_const)
  let ψ : Polynomial ℝ →ₗ[ℝ] lieAlgebraForms 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ) 1 :=
    { toFun := fun q => ⟨_, hsm q, fun t v =>
        Submodule.subset_span (mem_lieAlgebra_top _)⟩
      map_add' := fun q q' => Subtype.ext (funext fun t => by
        simp only [map_add, add_smul]
        rfl)
      map_smul' := fun c q => Subtype.ext (funext fun t => by
        simp only [map_smul, smul_assoc]
        rfl) }
  have hψ : Function.Injective ψ := by
    intro q q' hqq'
    refine Polynomial.funext fun t => ?_
    have h1 := congrArg (fun η : lieAlgebraForms 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ) 1 =>
      (η : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ) t ![(1 : ℝ)]) hqq'
    have h2 : (Polynomial.aeval t q • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (ContinuousLinearMap.id ℝ ℝ)) ![(1 : ℝ)] =
        (Polynomial.aeval t q' • ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
          (ContinuousLinearMap.id ℝ ℝ)) ![(1 : ℝ)] := h1
    simpa [ContinuousAlternatingMap.ofSubsingleton_apply_apply] using h2
  have : Module.Finite ℝ (Polynomial ℝ) := FiniteDimensional.of_injective ψ hψ
  have : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials ℝ)
  exact not_finite ℕ

/-- On the real line, of dimension one, there is no spectral flow modulo eight, for any metric
and any connection of the multiplicative group of the reals. -/
theorem not_isSpectralFlow_line
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x))
    (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ)
    (A : Connection 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i : ZMod 8) : ¬ IsSpectralFlow g o A i :=
  not_isSpectralFlow_of_finrank_ne (by simp) not_finiteDimensional_lieAlgebraForms_line g o A i

/-! ### Constant gauge transformations -/

/-- **Conjugation by an element of the group.** Let `u` be an invertible element of the algebra
that lies in `G` together with its inverse: a gauge transformation that is constant on `M`.  The
connection `u⁻¹ A u`, to which it carries the connection `A`, has the same spectral flow modulo
eight as `A`, for every metric and orientation: the operators along the path of `u⁻¹ A u` are
those along the path of `A` carried over by `(a, b) ↦ (u⁻¹ a u, u⁻¹ b u)`, a linear equivalence
of the pairs of forms which commutes with the Hodge star. -/
theorem IsSpectralFlow.iff_of_units_conj [CompleteSpace 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A A' : Connection I M G} (u : 𝔸ˣ) (hu : (u : 𝔸) ∈ G)
    (hu' : ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ G)
    (hA : ∀ (x : M) (v : TangentSpace I x), A' x ![v] = ((u⁻¹ : 𝔸ˣ) : 𝔸) * A x ![v] * u)
    (i : ZMod 8) : IsSpectralFlow g o A' i ↔ IsSpectralFlow g o A i :=
  isSpectralFlow_iff_of_units_conj u hu hu' hA g o i

/-- **Constant gauge transformations.** If a gauge transformation that is constant on `M` carries
the connection `A` to the connection `A'`, so that `A' = c⁻¹ A c` for its value `c`, the two
connections have the same spectral flow modulo eight, for every metric and orientation. -/
theorem IsSpectralFlow.iff_of_carries_of_const [CompleteSpace 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A A' : Connection I M G} (γ : GaugeTransformation I M G)
    (hγ : ∀ x y : M, γ x = γ y) (hc : γ.Carries A A') (i : ZMod 8) :
    IsSpectralFlow g o A' i ↔ IsSpectralFlow g o A i :=
  γ.isSpectralFlow_iff_of_const hγ hc g o i

/-- **The multiplicities are gauge invariant.** If `G` is a group and the connections `A` and
`A'` are gauge equivalent, their operators have the same number of eigenvalues in every set of
reals, counted with multiplicity: a gauge transformation carries the one operator to the other.
In particular the multiplicity of the eigenvalue zero, which the class takes off, is the same
for both. -/
theorem eigenCount_eq_of_gaugeEquivalent [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G)
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {o : Manifold.Orientation I M} {A A' : Connection I M G} (h : GaugeEquivalent A A')
    (s : Set ℝ) :
    SpectralFlow.eigenCount (oddSignatureOperator A' g o) s =
      SpectralFlow.eigenCount (oddSignatureOperator A g o) s := by
  obtain ⟨γ, hγ⟩ := h
  exact γ.eigenCount_oddSignatureOperator hG hγ g o s

end Relation

section Examples

/-! ### Eigenvectors on Euclidean three-space -/

/-- For the group of all elements of the algebra, whose Lie algebra is the whole algebra, the
forms with values in the Lie algebra are all smooth forms. -/
theorem mem_lieAlgebraForms_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} :
    η ∈ lieAlgebraForms I M (⊤ : Submonoid 𝔸) k ↔ Manifold.IsSmoothForm I η :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ => Submodule.subset_span (mem_lieAlgebra_top _)⟩⟩

/-- The derivative of `cos (μ x₀)` on Euclidean three-space. -/
theorem fderiv_cos_mul_coord (μ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => Real.cos (μ * y 0)) x v =
      -(μ * Real.sin (μ * x 0) * v 0) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => μ * y 0)
      (μ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul μ
  have h2 := (Real.hasDerivAt_cos (μ * x 0)).comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => Real.cos (μ * y 0)) x =
      -Real.sin (μ * x 0) • μ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    h2.fderiv
  rw [h3]
  simp
  ring

/-- The derivative of `sin (μ x₀)` on Euclidean three-space. -/
theorem fderiv_sin_mul_coord (μ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => Real.sin (μ * y 0)) x v =
      μ * Real.cos (μ * x 0) * v 0 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => μ * y 0)
      (μ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul μ
  have h2 := (Real.hasDerivAt_sin (μ * x 0)).comp_hasFDerivAt x h1
  have h3 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => Real.sin (μ * y 0)) x =
      Real.cos (μ * x 0) • μ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    h2.fderiv
  rw [h3]
  simp
  ring

/-- The coordinate form `dxᵢ` takes a vector to its coordinate of index `i`. -/
theorem coordinateForm_apply (i : Fin 3) (x v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.coordinateForm i x ![v] = v i :=
  rfl

/-- On Euclidean three-space, for every real number `μ`, the pair of the one-form
`cos (μ x₀) dx₁ - sin (μ x₀) dx₂` and the zero three-form is an eigenvector for `μ` of the
operator of the trivial connection. -/
theorem curl_eigenform_mem_eigenspace (μ : ℝ) :
    ((fun x : EuclideanSpace ℝ (Fin 3) => Real.cos (μ * x 0) • Manifold.coordinateForm 1 x -
        Real.sin (μ * x 0) • Manifold.coordinateForm 2 x), 0) ∈
      SpectralFlow.eigenspace
        (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (⊤ : Submonoid ℝ))
          (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3))
        μ := by
  rw [SpectralFlow.mem_eigenspace]
  have hsm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.cos (μ * x 0) • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
          (0 : Fin 1) (EuclideanSpace.proj 1) -
        Real.sin (μ * x 0) • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
          (0 : Fin 1) (EuclideanSpace.proj 2)) := by
    fun_prop
  have hdom : ((fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.cos (μ * x 0) • Manifold.coordinateForm 1 x -
        Real.sin (μ * x 0) • Manifold.coordinateForm 2 x), 0) ∈
      (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (⊤ : Submonoid ℝ))
          (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3)).domain :=
    Connection.mem_domain_oddSignatureOperator_euclidean.mpr
      ⟨mem_lieAlgebraForms_top.mpr ((Manifold.isSmoothForm_self_iff _).mpr hsm),
        Submodule.zero_mem _⟩
  refine ⟨hdom, (IsSpectralFlow.oddSignatureOperator_trivial_euclidean_eq_smul_iff ⟨_, hdom⟩ μ).mpr
    ⟨fun x i => ?_, fun x => ?_⟩⟩
  · fin_cases i <;>
      simp [coordinateForm_apply, fderiv_cos_mul_coord, fderiv_sin_mul_coord]
  · simp [Fin.sum_univ_three, coordinateForm_apply, fderiv_cos_mul_coord, fderiv_sin_mul_coord]

/-- On Euclidean three-space, for every real number `μ`, the pair of the one-form
`sin (μ x₀) dx₀` and the three-form `cos (μ x₀) dx₀ ∧ dx₁ ∧ dx₂`, the Hodge star of the function
`cos (μ x₀)`, is an eigenvector for `μ` of the operator of the trivial connection. -/
theorem grad_eigenform_mem_eigenspace (μ : ℝ) :
    ((fun x : EuclideanSpace ℝ (Fin 3) => Real.sin (μ * x 0) • Manifold.coordinateForm 0 x),
        Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 3 (fun x : EuclideanSpace ℝ (Fin 3) =>
            ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0)
              (Real.cos (μ * x 0)))) ∈
      SpectralFlow.eigenspace
        (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (⊤ : Submonoid ℝ))
          (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3))
        μ := by
  rw [SpectralFlow.mem_eigenspace]
  have hsm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      Real.sin (μ * x 0) • ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
          (0 : Fin 1) (EuclideanSpace.proj 0)) := by
    fun_prop
  have hsm0 : Manifold.IsSmoothForm (𝓡 3) (fun x : EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0)
        (Real.cos (μ * x 0))) :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff (I := 𝓡 3) _).mpr
      (contMDiff_iff_contDiff.mpr (by fun_prop))
  have hval : ∀ y : EuclideanSpace ℝ (Fin 3),
      Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 3 (fun x : EuclideanSpace ℝ (Fin 3) =>
            ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0)
              (Real.cos (μ * x 0))) y
          ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
        Real.cos (μ * y 0) := fun y => Manifold.hodgeStar_zero_form_euclidean _ y
  have hdom : ((fun x : EuclideanSpace ℝ (Fin 3) =>
        Real.sin (μ * x 0) • Manifold.coordinateForm 0 x),
        Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3) 3 (fun x : EuclideanSpace ℝ (Fin 3) =>
            ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0)
              (Real.cos (μ * x 0)))) ∈
      (oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (⊤ : Submonoid ℝ))
          (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
          (Manifold.Orientation.euclidean 3)).domain :=
    Connection.mem_domain_oddSignatureOperator_euclidean.mpr
      ⟨mem_lieAlgebraForms_top.mpr ((Manifold.isSmoothForm_self_iff _).mpr hsm),
        mem_lieAlgebraForms_top.mpr (Manifold.IsSmoothForm.hodgeStar_euclidean hsm0)⟩
  refine ⟨hdom, (IsSpectralFlow.oddSignatureOperator_trivial_euclidean_eq_smul_iff ⟨_, hdom⟩ μ).mpr
    ⟨fun x i => ?_, fun x => ?_⟩⟩
  · fin_cases i <;>
      simp [hval, coordinateForm_apply, fderiv_cos_mul_coord, fderiv_sin_mul_coord]
  · simp [hval, Fin.sum_univ_three, coordinateForm_apply, fderiv_sin_mul_coord]

/-- On Euclidean three-space with its flat metric, which is not compact, every positive real
number is an eigenvalue of the operator, so no level is a gap level and the operators along a
path of connections have no spectral flow: the spectral flow belongs to closed manifolds. -/
theorem not_isSpectralFlow_oddSignatureOperator_euclidean
    (γ : ℝ → Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (⊤ : Submonoid ℝ)) (n : ℤ) :
    ¬ SpectralFlow.IsSpectralFlow (fun t => oddSignatureOperator (γ t)
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3))
      0 1 n := by
  intro hsf
  obtain ⟨a, -, h1, -, -⟩ := hsf.exists_isGapLevel_left zero_lt_one
  have hmem := curl_eigenform_mem_eigenspace a
  rw [IsSpectralFlow.oddSignatureOperator_eq_of_commutative
    (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (⊤ : Submonoid ℝ)) (γ 0), h1,
    Submodule.mem_bot] at hmem
  have h0 := congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ =>
    ζ ![EuclideanSpace.single 1 1]) (congrFun (Prod.ext_iff.mp hmem).1 0)
  have h2 : Real.cos (a * (0 : EuclideanSpace ℝ (Fin 3)) 0) *
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 1 -
      Real.sin (a * (0 : EuclideanSpace ℝ (Fin 3)) 0) *
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := h0
  simp at h2

/-- On Euclidean three-space with its flat metric, which is not compact, no connection of the
multiplicative group of the reals has a spectral flow modulo eight. -/
theorem not_isSpectralFlow_euclidean
    (A : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (⊤ : Submonoid ℝ)) (i : ZMod 8) :
    ¬ IsSpectralFlow (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3) A i := fun ⟨n, hsf, _⟩ =>
  not_isSpectralFlow_oddSignatureOperator_euclidean (fun t => t • A) n hsf

/-! ### The trivial group -/

/-- For the trivial group, on Euclidean three-space with its flat metric, the spectral flow
modulo eight of the trivial connection is zero. -/
theorem isSpectralFlow_bot_euclidean :
    IsSpectralFlow (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)
      (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (⊥ : Submonoid ℝ)) 0 :=
  (isSpectralFlow_iff_of_lieAlgebra_subset_zero lieAlgebra_bot_eq_singleton_zero.subset
    _ _ _ _).mpr rfl

/-- For the trivial group, on Euclidean three-space with its flat metric, the class of one
modulo eight is not the spectral flow of the trivial connection. -/
theorem not_isSpectralFlow_bot_euclidean_one :
    ¬ IsSpectralFlow (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
      (Manifold.Orientation.euclidean 3)
      (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (⊥ : Submonoid ℝ)) 1 := fun h =>
  absurd ((isSpectralFlow_iff_of_lieAlgebra_subset_zero
    lieAlgebra_bot_eq_singleton_zero.subset _ _ _ _).mp h) (by decide)

end Examples

/-! ### The flat three-torus -/

section FlatTorus

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On the flat three-torus the domain of the operator consists of all pairs of a smooth
one-form and a smooth three-form with values in the Lie algebra: their Hodge duals are smooth
forms with values in the Lie algebra of themselves. -/
theorem Connection.mem_domain_oddSignatureOperator_flatTorus
    {A : Connection (𝓡 3) (FlatTorus 3) G}
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain ↔
      p.1 ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 1 ∧
        p.2 ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 3 := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3⟩,
      ⟨Manifold.IsSmoothForm.hodgeStar_flatTorus h1.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h1.2 x) v⟩,
      ⟨Manifold.IsSmoothForm.hodgeStar_flatTorus h3.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h3.2 x) v⟩⟩

/-- The pull-back to `ℝ³` of a smooth form on the torus with values in the Lie algebra is a
smooth form on `ℝ³` with values in the Lie algebra. -/
theorem pullback_mem_lieAlgebraForms {k : ℕ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin k]→L[ℝ] 𝔸}
    (h : η ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G k) :
    FlatTorus.pullback η ∈ lieAlgebraForms (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G k :=
  ⟨(Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := k) _).mpr
      ((FlatTorus.isSmoothForm_iff η).mp h.1),
    fun x v => h.2 (FlatTorus.proj x) v⟩

/-- The pull-back to `ℝ³` of a pair in the domain of the operator on the torus lies in the
domain of the operator on `ℝ³`. -/
theorem pullback_mem_domain_oddSignatureOperator {A : Connection (𝓡 3) (FlatTorus 3) G}
    {B : Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G}
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)}
    (hp : p ∈ (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain) :
    (FlatTorus.pullback p.1, FlatTorus.pullback p.2) ∈
      (oddSignatureOperator B (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3)).domain :=
  Connection.mem_domain_oddSignatureOperator_euclidean.mpr
    ⟨pullback_mem_lieAlgebraForms hp.1.1, pullback_mem_lieAlgebraForms hp.1.2⟩

/-- The operator of the trivial connection on the flat three-torus commutes with the pull-back
to `ℝ³`: the pull-back of its value on `(a, b)` is the value on the pull-back of `(a, b)` of
the operator of the trivial connection on Euclidean space. -/
theorem Connection.pullback_oddSignatureOperator_trivial_flatTorus
    (p : (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G) (FlatTorus.metric 3)
      (FlatTorus.orientation 3)).domain) :
    (FlatTorus.pullback (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
          (FlatTorus.metric 3) (FlatTorus.orientation 3) p).1,
        FlatTorus.pullback (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
          (FlatTorus.metric 3) (FlatTorus.orientation 3) p).2) =
      oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)
        ⟨(FlatTorus.pullback p.1.1, FlatTorus.pullback p.1.2),
          pullback_mem_domain_oddSignatureOperator p.2⟩ := by
  rw [IsSpectralFlow.oddSignatureOperator_trivial_apply,
    IsSpectralFlow.oddSignatureOperator_trivial_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [FlatTorus.pullback_sub, Manifold.FlatTorus.pullback_hodgeStar,
      Manifold.FlatTorus.pullback_extDeriv_self, Manifold.FlatTorus.pullback_extDeriv_self,
      Manifold.FlatTorus.pullback_hodgeStar]
    rfl
  · dsimp only
    rw [Manifold.FlatTorus.pullback_extDeriv_self, Manifold.FlatTorus.pullback_hodgeStar]

/-- **Eigenvectors on the flat three-torus.** Let `(a, b)` be an eigenvector, for a real number
`μ` with `|μ| < 2π`, of the operator of the trivial connection on the flat three-torus.  Then
the coefficients `a eᵢ` and `b (e₀, e₁, e₂)` are constant, and `(a, b) = 0` if `μ ≠ 0`: the only
eigenvalue of absolute value less than `2π` is zero, and its eigenvectors are the pairs of
forms with constant coefficients. -/
theorem eq_const_of_mem_eigenspace_flatTorus {μ : ℝ} (hμ : |μ| < 2 * Real.pi)
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)}
    (hp : p ∈ SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ) :
    ((∀ (i : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)),
        FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] =
          FlatTorus.pullback p.1 y ![EuclideanSpace.single i 1]) ∧
      ∀ x y : EuclideanSpace ℝ (Fin 3),
        FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] =
          FlatTorus.pullback p.2 y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) ∧
      (μ ≠ 0 → p = 0) := by
  obtain ⟨hdom, heq⟩ := SpectralFlow.mem_eigenspace.mp hp
  have hE : oddSignatureOperator (Connection.trivial (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G)
      (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)
      ⟨(FlatTorus.pullback p.1, FlatTorus.pullback p.2),
        pullback_mem_domain_oddSignatureOperator hdom⟩ =
      μ • (FlatTorus.pullback p.1, FlatTorus.pullback p.2) := by
    rw [← Connection.pullback_oddSignatureOperator_trivial_flatTorus ⟨p, hdom⟩, heq]
    rfl
  have hsys := (IsSpectralFlow.oddSignatureOperator_trivial_euclidean_eq_smul_iff _ μ).mp hE
  have ha : ContDiff ℝ ∞ (FlatTorus.pullback p.1) := (FlatTorus.isSmoothForm_iff _).mp hdom.1.1.1
  have hb : ContDiff ℝ ∞ (FlatTorus.pullback p.2) := (FlatTorus.isSmoothForm_iff _).mp hdom.1.2.1
  have hμ' : μ ^ 2 < 4 * Real.pi ^ 2 := by
    have := abs_lt.mp hμ
    nlinarith [Real.pi_pos]
  have hca : ∀ i : Fin 3, ContDiff ℝ 1
      (fun y => FlatTorus.pullback p.1 y ![EuclideanSpace.single i 1]) := fun i =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸
      ![EuclideanSpace.single i 1]).contDiff.comp (ha.of_le (by simp))
  have hcb : ContDiff ℝ 1 (fun y => FlatTorus.pullback p.2 y ![EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1]).contDiff.comp (hb.of_le (by simp))
  have hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      FlatTorus.pullback p.1 (x + EuclideanSpace.single j 1) ![EuclideanSpace.single i 1] =
        FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] := fun i j x =>
    congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸 =>
      ζ ![EuclideanSpace.single i 1])
      (FlatTorus.pullback_eq_of_proj_eq p.1 (FlatTorus.proj_add_single_one x j))
  have hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      FlatTorus.pullback p.2 (x + EuclideanSpace.single j 1) ![EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
        FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1] := fun j x =>
    congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸 =>
      ζ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
      (FlatTorus.pullback_eq_of_proj_eq p.2 (FlatTorus.proj_add_single_one x j))
  obtain ⟨kca, kcb⟩ := UnitAddTorus.eq_of_periodic_curl_sub_grad_eq_smul hμ' hca hcb hpa hpb
    (fun i x => hsys.1 x i) hsys.2
  refine ⟨⟨fun i x y => (kca i x).trans (kca i y).symm, fun x y => (kcb x).trans (kcb y).symm⟩,
    fun hμ0 => ?_⟩
  obtain ⟨hza, hzb⟩ := UnitAddTorus.eq_zero_of_periodic_curl_sub_grad_eq_smul hμ' hμ0 hca hcb
    hpa hpb (fun i x => hsys.1 x i) hsys.2
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_one_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
    rw [Manifold.euclidean_three_basis]
    exact hza i z
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_three_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
    rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
      Manifold.euclidean_three_basis]
    exact hzb z

/-- On the flat three-torus the operator of the trivial connection has no eigenvalue `μ` with
`0 < |μ| < 2π`. -/
theorem eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot {μ : ℝ} (hμ0 : μ ≠ 0)
    (hμ : |μ| < 2 * Real.pi) :
    SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ = ⊥ :=
  eq_bot_iff.mpr fun _ hp =>
    (Submodule.mem_bot ℝ).mpr ((eq_const_of_mem_eigenspace_flatTorus hμ hp).2 hμ0)

/-- On the flat three-torus the kernel of the operator of the trivial connection, for a group
in a finite-dimensional algebra, is finite-dimensional: its elements have constant
coefficients, so they are determined by their values at one point. -/
theorem finiteDimensional_eigenspace_zero_flatTorus [FiniteDimensional ℝ 𝔸] :
    FiniteDimensional ℝ (SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0) := by
  let ev : (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)) →ₗ[ℝ] (Fin 3 → 𝔸) × 𝔸 :=
    { toFun := fun p => (fun i => FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1],
        FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective (ev.domRestrict _)
    ((injective_iff_map_eq_zero _).mpr ?_)
  rintro ⟨p, hp⟩ h0
  have hc := (eq_const_of_mem_eigenspace_flatTorus (μ := 0)
    (by simpa using Real.pi_pos) hp).1
  have h1 : ∀ i, FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1] = 0 := fun i =>
    congrFun (congrArg Prod.fst h0) i
  have h2 : FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1] = 0 := congrArg Prod.snd h0
  apply Subtype.ext
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_one_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
    rw [Manifold.euclidean_three_basis]
    exact (hc.1 i z 0).trans (h1 i)
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_three_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
    rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
      Manifold.euclidean_three_basis]
    exact (hc.2 z 0).trans h2

/-- **Nothing flows for the trivial connection of the flat three-torus.** On the torus
`ℝ³ / ℤ³` with its flat metric and any group `G` of matrices in a finite-dimensional algebra,
the operators along the path of the trivial connection have the spectral flow zero.  The path is
constant and the operator `(a, b) ↦ (⋆da - d⋆b, d⋆a)` has the eigenvalue zero, with the pairs of
forms with constant coefficients as eigenvectors, and no other eigenvalue of absolute value less
than `2π`; so one is a gap level. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_trivial_flatTorus
    [FiniteDimensional ℝ 𝔸] (G : Submonoid 𝔸) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • Connection.trivial (𝓡 3) (FlatTorus 3) G)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 0 := by
  have h2π : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hspec : SpectralFlow.spectralSubspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc (-1) 1) ≤
      SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 :=
    iSup₂_le fun μ hμ => by
      by_cases h0 : μ = 0
      · rw [h0]
      · rw [eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot h0
          (lt_of_le_of_lt (abs_le.mpr hμ) h2π)]
        exact bot_le
  have hfin := finiteDimensional_eigenspace_zero_flatTorus (G := G)
  simp only [Connection.smul_trivial]
  exact SpectralFlow.isSpectralFlow_constant zero_le_one one_pos
    (eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot one_ne_zero (by simpa using h2π))
    (eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot (by norm_num)
      (by simpa using h2π))
    (Submodule.finiteDimensional_of_le hspec)

/-- The one-form `c₀ dx₀ + c₁ dx₁ + c₂ dx₂` on the flat three-torus, with constant coefficients
`c i` in the algebra: at every point it takes a tangent vector `v` to `∑ i, v i • c i`. -/
noncomputable def constantOneForm (c : Fin 3 → 𝔸) :
    (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸 := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸 (0 : Fin 1)
    (∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c i))

/-- The three-form `e dx₀ ∧ dx₁ ∧ dx₂` on the flat three-torus, with the constant coefficient `e`
in the algebra: the Hodge star of the constant function `e`. -/
noncomputable def constantThreeForm (e : 𝔸) :
    (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸 :=
  Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) 3
    (fun _ : FlatTorus 3 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e)

/-- The coefficients of the one-form `c₀ dx₀ + c₁ dx₁ + c₂ dx₂` are the `c i`. -/
theorem constantOneForm_apply (c : Fin 3 → 𝔸) (q : FlatTorus 3) (i : Fin 3) :
    constantOneForm c q ![EuclideanSpace.single i 1] = c i := by
  change (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c j))
    (EuclideanSpace.single i 1) = c i
  rw [sum_apply]
  simp

/-- The coefficient of the three-form `e dx₀ ∧ dx₁ ∧ dx₂` is `e`. -/
theorem constantThreeForm_apply (e : 𝔸) (q : FlatTorus 3) :
    constantThreeForm e q
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = e := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  exact Manifold.hodgeStar_zero_form_euclidean
    (fun _ : EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e) z

/-- The pull-back to `ℝ³` of the one-form with constant coefficients is constant. -/
theorem pullback_constantOneForm (c : Fin 3 → 𝔸) (z : EuclideanSpace ℝ (Fin 3)) :
    FlatTorus.pullback (constantOneForm c) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸 (0 : Fin 1)
        (∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c i)) :=
  rfl

/-- On the flat three-torus the pairs of a one-form and a three-form with constant coefficients
in the Lie algebra are in the kernel of the operator of the trivial connection. -/
theorem constant_mem_eigenspace_zero_flatTorus {c : Fin 3 → 𝔸} {e : 𝔸}
    (hc : ∀ i, c i ∈ Submodule.span ℝ (lieAlgebra G))
    (he : e ∈ Submodule.span ℝ (lieAlgebra G)) :
    (constantOneForm c, constantThreeForm e) ∈ SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 := by
  have h1 : constantOneForm c ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 1 := by
    refine ⟨(FlatTorus.isSmoothForm_iff _).mpr ?_, fun q v => ?_⟩
    · have : FlatTorus.pullback (constantOneForm c) = fun _ =>
          ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸 (0 : Fin 1)
            (∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c i)) :=
        rfl
      rw [this]
      exact contDiff_const
    · have key : ∀ w : EuclideanSpace ℝ (Fin 3),
          (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c j)) w ∈
            Submodule.span ℝ (lieAlgebra G) := fun w => by
        rw [sum_apply]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hc i)
      exact key (v 0)
  have h3 : constantThreeForm e ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 3 := by
    refine ⟨Manifold.IsSmoothForm.hodgeStar_flatTorus
      ((Manifold.isSmoothForm_constOfIsEmpty_iff (I := 𝓡 3) _).mpr contMDiff_const),
      fun q v => Manifold.hodgeStar_apply_mem _ _ _ (fun _ => he) v⟩
  have hdom := Connection.mem_domain_oddSignatureOperator_flatTorus
    (A := Connection.trivial (𝓡 3) (FlatTorus 3) G) (p := (constantOneForm c, constantThreeForm e))
    |>.mpr ⟨h1, h3⟩
  have ha : ∀ j : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) =>
      FlatTorus.pullback (constantOneForm c) y ![EuclideanSpace.single j 1]) = fun _ => c j :=
    fun j => funext fun y => constantOneForm_apply c (FlatTorus.proj y) j
  have hb : (fun y : EuclideanSpace ℝ (Fin 3) =>
      FlatTorus.pullback (constantThreeForm e) y ![EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) = fun _ => e :=
    funext fun y => constantThreeForm_apply e (FlatTorus.proj y)
  have da : ∀ (j : Fin 3) (x v : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        FlatTorus.pullback (constantOneForm c) y ![EuclideanSpace.single j 1]) x v = 0 :=
    fun j x v => by rw [ha j]; simp
  have db : ∀ x v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        FlatTorus.pullback (constantThreeForm e) y ![EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) x v = 0 :=
    fun x v => by rw [hb]; simp
  rw [SpectralFlow.mem_eigenspace]
  refine ⟨hdom, ?_⟩
  rw [zero_smul]
  have hpb := Connection.pullback_oddSignatureOperator_trivial_flatTorus ⟨_, hdom⟩
  have hE := (IsSpectralFlow.oddSignatureOperator_trivial_euclidean_eq_smul_iff
    ⟨(FlatTorus.pullback (constantOneForm c), FlatTorus.pullback (constantThreeForm e)),
      pullback_mem_domain_oddSignatureOperator (G := G) hdom⟩ 0).mpr ⟨fun x i => ?_, fun x => ?_⟩
  · rw [hE, zero_smul] at hpb
    exact Prod.ext (FlatTorus.pullback_injective ((congrArg Prod.fst hpb).trans rfl))
      (FlatTorus.pullback_injective ((congrArg Prod.snd hpb).trans rfl))
  · exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) (da _ x _) (da _ x _)) (db x _)).trans
      (by simp)
  · exact (Finset.sum_eq_zero fun i _ => da i x _).trans (zero_smul ℝ _).symm

/-- **The kernel on the flat three-torus.** For a group `G` in a finite-dimensional algebra, the
kernel of the operator of the trivial connection on the flat three-torus has four times the
dimension of the Lie algebra of `G`: it consists of the pairs of forms with constant
coefficients in the Lie algebra, three coefficients for the one-form and one for the
three-form. -/
theorem finrank_eigenspace_zero_flatTorus [FiniteDimensional ℝ 𝔸] :
    finrank ℝ (SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0) =
      4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) := by
  have hmem : ∀ p ∈ SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0,
      p.1 ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 1 ∧
        p.2 ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G 3 := fun p hp =>
    Connection.mem_domain_oddSignatureOperator_flatTorus.mp (SpectralFlow.eigenspace_le _ _ hp)
  let ev : SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 →ₗ[ℝ]
      (Fin 3 → Submodule.span ℝ (lieAlgebra G)) × Submodule.span ℝ (lieAlgebra G) :=
    { toFun := fun p =>
        (fun i => ⟨FlatTorus.pullback p.1.1 0 ![EuclideanSpace.single i 1],
          (hmem p.1 p.2).1.2 _ _⟩,
        ⟨FlatTorus.pullback p.1.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1], (hmem p.1 p.2).2.2 _ _⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨p, hp⟩ h0
    have hc := (eq_const_of_mem_eigenspace_flatTorus (μ := 0)
      (by simpa using Real.pi_pos) hp).1
    have h1 : ∀ i, FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1] = 0 := fun i =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h0) i)
    have h2 : FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1] = 0 := congrArg Subtype.val (congrArg Prod.snd h0)
    apply Subtype.ext
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
      refine ContinuousAlternatingMap.ext_one_form
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
      rw [Manifold.euclidean_three_basis]
      exact (hc.1 i z 0).trans (h1 i)
    · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
      refine ContinuousAlternatingMap.ext_three_form
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
      rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
        Manifold.euclidean_three_basis]
      exact (hc.2 z 0).trans h2
  have hsurj : Function.Surjective ev := by
    rintro ⟨c, e⟩
    refine ⟨⟨(constantOneForm fun i => (c i : 𝔸), constantThreeForm (e : 𝔸)),
      constant_mem_eigenspace_zero_flatTorus (fun i => (c i).2) e.2⟩, ?_⟩
    refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext ?_)
    · exact constantOneForm_apply _ (FlatTorus.proj 0) i
    · exact constantThreeForm_apply _ (FlatTorus.proj 0)
  rw [(LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod,
    Module.finrank_pi_fintype]
  simp
  ring

/-- On the flat three-torus the spectral subspace for `[0, 1]` of the operator of the trivial
connection is its kernel, zero being the only eigenvalue in that interval. -/
theorem spectralSubspace_Icc_zero_one_flatTorus :
    SpectralFlow.spectralSubspace
        (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
          (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 1) =
      SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 := by
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (le_iSup₂_of_le 0 ⟨le_rfl, zero_le_one⟩ le_rfl)
  by_cases h0 : μ = 0
  · rw [h0]
  · rw [eigenspace_oddSignatureOperator_trivial_flatTorus_eq_bot h0
      (lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩) (by linarith [Real.pi_gt_three]))]
    exact bot_le

/-- **Counting eigenvalues on the flat three-torus.** For a group `G` in a finite-dimensional
algebra, the operator of the trivial connection on the flat three-torus has, counted with
multiplicity, four times the dimension of the Lie algebra of `G` eigenvalues in `[0, 1]`, all of
them zero. -/
theorem eigenCount_oddSignatureOperator_trivial_flatTorus [FiniteDimensional ℝ 𝔸] :
    SpectralFlow.eigenCount
        (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
          (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 1) =
      4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) := by
  rw [SpectralFlow.eigenCount, spectralSubspace_Icc_zero_one_flatTorus,
    finrank_eigenspace_zero_flatTorus]

/-- **The flat three-torus.** On the torus `ℝ³ / ℤ³`, a closed oriented three-manifold, with its
flat metric and any group `G` of matrices in a finite-dimensional algebra, the spectral flow
modulo eight of the trivial connection is the class of minus four times the dimension of the Lie
algebra of `G`: nothing flows along the constant path, and the eigenvalue zero of the operator,
whose eigenvectors are the pairs of forms with constant coefficients in the Lie algebra, counts
as negative at the end of the path. -/
theorem isSpectralFlow_trivial_flatTorus [FiniteDimensional ℝ 𝔸] (G : Submonoid 𝔸) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (Connection.trivial (𝓡 3) (FlatTorus 3) G)
      (-((4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) : ℕ) : ZMod 8)) := by
  refine ⟨0, IsSpectralFlow.oddSignatureOperator_isSpectralFlow_trivial_flatTorus G, ?_⟩
  rw [eigenCount_singleton, finrank_eigenspace_zero_flatTorus]
  push_cast
  ring

/-- On the flat three-torus the spectral flow modulo eight of the trivial connection is the
class of minus four times the dimension of the Lie algebra and nothing else, for every group of
matrices in a finite-dimensional algebra. -/
theorem isSpectralFlow_trivial_flatTorus_iff [FiniteDimensional ℝ 𝔸] (G : Submonoid 𝔸)
    (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (Connection.trivial (𝓡 3) (FlatTorus 3) G) i ↔
      i = -((4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) : ℕ) : ZMod 8) :=
  ⟨fun h => h.unique (isSpectralFlow_trivial_flatTorus G),
    fun h => h ▸ isSpectralFlow_trivial_flatTorus G⟩

/-- **The three-torus of Mathlib.** The torus `UnitAddTorus (Fin 3)`, the product of three
circles `ℝ / ℤ`, which is compact, carries a structure of smooth three-manifold for which the
quotient map `ℝ³ → ℝ³ / ℤ³` is a local diffeomorphism, a Riemannian metric which is the inner
product of `ℝ³` on every tangent space, and an orientation, for which the spectral flow modulo
eight of the trivial connection is the class of minus four times the dimension of the Lie
algebra, for every group of matrices in a finite-dimensional algebra. -/
theorem exists_isSpectralFlow_trivial_unitAddTorus [FiniteDimensional ℝ 𝔸] (G : Submonoid 𝔸) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (UnitAddTorus (Fin 3)))
      (_ : IsManifold (𝓡 3) ∞ (UnitAddTorus (Fin 3)))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : UnitAddTorus (Fin 3) => TangentSpace (𝓡 3) x))
      (o : Manifold.Orientation (𝓡 3) (UnitAddTorus (Fin 3))),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
        (fun (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) => (x i : UnitAddCircle)) ∧
      (∀ (q : UnitAddTorus (Fin 3)) (v w : EuclideanSpace ℝ (Fin 3)),
        g.inner q v w = inner ℝ v w) ∧
      IsSpectralFlow g o (Connection.trivial (𝓡 3) (UnitAddTorus (Fin 3)) G)
        (-((4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) : ℕ) : ZMod 8)) :=
  ⟨(inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)),
    (inferInstance : IsManifold (𝓡 3) ∞ (FlatTorus 3)), FlatTorus.metric 3,
    FlatTorus.orientation 3, FlatTorus.isLocalDiffeomorph_proj ∞, FlatTorus.metric_inner,
    isSpectralFlow_trivial_flatTorus G⟩

/-- The pull-back to `ℝ³` of a connection on the flat three-torus: a connection on `ℝ³` whose
form is periodic. -/
noncomputable def pullbackConnection (A : Connection (𝓡 3) (FlatTorus 3) G) :
    Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3)) G where
  toFun := FlatTorus.pullback A.toFun
  smooth' := (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := 1)
    _).mpr ((FlatTorus.isSmoothForm_iff A.toFun).mp A.smooth')
  mem_lieAlgebra' := fun x v => A.mem_lieAlgebra' (FlatTorus.proj x) v

/-- The form of the pulled-back connection at `z` is the form of the connection at the image of
`z` in the torus. -/
theorem pullbackConnection_apply (A : Connection (𝓡 3) (FlatTorus 3) G)
    (z : EuclideanSpace ℝ (Fin 3)) : pullbackConnection A z = A (FlatTorus.proj z) :=
  rfl

/-- On the flat three-torus the covariant exterior derivative commutes with the pull-back to
`ℝ³`. -/
theorem pullback_covariantExtDeriv (A : Connection (𝓡 3) (FlatTorus 3) G) {k : ℕ}
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin k]→L[ℝ] 𝔸) :
    FlatTorus.pullback (A.covariantExtDeriv η) =
      (pullbackConnection A).covariantExtDeriv (FlatTorus.pullback η) := by
  change FlatTorus.pullback (Manifold.extDeriv (𝓡 3) η +
    Manifold.wedgeOne (𝓡 3) (commutator 𝔸) A.toFun η) = _
  rw [FlatTorus.pullback_add, Manifold.FlatTorus.pullback_extDeriv_self]
  rfl

/-- The operator of a connection on the flat three-torus commutes with the pull-back to `ℝ³`:
the pull-back of its value on `(a, b)` is the value on the pull-back of `(a, b)` of the operator
of the pulled-back connection on Euclidean space. -/
theorem Connection.pullback_oddSignatureOperator_flatTorus
    (A : Connection (𝓡 3) (FlatTorus 3) G)
    (p : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain) :
    (FlatTorus.pullback (oddSignatureOperator A
          (FlatTorus.metric 3) (FlatTorus.orientation 3) p).1,
        FlatTorus.pullback (oddSignatureOperator A
          (FlatTorus.metric 3) (FlatTorus.orientation 3) p).2) =
      oddSignatureOperator (pullbackConnection A)
        (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))) (Manifold.Orientation.euclidean 3)
        ⟨(FlatTorus.pullback p.1.1, FlatTorus.pullback p.1.2),
          pullback_mem_domain_oddSignatureOperator p.2⟩ := by
  rw [IsSpectralFlow.oddSignatureOperator_apply, IsSpectralFlow.oddSignatureOperator_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [FlatTorus.pullback_sub, Manifold.FlatTorus.pullback_hodgeStar,
      pullback_covariantExtDeriv, pullback_covariantExtDeriv,
      Manifold.FlatTorus.pullback_hodgeStar]
    rfl
  · dsimp only
    rw [pullback_covariantExtDeriv, Manifold.FlatTorus.pullback_hodgeStar]

/-- A pair of forms on the flat three-torus is determined by its coefficients: the values of the
one-form on the vectors `eᵢ` and of the three-form on `(e₀, e₁, e₂)`, at every point. -/
theorem ext_pair_flatTorus
    {p p' : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)}
    (h1 : ∀ (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      FlatTorus.pullback p.1 z ![EuclideanSpace.single i 1] =
        FlatTorus.pullback p'.1 z ![EuclideanSpace.single i 1])
    (h2 : ∀ z : EuclideanSpace ℝ (Fin 3),
      FlatTorus.pullback p.2 z ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1] =
        FlatTorus.pullback p'.2 z ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1]) : p = p' := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_one_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
    rw [Manifold.euclidean_three_basis]
    exact h1 z i
  · obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_three_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
    rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
      Manifold.euclidean_three_basis]
    exact h2 z

/-- The value on a tangent vector `w` of the one-form with constant coefficients `c i` is
`∑ i, w i • c i`. -/
theorem constantOneForm_apply_vec (c : Fin 3 → 𝔸) (q : FlatTorus 3)
    (w : EuclideanSpace ℝ (Fin 3)) : constantOneForm c q ![w] = ∑ i, w i • c i := by
  change (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c j)) w = _
  rw [sum_apply]
  rfl

/-- The one-form with constant coefficients is smooth. -/
theorem isSmoothForm_constantOneForm (c : Fin 3 → 𝔸) :
    Manifold.IsSmoothForm (𝓡 3) (constantOneForm c) := by
  refine (FlatTorus.isSmoothForm_iff _).mpr ?_
  have : FlatTorus.pullback (constantOneForm c) = fun _ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸 (0 : Fin 1)
        (∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (c i)) :=
    rfl
  rw [this]
  exact contDiff_const

/-- The three-form with a constant coefficient is smooth. -/
theorem isSmoothForm_constantThreeForm (e : 𝔸) :
    Manifold.IsSmoothForm (𝓡 3) (constantThreeForm e) :=
  Manifold.IsSmoothForm.hodgeStar_flatTorus
    ((Manifold.isSmoothForm_constOfIsEmpty_iff (I := 𝓡 3) _).mpr contMDiff_const)

/-- The pair of a one-form and a three-form on the flat three-torus with constant coefficients
`c₀`, `c₁`, `c₂` and `e`, as a linear map of the coefficients. -/
noncomputable def constantPair : ((Fin 3 → 𝔸) × 𝔸) →ₗ[ℝ]
    (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)) where
  toFun v := (constantOneForm v.1, constantThreeForm v.2)
  map_add' v w := by
    refine ext_pair_flatTorus (fun z i => ?_) (fun z => ?_)
    · exact (constantOneForm_apply _ (FlatTorus.proj z) i).trans
        (congrArg₂ (· + ·) (constantOneForm_apply v.1 (FlatTorus.proj z) i)
          (constantOneForm_apply w.1 (FlatTorus.proj z) i)).symm
    · exact (constantThreeForm_apply _ (FlatTorus.proj z)).trans
        (congrArg₂ (· + ·) (constantThreeForm_apply v.2 (FlatTorus.proj z))
          (constantThreeForm_apply w.2 (FlatTorus.proj z))).symm
  map_smul' t v := by
    refine ext_pair_flatTorus (fun z i => ?_) (fun z => ?_)
    · exact (constantOneForm_apply _ (FlatTorus.proj z) i).trans
        (congrArg (t • ·) (constantOneForm_apply v.1 (FlatTorus.proj z) i)).symm
    · exact (constantThreeForm_apply _ (FlatTorus.proj z)).trans
        (congrArg (t • ·) (constantThreeForm_apply v.2 (FlatTorus.proj z))).symm

/-- The pair with constant coefficients `c` and `e` consists of `constantOneForm c` and
`constantThreeForm e`. -/
theorem constantPair_apply (c : Fin 3 → 𝔸) (e : 𝔸) :
    constantPair (c, e) = (constantOneForm c, constantThreeForm e) :=
  rfl

/-- The coefficients determine the pair with constant coefficients. -/
theorem constantPair_injective : Function.Injective (constantPair (𝔸 := 𝔸)) := by
  intro v w h
  refine Prod.ext (funext fun i => ?_) ?_
  · have h1 := congrArg (fun p => p.1 (FlatTorus.proj 0) ![EuclideanSpace.single i 1]) h
    exact (constantOneForm_apply v.1 _ i).symm.trans (h1.trans (constantOneForm_apply w.1 _ i))
  · have h2 := congrArg (fun p => p.2 (FlatTorus.proj 0)
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) h
    exact (constantThreeForm_apply v.2 _).symm.trans (h2.trans (constantThreeForm_apply w.2 _))

/-- The pair with constant coefficients in the Lie algebra lies in the domain of the operator of
every connection on the flat three-torus. -/
theorem constantPair_mem_domain (A : Connection (𝓡 3) (FlatTorus 3) G) {v : (Fin 3 → 𝔸) × 𝔸}
    (hc : ∀ i, v.1 i ∈ Submodule.span ℝ (lieAlgebra G))
    (he : v.2 ∈ Submodule.span ℝ (lieAlgebra G)) :
    constantPair v ∈
      (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain := by
  refine Connection.mem_domain_oddSignatureOperator_flatTorus.mpr
    ⟨⟨isSmoothForm_constantOneForm v.1, fun q w => ?_⟩, ⟨isSmoothForm_constantThreeForm v.2,
      fun q w => Manifold.hodgeStar_apply_mem _ _ _ (fun _ => he) w⟩⟩
  have key : ∀ u : EuclideanSpace ℝ (Fin 3),
      (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (v.1 j)) u ∈
        Submodule.span ℝ (lieAlgebra G) := fun u => by
    rw [sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hc i)
  exact key (w 0)

/-- The connection `X dx₀` on the flat three-torus, for an element `X` of the Lie algebra of the
group: its form takes a tangent vector `w` to `w₀ • X`. -/
noncomputable def coordinateConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    Connection (𝓡 3) (FlatTorus 3) G where
  toFun := constantOneForm ![X, 0, 0]
  smooth' := isSmoothForm_constantOneForm _
  mem_lieAlgebra' := fun q w => by
    have key : ∀ u : EuclideanSpace ℝ (Fin 3),
        (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          ((![X, 0, 0] : Fin 3 → 𝔸) j)) u ∈ lieAlgebra G := fun u => by
      rw [sum_apply, Fin.sum_univ_three]
      simpa using smul_mem_lieAlgebra hX (u 0)
    exact key (w 0)

/-- The form of the connection `X dx₀` on a tangent vector `w` is `w₀ • X`. -/
theorem coordinateConnection_apply (X : 𝔸) (hX : X ∈ lieAlgebra G) (q : FlatTorus 3)
    (w : EuclideanSpace ℝ (Fin 3)) : coordinateConnection X hX q ![w] = w 0 • X := by
  refine (constantOneForm_apply_vec _ q w).trans ?_
  rw [Fin.sum_univ_three]
  simp

/-- The form of the connection `X dx₀` on the vectors of the standard basis. -/
theorem coordinateConnection_apply_single (X : 𝔸) (hX : X ∈ lieAlgebra G) (q : FlatTorus 3)
    (j : Fin 3) :
    coordinateConnection X hX q ![EuclideanSpace.single j 1] = (![X, 0, 0] : Fin 3 → 𝔸) j :=
  constantOneForm_apply _ q j

/-- The connection `0 dx₀` is the trivial connection. -/
theorem coordinateConnection_zero (h0 : (0 : 𝔸) ∈ lieAlgebra G) :
    coordinateConnection 0 h0 = Connection.trivial (𝓡 3) (FlatTorus 3) G := by
  have h : (coordinateConnection 0 h0).toFun = 0 := by
    funext q
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
    refine ContinuousAlternatingMap.ext_one_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
    rw [Manifold.euclidean_three_basis]
    refine (coordinateConnection_apply_single 0 h0 _ i).trans ?_
    fin_cases i <;> rfl
  cases hA : coordinateConnection 0 h0 with
  | mk f hs hm =>
    rw [hA] at h
    cases h
    rfl

/-- The connection `X dx₀` only depends on `X`. -/
theorem coordinateConnection_congr {X Y : 𝔸} (h : X = Y) (hX : X ∈ lieAlgebra G)
    (hY : Y ∈ lieAlgebra G) : coordinateConnection X hX = coordinateConnection Y hY := by
  subst h
  rfl

/-- The multiples of the connection `X dx₀` are the connections `t X dx₀`. -/
theorem smul_coordinateConnection (t : ℝ) (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    t • coordinateConnection X hX = coordinateConnection (t • X) (smul_mem_lieAlgebra hX t) :=
  Connection.ext_apply fun q w =>
    ((congrArg (fun Y : 𝔸 => t • Y) (coordinateConnection_apply X hX q w)).trans
      (smul_comm t _ X)).trans (coordinateConnection_apply (t • X) _ q w).symm

/-- The connection `(0 X) dx₀` is the trivial connection. -/
theorem coordinateConnection_zero_smul (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    coordinateConnection ((0 : ℝ) • X) (smul_mem_lieAlgebra hX 0) =
      Connection.trivial (𝓡 3) (FlatTorus 3) G := by
  have h0 : (0 : 𝔸) ∈ lieAlgebra G := by
    simpa using smul_mem_lieAlgebra hX 0
  exact (coordinateConnection_congr (zero_smul ℝ X) _ h0).trans (coordinateConnection_zero h0)

/-- The connection `X dx₀` on the flat three-torus is flat. -/
theorem isFlat_coordinateConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    (coordinateConnection X hX).IsFlat := by
  obtain ⟨A, hA, hflat⟩ := ConnectionSanity.exists_connection_flatTorus (G := G)
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight X)
    (fun v => smul_mem_lieAlgebra hX _)
  have hAX : A = coordinateConnection X hX :=
    Connection.ext_apply fun q v => (hA q v).trans (coordinateConnection_apply X hX q v).symm
  rw [← hAX]
  refine hflat.2 fun u v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_mul_smul_comm]
  rw [mul_comm]

/-- On the flat three-torus, in the coordinates of `ℝ³`, the one-form part of the value of the
operator of a connection `A` on `(a, b)` is the covariant curl of `a` minus the covariant
gradient of the coefficient of `b`: with `∇ⱼ = ∂ⱼ + [A eⱼ, ·]`, its value on `eᵢ` is
`∇ᵢ₊₁ aᵢ₊₂ - ∇ᵢ₊₂ aᵢ₊₁ - ∇ᵢ b (e₀, e₁, e₂)`, indices modulo three. -/
theorem IsSpectralFlow.oddSignatureOperator_flatTorus_fst (A : Connection (𝓡 3) (FlatTorus 3) G)
    (p : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain)
    (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    FlatTorus.pullback (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3) p).1 z ![EuclideanSpace.single i 1] =
      (fderiv ℝ (fun y => FlatTorus.pullback p.1.1 y ![EuclideanSpace.single (i + 2) 1]) z
            (EuclideanSpace.single (i + 1) 1) +
          commutator 𝔸 (A (FlatTorus.proj z) ![EuclideanSpace.single (i + 1) 1])
            (FlatTorus.pullback p.1.1 z ![EuclideanSpace.single (i + 2) 1])) -
        (fderiv ℝ (fun y => FlatTorus.pullback p.1.1 y ![EuclideanSpace.single (i + 1) 1]) z
            (EuclideanSpace.single (i + 2) 1) +
          commutator 𝔸 (A (FlatTorus.proj z) ![EuclideanSpace.single (i + 2) 1])
            (FlatTorus.pullback p.1.1 z ![EuclideanSpace.single (i + 1) 1])) -
        (fderiv ℝ (fun y => FlatTorus.pullback p.1.2 y ![EuclideanSpace.single 0 1,
            EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) z (EuclideanSpace.single i 1) +
          commutator 𝔸 (A (FlatTorus.proj z) ![EuclideanSpace.single i 1])
            (FlatTorus.pullback p.1.2 z ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
              EuclideanSpace.single 2 1])) :=
  (congrArg (fun P : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸) ×
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸) =>
      P.1 z ![EuclideanSpace.single i 1])
    (Connection.pullback_oddSignatureOperator_flatTorus A p)).trans
    (IsSpectralFlow.oddSignatureOperator_euclidean_fst (pullbackConnection A) ⟨_, _⟩ z i)

/-- On the flat three-torus, in the coordinates of `ℝ³`, the three-form part of the value of the
operator of a connection `A` on `(a, b)` is the covariant divergence of `a` times the volume
form: its value on `(e₀, e₁, e₂)` is `∇₀ a₀ + ∇₁ a₁ + ∇₂ a₂` with `∇ⱼ = ∂ⱼ + [A eⱼ, ·]`. -/
theorem IsSpectralFlow.oddSignatureOperator_flatTorus_snd (A : Connection (𝓡 3) (FlatTorus 3) G)
    (p : (oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain)
    (z : EuclideanSpace ℝ (Fin 3)) :
    FlatTorus.pullback (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3) p).2 z
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
      ∑ i : Fin 3, (fderiv ℝ (fun y => FlatTorus.pullback p.1.1 y ![EuclideanSpace.single i 1]) z
          (EuclideanSpace.single i 1) +
        commutator 𝔸 (A (FlatTorus.proj z) ![EuclideanSpace.single i 1])
          (FlatTorus.pullback p.1.1 z ![EuclideanSpace.single i 1])) :=
  (congrArg (fun P : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸) ×
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸) =>
      P.2 z ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
    (Connection.pullback_oddSignatureOperator_flatTorus A p)).trans
    (IsSpectralFlow.oddSignatureOperator_euclidean_snd (pullbackConnection A) ⟨_, _⟩ z)

/-- The operator of the connection `X dx₀` on the flat three-torus takes the pair with constant
coefficients `(c₀, c₁, c₂; e)` to the pair with constant coefficients
`(-[X, e], -[X, c₂], [X, c₁]; [X, c₀])`. -/
theorem IsSpectralFlow.oddSignatureOperator_coordinateConnection_constantPair (X : 𝔸)
    (hX : X ∈ lieAlgebra G) {v : (Fin 3 → 𝔸) × 𝔸}
    (hv : constantPair v ∈ (oddSignatureOperator (coordinateConnection X hX)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain) :
    oddSignatureOperator (coordinateConnection X hX)
        (FlatTorus.metric 3) (FlatTorus.orientation 3) ⟨constantPair v, hv⟩ =
      constantPair (![-(commutator 𝔸 X v.2), -(commutator 𝔸 X (v.1 2)), commutator 𝔸 X (v.1 1)],
        commutator 𝔸 X (v.1 0)) := by
  have ha : ∀ j : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) =>
      FlatTorus.pullback (constantPair v).1 y ![EuclideanSpace.single j 1]) = fun _ => v.1 j :=
    fun j => funext fun y => constantOneForm_apply v.1 (FlatTorus.proj y) j
  have hb : (fun y : EuclideanSpace ℝ (Fin 3) =>
      FlatTorus.pullback (constantPair v).2 y ![EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) = fun _ => v.2 :=
    funext fun y => constantThreeForm_apply v.2 (FlatTorus.proj y)
  have da : ∀ (j : Fin 3) (x w : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        FlatTorus.pullback (constantPair v).1 y ![EuclideanSpace.single j 1]) x w = 0 :=
    fun j x w => by rw [ha j]; simp
  have db : ∀ x w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
        FlatTorus.pullback (constantPair v).2 y ![EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) x w = 0 :=
    fun x w => by rw [hb]; simp
  refine ext_pair_flatTorus (fun z i => ?_) (fun z => ?_)
  · refine (IsSpectralFlow.oddSignatureOperator_flatTorus_fst _ ⟨_, hv⟩ z i).trans ?_
    refine (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (da (i + 2) z _)
        (congrArg₂ (fun P Q => commutator 𝔸 P Q)
          (coordinateConnection_apply_single X hX (FlatTorus.proj z) (i + 1))
          (constantOneForm_apply v.1 (FlatTorus.proj z) (i + 2))))
      (congrArg₂ (· + ·) (da (i + 1) z _)
        (congrArg₂ (fun P Q => commutator 𝔸 P Q)
          (coordinateConnection_apply_single X hX (FlatTorus.proj z) (i + 2))
          (constantOneForm_apply v.1 (FlatTorus.proj z) (i + 1)))))
      (congrArg₂ (· + ·) (db z _)
        (congrArg₂ (fun P Q => commutator 𝔸 P Q)
          (coordinateConnection_apply_single X hX (FlatTorus.proj z) i)
          (constantThreeForm_apply v.2 (FlatTorus.proj z))))).trans ?_
    refine Eq.trans ?_ (constantOneForm_apply _ (FlatTorus.proj z) i).symm
    fin_cases i <;> simp
  · refine (IsSpectralFlow.oddSignatureOperator_flatTorus_snd _ ⟨_, hv⟩ z).trans ?_
    refine (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (da i z _)
      (congrArg₂ (fun P Q => commutator 𝔸 P Q)
        (coordinateConnection_apply_single X hX (FlatTorus.proj z) i)
        (constantOneForm_apply v.1 (FlatTorus.proj z) i))).trans ?_
    refine Eq.trans ?_ (constantThreeForm_apply _ (FlatTorus.proj z)).symm
    rw [Fin.sum_univ_three]
    simp

/-- **Eigenvectors for the connection `X dx₀`.** In the coordinates of `ℝ³`, the coefficients
`aᵢ = a eᵢ` and `b (e₀, e₁, e₂)` of an eigenvector `(a, b)` for `μ` of the operator of the
connection `X dx₀` on the flat three-torus satisfy `curl a - grad b = μ a` and `div a = μ b`
with `∂₀` replaced by `∂₀ + [X, ·]`. -/
theorem system_of_mem_eigenspace_coordinateConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) {μ : ℝ}
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)}
    (hp : p ∈ SpectralFlow.eigenspace (oddSignatureOperator (coordinateConnection X hX)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ (fun y => FlatTorus.pullback p.1 y ![EuclideanSpace.single (i + 2) 1]) x
            (EuclideanSpace.single (i + 1) 1) +
          commutator 𝔸 ((![X, 0, 0] : Fin 3 → 𝔸) (i + 1))
            (FlatTorus.pullback p.1 x ![EuclideanSpace.single (i + 2) 1])) -
        (fderiv ℝ (fun y => FlatTorus.pullback p.1 y ![EuclideanSpace.single (i + 1) 1]) x
            (EuclideanSpace.single (i + 2) 1) +
          commutator 𝔸 ((![X, 0, 0] : Fin 3 → 𝔸) (i + 2))
            (FlatTorus.pullback p.1 x ![EuclideanSpace.single (i + 1) 1])) -
        (fderiv ℝ (fun y => FlatTorus.pullback p.2 y ![EuclideanSpace.single 0 1,
            EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) x (EuclideanSpace.single i 1) +
          commutator 𝔸 ((![X, 0, 0] : Fin 3 → 𝔸) i)
            (FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
              EuclideanSpace.single 2 1])) =
        μ • FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1]) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        ∑ i : Fin 3, (fderiv ℝ (fun y => FlatTorus.pullback p.1 y ![EuclideanSpace.single i 1]) x
            (EuclideanSpace.single i 1) +
          commutator 𝔸 ((![X, 0, 0] : Fin 3 → 𝔸) i)
            (FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1])) =
          μ • FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] := by
  obtain ⟨hdom, heq⟩ := SpectralFlow.mem_eigenspace.mp hp
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · have h1 := IsSpectralFlow.oddSignatureOperator_flatTorus_fst (coordinateConnection X hX)
      ⟨p, hdom⟩ x i
    rw [coordinateConnection_apply_single, coordinateConnection_apply_single,
      coordinateConnection_apply_single] at h1
    refine h1.symm.trans ?_
    rw [heq]
    rfl
  · have h2 := IsSpectralFlow.oddSignatureOperator_flatTorus_snd (coordinateConnection X hX)
      ⟨p, hdom⟩ x
    simp only [coordinateConnection_apply_single] at h2
    refine h2.symm.trans ?_
    rw [heq]
    rfl

/-- **Constant coefficients for the connection `X dx₀`.** Let `φ` be a continuous real linear
map from the algebra to the complex numbers on which the bracket with `X` acts by `i κ`, for a
real number `κ`, and let `(a, b)` be an eigenvector of the operator of the connection `X dx₀` on
the flat three-torus for a number `μ` whose square is none of the numbers
`(2 π n₀ + κ) ^ 2 + (2 π n₁) ^ 2 + (2 π n₂) ^ 2` with `n ≠ 0` in `ℤ³`.  Then the images under `φ`
of the coefficients `a eᵢ` and `b (e₀, e₁, e₂)` are constant. -/
theorem eq_const_of_mem_eigenspace_coordinateConnection (X : 𝔸) (hX : X ∈ lieAlgebra G)
    (φ : 𝔸 →L[ℝ] ℂ) {κ : ℝ} (hφ : ∀ v : 𝔸, φ (commutator 𝔸 X v) = Complex.I * κ * φ v) {μ : ℝ}
    (hμ : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      μ ^ 2 ≠ (2 * Real.pi * n 0 + κ) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2)
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)}
    (hp : p ∈ SpectralFlow.eigenspace (oddSignatureOperator (coordinateConnection X hX)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        φ (FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1]) =
          φ (FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1])) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        φ (FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) =
          φ (FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) := by
  obtain ⟨hdom, -⟩ := SpectralFlow.mem_eigenspace.mp hp
  obtain ⟨h1, h2⟩ := system_of_mem_eigenspace_coordinateConnection X hX hp
  have ha : ContDiff ℝ ∞ (FlatTorus.pullback p.1) := (FlatTorus.isSmoothForm_iff _).mp hdom.1.1.1
  have hb : ContDiff ℝ ∞ (FlatTorus.pullback p.2) := (FlatTorus.isSmoothForm_iff _).mp hdom.1.2.1
  have hca : ∀ i : Fin 3, ContDiff ℝ 1
      (fun y => FlatTorus.pullback p.1 y ![EuclideanSpace.single i 1]) := fun i =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸
      ![EuclideanSpace.single i 1]).contDiff.comp (ha.of_le (by simp))
  have hcb : ContDiff ℝ 1 (fun y => FlatTorus.pullback p.2 y ![EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1]).contDiff.comp (hb.of_le (by simp))
  have hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      FlatTorus.pullback p.1 (x + EuclideanSpace.single j 1) ![EuclideanSpace.single i 1] =
        FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] := fun i j x =>
    congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸 =>
      ζ ![EuclideanSpace.single i 1])
      (FlatTorus.pullback_eq_of_proj_eq p.1 (FlatTorus.proj_add_single_one x j))
  have hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      FlatTorus.pullback p.2 (x + EuclideanSpace.single j 1) ![EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
        FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1] := fun j x =>
    congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] 𝔸 =>
      ζ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
      (FlatTorus.pullback_eq_of_proj_eq p.2 (FlatTorus.proj_add_single_one x j))
  refine UnitAddTorus.eq_of_periodic_twisted_curl_sub_grad_eq_smul (τ := ![κ, 0, 0])
    (fun n hn => ?_) (fun j => commutator 𝔸 ((![X, 0, 0] : Fin 3 → 𝔸) j)) φ (fun j v => ?_)
    hca hcb hpa hpb h1 h2
  · rw [Fin.sum_univ_three]
    simpa using hμ n hn
  · fin_cases j
    · simpa using hφ v
    · simp
    · simp

/-- The action of the operator of the connection `X dx₀` on constant coefficients: the
coefficients `(c₀, c₁, c₂; e)` are sent to `(-[X, e], -[X, c₂], [X, c₁]; [X, c₀])`. -/
noncomputable def coordinateSymbol (X : 𝔸) : ((Fin 3 → 𝔸) × 𝔸) →ₗ[ℝ] ((Fin 3 → 𝔸) × 𝔸) where
  toFun v := (![-(commutator 𝔸 X v.2), -(commutator 𝔸 X (v.1 2)), commutator 𝔸 X (v.1 1)],
    commutator 𝔸 X (v.1 0))
  map_add' v w := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> simp [add_comm]
    · simp
  map_smul' t v := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> simp
    · simp

/-- The value of `coordinateSymbol`. -/
theorem coordinateSymbol_apply (X : 𝔸) (v : (Fin 3 → 𝔸) × 𝔸) :
    coordinateSymbol X v =
      (![-(commutator 𝔸 X v.2), -(commutator 𝔸 X (v.1 2)), commutator 𝔸 X (v.1 1)],
        commutator 𝔸 X (v.1 0)) :=
  rfl

/-- The action on constant coefficients is linear in `X`. -/
theorem coordinateSymbol_smul (t : ℝ) (X : 𝔸) (v : (Fin 3 → 𝔸) × 𝔸) :
    coordinateSymbol (t • X) v = t • coordinateSymbol X v := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [coordinateSymbol_apply]
  · simp [coordinateSymbol_apply]

/-- Twice the action on constant coefficients: every coefficient goes to minus its double
bracket with `X`. -/
theorem coordinateSymbol_coordinateSymbol (X : 𝔸) (v : (Fin 3 → 𝔸) × 𝔸) :
    coordinateSymbol X (coordinateSymbol X v) =
      (fun i => -(commutator 𝔸 X (commutator 𝔸 X (v.1 i))),
        -(commutator 𝔸 X (commutator 𝔸 X v.2))) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [coordinateSymbol_apply]
  · simp [coordinateSymbol_apply]

/-- A pair with constant coefficients `v` in the Lie algebra is an eigenvector for `μ` of the
operator of the connection `X dx₀` on the flat three-torus as soon as the action of the operator
on constant coefficients multiplies `v` by `μ`. -/
theorem constantPair_mem_eigenspace (X : 𝔸) (hX : X ∈ lieAlgebra G) {μ : ℝ}
    {v : (Fin 3 → 𝔸) × 𝔸} (hc : ∀ i, v.1 i ∈ Submodule.span ℝ (lieAlgebra G))
    (he : v.2 ∈ Submodule.span ℝ (lieAlgebra G)) (hv : coordinateSymbol X v = μ • v) :
    constantPair v ∈ SpectralFlow.eigenspace (oddSignatureOperator (coordinateConnection X hX)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ := by
  rw [SpectralFlow.mem_eigenspace]
  refine ⟨constantPair_mem_domain _ hc he, ?_⟩
  rw [IsSpectralFlow.oddSignatureOperator_coordinateConnection_constantPair, ← map_smul, ← hv]
  rfl

section Cube

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- An operator `N` with `N ^ 3 = 4 N` is diagonalisable: every vector is a sum of eigenvectors
for `0`, `2` and `-2`. -/
theorem iSup_eigenspace_eq_top_of_cube (N : End ℝ W) (hN : ∀ v, N (N (N v)) = (4 : ℝ) • N v) :
    ⨆ μ : ℝ, N.eigenspace μ = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  have e0 : v - (1 / 4 : ℝ) • N (N v) ∈ N.eigenspace 0 := by
    rw [End.mem_eigenspace_iff, map_sub, map_smul, hN]
    module
  have ep : (1 / 8 : ℝ) • (N (N v) + (2 : ℝ) • N v) ∈ N.eigenspace 2 := by
    rw [End.mem_eigenspace_iff, map_smul, map_add, map_smul, hN]
    module
  have em : (1 / 8 : ℝ) • (N (N v) - (2 : ℝ) • N v) ∈ N.eigenspace (-2) := by
    rw [End.mem_eigenspace_iff, map_smul, map_sub, map_smul, hN]
    module
  have hsum : v = v - (1 / 4 : ℝ) • N (N v) + (1 / 8 : ℝ) • (N (N v) + (2 : ℝ) • N v) +
      (1 / 8 : ℝ) • (N (N v) - (2 : ℝ) • N v) := by
    module
  rw [hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (le_iSup (fun μ : ℝ => N.eigenspace μ) 0 e0) (le_iSup (fun μ : ℝ => N.eigenspace μ) 2 ep))
    (le_iSup (fun μ : ℝ => N.eigenspace μ) (-2) em)

/-- An eigenvalue of an operator `N` with `N ^ 3 = 4 N` is `0` or has the absolute value `2`. -/
theorem eq_zero_or_abs_eq_two_of_hasEigenvalue_of_cube (N : End ℝ W)
    (hN : ∀ v, N (N (N v)) = (4 : ℝ) • N v) {μ : ℝ} (hμ : N.HasEigenvalue μ) :
    μ = 0 ∨ |μ| = 2 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : N v = μ • v := End.mem_eigenspace_iff.mp hv.1
  have h2 := hN v
  simp only [h1, map_smul, smul_smul] at h2
  rw [← sub_eq_zero, ← sub_smul] at h2
  have h3 := (smul_eq_zero.mp h2).resolve_right hv.2
  have h4 : μ * (μ - 2) * (μ + 2) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact Or.inl h6
    · right
      rw [sub_eq_zero.mp h6]
      norm_num
  · right
    rw [eq_neg_of_add_eq_zero_left h5]
    norm_num

/-- The eigenvalues of an operator `N` with `N ^ 3 = 4 N` are among `0`, `2` and `-2`, so of
absolute value at most two. -/
theorem abs_le_two_of_hasEigenvalue_of_cube (N : End ℝ W)
    (hN : ∀ v, N (N (N v)) = (4 : ℝ) • N v) {μ : ℝ} (hμ : N.HasEigenvalue μ) : |μ| ≤ 2 := by
  rcases eq_zero_or_abs_eq_two_of_hasEigenvalue_of_cube N hN hμ with h | h
  · rw [h]
    norm_num
  · exact h.le

/-- **A family `c t • N` with `N ^ 3 = 4 N`.**  On a finite-dimensional space, if `c` is
continuous on `[σ, τ]` with `|c t| ≤ 1` there, then `3` is a gap level of the family of
operators `c t • N`: their eigenvalues `0` and `± 2 c t` stay inside `[-2, 2]` and move
continuously. -/
theorem isGapLevel_smul_of_cube [FiniteDimensional ℝ W] (N : End ℝ W)
    (hN : ∀ v, N (N (N v)) = (4 : ℝ) • N v) {c : ℝ → ℝ} {σ τ : ℝ}
    (hc : ContinuousOn c (Set.Icc σ τ)) (hb : ∀ t ∈ Set.Icc σ τ, |c t| ≤ 1) :
    SpectralFlow.IsGapLevel (fun t => (c t • N).toPMap ⊤) σ τ 3 := by
  refine SpectralFlow.isGapLevel_smul_of_iSup_eigenspace_eq_top N
    (iSup_eigenspace_eq_top_of_cube N hN) hc (by norm_num) fun t ht μ hμ => ?_
  have h1 : |c t * μ| ≤ 2 := by
    rw [abs_mul]
    have := abs_le_two_of_hasEigenvalue_of_cube N hN hμ
    nlinarith [abs_nonneg (c t), abs_nonneg μ, hb t ht]
  have h2 := abs_le.mp h1
  constructor <;> intro h3 <;> linarith

/-- **A family `c t • N` with `N ^ 3 = 4 N`, away from zero.**  On a finite-dimensional space,
if `c` is continuous on `[σ, τ]` with `1 ≤ |c t|` there, then `1` is a gap level of the family
of operators `c t • N`: their eigenvalues are `0` and `± 2 c t`, and the last two stay outside
`[-1, 1]`. -/
theorem isGapLevel_smul_of_cube_of_one_le [FiniteDimensional ℝ W] (N : End ℝ W)
    (hN : ∀ v, N (N (N v)) = (4 : ℝ) • N v) {c : ℝ → ℝ} {σ τ : ℝ}
    (hc : ContinuousOn c (Set.Icc σ τ)) (hb : ∀ t ∈ Set.Icc σ τ, 1 ≤ |c t|) :
    SpectralFlow.IsGapLevel (fun t => (c t • N).toPMap ⊤) σ τ 1 := by
  refine SpectralFlow.isGapLevel_smul_of_iSup_eigenspace_eq_top N
    (iSup_eigenspace_eq_top_of_cube N hN) hc one_pos fun t ht μ hμ => ?_
  rcases eq_zero_or_abs_eq_two_of_hasEigenvalue_of_cube N hN hμ with h0 | h2
  · rw [h0, mul_zero]
    constructor <;> norm_num
  · have h1 : 2 ≤ |c t * μ| := by
      rw [abs_mul, h2]
      nlinarith [hb t ht]
    constructor <;> intro h3 <;> rw [h3] at h1 <;> norm_num at h1

/-- For an operator `N` with `N ^ 3 = 4 N` and a real number `x` with `1 ≤ |x|`, the operator
`x • N` has no eigenvalue `μ ≠ 0` with `|μ| ≤ 1`. -/
theorem eigenspace_smul_eq_bot_of_cube (N : End ℝ W) (hN : ∀ v, N (N (N v)) = (4 : ℝ) • N v)
    {x μ : ℝ} (hx : 1 ≤ |x|) (hμ0 : μ ≠ 0) (hμ : |μ| ≤ 1) : (x • N).eigenspace μ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [End.mem_eigenspace_iff, LinearMap.smul_apply] at hv
  have hx0 : x ≠ 0 := fun h => by
    rw [h, abs_zero] at hx
    linarith
  have h1 : N v = (x⁻¹ * μ) • v := by
    rw [← smul_smul, ← hv, smul_smul, inv_mul_cancel₀ hx0, one_smul]
  have h2 := hN v
  simp only [h1, map_smul, smul_smul] at h2
  rw [← sub_eq_zero, ← sub_smul] at h2
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exfalso
    have h4 : μ * (μ ^ 2 - 4 * x ^ 2) = 0 := by
      have h5 : x ^ 3 * (x⁻¹ * μ * (x⁻¹ * μ) * (x⁻¹ * μ) - 4 * (x⁻¹ * μ)) = 0 := by
        rw [h3, mul_zero]
      have h6 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
      linear_combination h5 - (μ ^ 3 * (x ^ 2 * x⁻¹ ^ 2 + x * x⁻¹ + 1) - 4 * μ * x ^ 2) * h6
    have h7 : μ ^ 2 = 4 * x ^ 2 := by
      rcases mul_eq_zero.mp h4 with h8 | h8
      · exact absurd h8 hμ0
      · linarith
    have h9 : μ ^ 2 ≤ 1 := by
      have := abs_le.mp hμ
      nlinarith
    have h10 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  · exact (Submodule.mem_bot ℝ).mpr h3

/-- A multiple `x • N` with `x ≠ 0` has the kernel of `N`. -/
theorem eigenspace_smul_zero (N : End ℝ W) {x : ℝ} (hx : x ≠ 0) :
    (x • N).eigenspace 0 = N.eigenspace 0 := by
  ext v
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, zero_smul, LinearMap.smul_apply,
    smul_eq_zero]
  exact ⟨fun h => h.resolve_left hx, Or.inr⟩

end Cube

section SU2

open scoped Matrix.Norms.L2Operator

/-- For the group `SU(2)` on the flat three-torus, the spectral flow modulo eight of the trivial
connection is four, the class of `-12`: nothing flows, and the eigenvalue zero of its operator
has the multiplicity `4 · 3`. -/
theorem isSpectralFlow_trivial_flatTorus_specialUnitaryGroup :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) 4 := by
  have h := isSpectralFlow_trivial_flatTorus (Matrix.specialUnitaryGroup (Fin 2) ℂ)
  have h4 : (-((4 * 3 : ℕ) : ZMod 8)) = 4 := by decide
  rw [span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2, h4] at h
  exact h

/-- For `SU(2)` on the flat three-torus, the operator of the trivial connection has twelve
eigenvalues in `[0, 1]`, counted with multiplicity: the kernel has dimension `4 · 3`. -/
theorem eigenCount_oddSignatureOperator_trivial_flatTorus_specialUnitaryGroup :
    SpectralFlow.eigenCount
        (oddSignatureOperator
          (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
          (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 1) = 12 := by
  rw [eigenCount_oddSignatureOperator_trivial_flatTorus,
    span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2]

/-- The commutator with the diagonal matrix `diag(i, -i)` multiplies the entry of index `(k, l)`
of a matrix by `i (κ k - κ l)`, where `κ 0 = 1` and `κ 1 = -1`. -/
theorem commutator_diag_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (k l : Fin 2) :
    commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] M k l =
      Complex.I * ((![1, -1] k - ![1, -1] l : ℝ) : ℂ) * M k l := by
  change (!![Complex.I, 0; 0, -Complex.I] * M - M * !![Complex.I, 0; 0, -Complex.I]) k l = _
  fin_cases k <;> fin_cases l <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    ring

/-- Three times the commutator with `diag(i, -i)` is minus four times the commutator. -/
theorem commutator_diag_cube (M : Matrix (Fin 2) (Fin 2) ℂ) :
    commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] M)) =
      (-4 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] M := by
  ext k l
  rw [commutator_diag_apply, commutator_diag_apply, Matrix.smul_apply, commutator_diag_apply]
  fin_cases k <;> fin_cases l <;> simp <;> ring_nf <;> simp

/-- The diagonal matrix `diag(i, -i)` lies in the Lie algebra of `SU(2)`. -/
theorem diag_mem_lieAlgebra_specialUnitaryGroup :
    (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [lieAlgebra_specialUnitaryGroup_two]
  exact SU2Rep.diag_mem_su2

/-- The squares `|2 π n + (κ, 0, 0)| ^ 2`, for `n ≠ 0` in `ℤ³` and `|κ| ≤ π`, are greater than
nine. -/
theorem sq_ne_of_abs_le {μ κ : ℝ} (hμ : |μ| ≤ 3) (hκ : |κ| ≤ Real.pi) (n : Fin 3 → ℤ)
    (hn : n ≠ 0) :
    μ ^ 2 ≠ (2 * Real.pi * n 0 + κ) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2 := by
  have hμ2 : μ ^ 2 ≤ 9 := by
    have := abs_le.mp hμ
    nlinarith
  have hπ := Real.pi_gt_three
  have hκ' := abs_le.mp hκ
  have hsq : ∀ m : ℤ, m ≠ 0 → (1 : ℝ) ≤ (m : ℝ) ^ 2 := fun m hm => by
    have : (1 : ℤ) ≤ m ^ 2 := by
      have := sq_nonneg m
      have h0 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
      omega
    exact_mod_cast this
  have hp2 : 9 ≤ Real.pi ^ 2 := by nlinarith
  have hbig : ∀ m : ℤ, m ≠ 0 → 36 ≤ (2 * Real.pi * (m : ℝ)) ^ 2 := fun m hm => by
    have h1 := hsq m hm
    have e : (2 * Real.pi * (m : ℝ)) ^ 2 = 4 * (Real.pi ^ 2 * (m : ℝ) ^ 2) := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr h1)]
  have p0 := sq_nonneg (2 * Real.pi * n 0 + κ)
  have p1 := sq_nonneg (2 * Real.pi * (n 1 : ℝ))
  have p2 := sq_nonneg (2 * Real.pi * (n 2 : ℝ))
  by_cases h1 : n 1 = 0
  · by_cases h2 : n 2 = 0
    · have h0 : n 0 ≠ 0 := fun h0 => hn (funext fun j => by fin_cases j <;> assumption)
      have hbig : 9 < (2 * Real.pi * n 0 + κ) ^ 2 := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have hle : (n 0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          have : 2 * Real.pi * n 0 + κ ≤ -Real.pi := by nlinarith
          nlinarith
        · have hge : (1 : ℝ) ≤ n 0 := by exact_mod_cast Int.add_one_le_of_lt hpos
          have : Real.pi ≤ 2 * Real.pi * n 0 + κ := by nlinarith
          nlinarith
      intro h
      linarith
    · have h36 := hbig (n 2) h2
      intro h
      linarith
  · have h36 := hbig (n 1) h1
    intro h
    linarith

/-- **Small eigenvalues on the torus for `SU(2)`.** For the connections `t diag(i, -i) dx₀` on
the flat three-torus with `|t| ≤ π / 2`, the eigenvectors of the operator for the numbers `μ`
with `|μ| ≤ 3` have constant coefficients. -/
theorem eq_const_of_mem_eigenspace_diag {t μ : ℝ} (ht : |t| ≤ Real.pi / 2) (hμ : |μ| ≤ 3)
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)}
    (hp : p ∈ SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ) :
    (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] =
          FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1]) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] =
          FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] := by
  have key : ∀ k l : Fin 2,
      (∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] k l =
          FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1] k l) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] k l =
          FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] k l := by
    intro k l
    have hκ : |t * (![1, -1] k - ![1, -1] l : ℝ)| ≤ Real.pi := by
      have h2 : |(![1, -1] k - ![1, -1] l : ℝ)| ≤ 2 := by
        fin_cases k <;> fin_cases l <;> norm_num
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg (![1, -1] k - ![1, -1] l : ℝ), Real.pi_pos,
        mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg (![1, -1] k - ![1, -1] l : ℝ))]
    refine eq_const_of_mem_eigenspace_coordinateConnection _ _
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ k l))
      (κ := t * (![1, -1] k - ![1, -1] l)) (fun v => ?_) (sq_ne_of_abs_le hμ hκ) hp
    have h1 : commutator (Matrix (Fin 2) (Fin 2) ℂ)
        (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) v =
        t • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] v := by
      rw [map_smul]
      rfl
    change (commutator (Matrix (Fin 2) (Fin 2) ℂ)
        (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) v) k l =
      Complex.I * ((t * (![1, -1] k - ![1, -1] l) : ℝ) : ℂ) * v k l
    rw [h1, Matrix.smul_apply, commutator_diag_apply, Complex.real_smul]
    push_cast
    ring
  exact ⟨fun i x => Matrix.ext fun k l => (key k l).1 i x,
    fun x => Matrix.ext fun k l => (key k l).2 x⟩

/-- For the connections `t diag(i, -i) dx₀` on the flat three-torus with `|t| ≤ π / 2`, an
eigenvector of the operator for a number `μ` with `|μ| ≤ 3` is a pair with constant coefficients
`v` in the Lie algebra `su(2)`, and the action of the operator on constant coefficients
multiplies `v` by `μ`. -/
theorem exists_constantPair_of_mem_eigenspace_diag {t μ : ℝ} (ht : |t| ≤ Real.pi / 2)
    (hμ : |μ| ≤ 3)
    {p : ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)}
    (hp : p ∈ SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ) :
    ∃ v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, v.1 i ∈ SU2Rep.su2) ∧ v.2 ∈ SU2Rep.su2 ∧ p = constantPair v ∧
        t • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) v =
          μ • v := by
  obtain ⟨hdom, heq⟩ := SpectralFlow.mem_eigenspace.mp hp
  obtain ⟨hc1, hc2⟩ := eq_const_of_mem_eigenspace_diag ht hμ hp
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
      ∀ i, c i = FlatTorus.pullback p.1 0 ![EuclideanSpace.single i 1] := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Matrix (Fin 2) (Fin 2) ℂ,
      e = FlatTorus.pullback p.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1] := ⟨_, rfl⟩
  have hpv : p = constantPair (c, e) :=
    ext_pair_flatTorus
      (fun z i => ((hc1 i z).trans (hc i).symm).trans
        (constantOneForm_apply c (FlatTorus.proj z) i).symm)
      (fun z => ((hc2 z).trans he.symm).trans (constantThreeForm_apply e (FlatTorus.proj z)).symm)
  have hmem := Connection.mem_domain_oddSignatureOperator_flatTorus.mp hdom
  refine ⟨(c, e), fun i => ?_, ?_, hpv, ?_⟩
  · have := hmem.1.2 (FlatTorus.proj 0) ![EuclideanSpace.single i 1]
    rw [span_lieAlgebra_specialUnitaryGroup_two] at this
    change c i ∈ SU2Rep.su2
    rw [hc i]
    exact this
  · have := hmem.2.2 (FlatTorus.proj 0)
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
    rw [span_lieAlgebra_specialUnitaryGroup_two] at this
    change e ∈ SU2Rep.su2
    rw [he]
    exact this
  · have hdom' := hdom
    rw [hpv] at hdom'
    have heq' := (congrArg _ (Subtype.ext hpv.symm :
      (⟨_, hdom'⟩ : (oddSignatureOperator
        (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain) = ⟨p, hdom⟩)).trans
      (heq.trans (congrArg (μ • ·) hpv))
    rw [IsSpectralFlow.oddSignatureOperator_coordinateConnection_constantPair] at heq'
    have h3 := constantPair_injective (heq'.trans (map_smul constantPair μ _).symm)
    rw [← coordinateSymbol_smul]
    exact h3

/-- The coefficients with values in `su(2)`: a real vector space of dimension twelve. -/
noncomputable def su2Coefficients :
    Submodule ℝ ((Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ) :=
  (Submodule.pi Set.univ fun _ => SU2Rep.su2).prod SU2Rep.su2

/-- Membership in `su2Coefficients`. -/
theorem mem_su2Coefficients
    {v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ} :
    v ∈ su2Coefficients ↔ (∀ i, v.1 i ∈ SU2Rep.su2) ∧ v.2 ∈ SU2Rep.su2 := by
  simp [su2Coefficients, Submodule.mem_prod, Submodule.mem_pi]

/-- The action on constant coefficients of the operator of the connection `diag(i, -i) dx₀`
preserves the coefficients in `su(2)`. -/
theorem coordinateSymbol_mem_su2Coefficients
    {v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ}
    (hv : v ∈ su2Coefficients) :
    coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) v ∈
      su2Coefficients := by
  rw [mem_su2Coefficients] at hv ⊢
  have hJ : ∀ c ∈ SU2Rep.su2, commutator (Matrix (Fin 2) (Fin 2) ℂ)
      !![Complex.I, 0; 0, -Complex.I] c ∈ SU2Rep.su2 := fun c hc =>
    mul_sub_mul_mem_su2 SU2Rep.diag_mem_su2 hc
  refine ⟨fun i => ?_, hJ _ (hv.1 0)⟩
  fin_cases i
  · exact SU2Rep.su2.neg_mem (hJ _ hv.2)
  · exact SU2Rep.su2.neg_mem (hJ _ (hv.1 2))
  · exact hJ _ (hv.1 1)

/-- The cube of the action on constant coefficients of the operator of the connection
`diag(i, -i) dx₀` is four times that action: its eigenvalues are `0`, `2` and `-2`. -/
theorem coordinateSymbol_diag_cube
    (v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ) :
    coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
      (coordinateSymbol !![Complex.I, 0; 0, -Complex.I]
        (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v)) =
      (4 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;>
      simp [coordinateSymbol_apply, commutator_diag_cube]
  · simp [coordinateSymbol_apply, commutator_diag_cube]

/-- If the action on constant coefficients of the operator of the connection `t diag(i, -i) dx₀`
multiplies `v` by `μ`, then `μ (μ ^ 2 - 4 t ^ 2) v = 0`: the eigenvalues are `0` and `± 2 t`. -/
theorem smul_eq_zero_of_coordinateSymbol_eq {t μ : ℝ}
    {v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ}
    (hv : t • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) v =
      μ • v) : (μ * (μ ^ 2 - 4 * t ^ 2)) • v = 0 := by
  have h1 := congrArg (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
    Matrix (Fin 2) (Fin 2) ℂ)) hv
  rw [map_smul, map_smul] at h1
  have h2 := congrArg (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
    Matrix (Fin 2) (Fin 2) ℂ)) h1
  rw [map_smul, map_smul, coordinateSymbol_diag_cube] at h2
  -- `h1 : t • N (N v) = μ • N v`, `h2 : t • 4 • N v = μ • N (N v)`
  have h3 : (μ ^ 2 - 4 * t ^ 2) • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) v = 0 := by
    have e1 : (μ ^ 2) • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) v = μ • (t • coordinateSymbol !![Complex.I, 0; 0, -Complex.I]
          (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v)) := by
      rw [h1, smul_smul]
      congr 1
      ring
    have e2 : μ • (t • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v)) =
        (4 * t ^ 2) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v := by
      rw [smul_comm μ t, ← h2, smul_smul, smul_smul]
      congr 1
      ring
    rw [sub_smul, e1, e2, sub_self]
  have h4 : (μ * (μ ^ 2 - 4 * t ^ 2)) • v = (μ ^ 2 - 4 * t ^ 2) • (μ • v) := by
    rw [smul_smul]
    congr 1
    ring
  rw [h4, ← hv, smul_comm, h3, smul_zero]

/-- A pair with constant coefficients `v` in `su(2)` is an eigenvector for `μ` of the operator of
the connection `t diag(i, -i) dx₀` as soon as the action on constant coefficients, multiplied by
`t`, multiplies `v` by `μ`. -/
theorem constantPair_mem_eigenspace_diag {t μ : ℝ}
    {v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ}
    (hv : v ∈ su2Coefficients)
    (h : t • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) v =
      μ • v) :
    constantPair v ∈ SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ := by
  rw [mem_su2Coefficients] at hv
  refine constantPair_mem_eigenspace _ _ (fun i => ?_) ?_ ((coordinateSymbol_smul t _ v).trans h)
  · rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact hv.1 i
  · rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact hv.2

/-- For `|t| ≤ 1` and `|μ| ≤ 3`, the eigenvectors for `μ` of the operator of the connection
`t diag(i, -i) dx₀` on the flat three-torus lie in the kernel of the operator of the trivial
connection, the case `t = 0`: they are pairs with constant coefficients in `su(2)`. -/
theorem eigenspace_diag_le {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 3) :
    SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ ≤
    SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 := by
  intro p hp
  obtain ⟨v, hv1, hv2, rfl, -⟩ := exists_constantPair_of_mem_eigenspace_diag
    (ht.trans Real.one_le_pi_div_two) hμ hp
  exact constantPair_mem_eigenspace_diag (mem_su2Coefficients.mpr ⟨hv1, hv2⟩)
    (by rw [zero_smul, zero_smul])

/-- For `|t| ≤ 1` the numbers `3` and `-3` are not eigenvalues of the operator of the connection
`t diag(i, -i) dx₀` on the flat three-torus. -/
theorem eigenspace_diag_eq_bot {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| = 3) :
    SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ = ⊥ := by
  refine eq_bot_iff.mpr fun p hp => ?_
  obtain ⟨v, -, -, rfl, hv⟩ := exists_constantPair_of_mem_eigenspace_diag
    (ht.trans Real.one_le_pi_div_two) hμ.le hp
  have h0 := smul_eq_zero_of_coordinateSymbol_eq hv
  have hne : μ * (μ ^ 2 - 4 * t ^ 2) ≠ 0 := by
    have hμ2 : μ ^ 2 = 9 := by
      rw [← sq_abs, hμ]
      norm_num
    have ht2 : t ^ 2 ≤ 1 := by
      have := abs_le.mp ht
      nlinarith
    have hμ0 : μ ≠ 0 := by
      intro h
      rw [h] at hμ
      norm_num at hμ
    exact mul_ne_zero hμ0 (by nlinarith)
  rw [(smul_eq_zero.mp h0).resolve_left hne, map_zero]
  exact Submodule.zero_mem _

/-- **The spectrum in `[-3, 3]` along the path.** For `|t| ≤ 1` the spectral subspace for
`[-3, 3]` of the operator of the connection `t diag(i, -i) dx₀` on the flat three-torus is the
kernel of the operator of the trivial connection, the case `t = 0`: the pairs with constant
coefficients in `su(2)`, a space of dimension twelve, which the operator splits into its
eigenspaces for `0`, `2 t` and `-2 t`. -/
theorem spectralSubspace_diag {t : ℝ} (ht : |t| ≤ 1) :
    SpectralFlow.spectralSubspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc (-3) 3) =
    SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 := by
  refine le_antisymm (iSup₂_le fun μ hμ => eigenspace_diag_le ht (abs_le.mpr hμ)) fun p hp => ?_
  obtain ⟨v, hv1, hv2, rfl, -⟩ := exists_constantPair_of_mem_eigenspace_diag
    (t := 0) (μ := 0) (by rw [abs_zero]; positivity) (by simp) hp
  have hv : v ∈ su2Coefficients := mem_su2Coefficients.mpr ⟨hv1, hv2⟩
  have hN := coordinateSymbol_mem_su2Coefficients hv
  have hNN := coordinateSymbol_mem_su2Coefficients hN
  have hcube := coordinateSymbol_diag_cube v
  have ht' := abs_le.mp ht
  -- the three components of `v`
  have h0 : v - (1 / 4 : ℝ) • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) ∈
      su2Coefficients := Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hNN)
  have hp : (1 / 8 : ℝ) • (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) +
      (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) ∈ su2Coefficients :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hNN (Submodule.smul_mem _ _ hN))
  have hm : (1 / 8 : ℝ) • (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) -
      (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) ∈ su2Coefficients :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hNN (Submodule.smul_mem _ _ hN))
  have e0 := constantPair_mem_eigenspace_diag (t := t) (μ := 0) h0 (by
    rw [map_sub, map_smul, hcube]
    module)
  have ep := constantPair_mem_eigenspace_diag (t := t) (μ := 2 * t) hp (by
    rw [map_smul, map_add, map_smul, hcube]
    module)
  have em := constantPair_mem_eigenspace_diag (t := t) (μ := -(2 * t)) hm (by
    rw [map_smul, map_sub, map_smul, hcube]
    module)
  have hsum : constantPair v =
      constantPair (v - (1 / 4 : ℝ) • coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v)) +
      constantPair ((1 / 8 : ℝ) • (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) +
        (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v)) +
      constantPair ((1 / 8 : ℝ) • (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) -
        (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v)) := by
    rw [← map_add, ← map_add]
    congr 1
    module
  rw [hsum]
  have m0 : (0 : ℝ) ∈ Set.Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have mp : 2 * t ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have mm : -(2 * t) ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  exact Submodule.add_mem _ (Submodule.add_mem _
    (SpectralFlow.eigenspace_le_spectralSubspace _ m0 e0)
    (SpectralFlow.eigenspace_le_spectralSubspace _ mp ep))
    (SpectralFlow.eigenspace_le_spectralSubspace _ mm em)

/-- The commutator of `diag(i, -i)` with itself vanishes. -/
theorem commutator_diag_self :
    commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      !![Complex.I, 0; 0, -Complex.I] = 0 :=
  sub_self _

/-- A matrix `c` of `su(2)` is the sum of its component along `X = diag(i, -i)` and of
`-[X, [X, c]] / 4`, its component in the plane on which the bracket with `X` is invertible. -/
theorem eq_smul_diag_sub_of_mem_su2 {c : Matrix (Fin 2) (Fin 2) ℂ} (hc : c ∈ SU2Rep.su2) :
    c = (c 0 0).im • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) -
      (1 / 4 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] c) := by
  obtain ⟨x, y, z, rfl⟩ := SU2Rep.mem_su2_iff_exists.mp hc
  ext k l
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, commutator_diag_apply,
    commutator_diag_apply]
  fin_cases k <;> fin_cases l <;> simp [SU2Rep.su2Mat, Complex.ext_iff] <;> ring_nf <;> simp

/-- A matrix of `su(2)` that commutes with `X = diag(i, -i)` is a real multiple of `X`. -/
theorem eq_smul_diag_of_commutator_eq_zero {c : Matrix (Fin 2) (Fin 2) ℂ} (hc : c ∈ SU2Rep.su2)
    (h : commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] c = 0) :
    c = (c 0 0).im • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 := eq_smul_diag_sub_of_mem_su2 hc
  rw [h, map_zero, smul_zero, sub_zero] at h1
  exact h1

/-- The coefficients `(c₀, c₁, x₂ X + [X, c₁] / 2; x₃ X + [X, c₀] / 2)`, for `c₀`, `c₁` in
`su(2)` and real numbers `x₂`, `x₃`, where `X = diag(i, -i)`: the constant coefficients of the
sums of eigenvectors for `0` and for `2` of the operator of the connection `X dx₀`. -/
noncomputable def nonnegCoefficients : ((SU2Rep.su2 × SU2Rep.su2) × (ℝ × ℝ)) →ₗ[ℝ]
    ((Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ) where
  toFun w := (![(w.1.1 : Matrix (Fin 2) (Fin 2) ℂ), (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ),
      w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ)],
    w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ))
  map_add' w w' := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i
      · rfl
      · rfl
      · change (w + w').2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            ((w + w').1.2 : Matrix (Fin 2) (Fin 2) ℂ) =
          (w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (w'.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w'.1.2 : Matrix (Fin 2) (Fin 2) ℂ))
        rw [Prod.snd_add, Prod.fst_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        module
    · change (w + w').2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            ((w + w').1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (w'.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w'.1.1 : Matrix (Fin 2) (Fin 2) ℂ))
      rw [Prod.snd_add, Prod.fst_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
      module
  map_smul' t w := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i
      · rfl
      · rfl
      · change (t • w).2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            ((t • w).1.2 : Matrix (Fin 2) (Fin 2) ℂ) =
          t • (w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ))
        rw [Prod.smul_snd, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
          map_smul, smul_eq_mul]
        module
    · change (t • w).2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            ((t • w).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
          t • (w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ))
      rw [Prod.smul_snd, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
        map_smul, smul_eq_mul]
      module

/-- The value of `nonnegCoefficients`. -/
theorem nonnegCoefficients_apply (w : (SU2Rep.su2 × SU2Rep.su2) × (ℝ × ℝ)) :
    nonnegCoefficients w = (![(w.1.1 : Matrix (Fin 2) (Fin 2) ℂ),
      (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ),
      w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ)],
    w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

/-- The coefficients `nonnegCoefficients w` have values in `su(2)`. -/
theorem nonnegCoefficients_mem_su2Coefficients (w : (SU2Rep.su2 × SU2Rep.su2) × (ℝ × ℝ)) :
    nonnegCoefficients w ∈ su2Coefficients := by
  rw [mem_su2Coefficients]
  have hJ : ∀ c ∈ SU2Rep.su2, commutator (Matrix (Fin 2) (Fin 2) ℂ)
      !![Complex.I, 0; 0, -Complex.I] c ∈ SU2Rep.su2 := fun c hc =>
    mul_sub_mul_mem_su2 SU2Rep.diag_mem_su2 hc
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact w.1.1.2
    · exact w.1.2.2
    · exact SU2Rep.su2.add_mem (SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2)
        (SU2Rep.su2.smul_mem _ (hJ _ w.1.2.2))
  · exact SU2Rep.su2.add_mem (SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2)
      (SU2Rep.su2.smul_mem _ (hJ _ w.1.1.2))

/-- On the coefficients `nonnegCoefficients w` the square of the action of the operator of the
connection `diag(i, -i) dx₀` is twice the action: they are sums of eigenvectors for `0` and
for `2`. -/
theorem coordinateSymbol_coordinateSymbol_nonnegCoefficients
    (w : (SU2Rep.su2 × SU2Rep.su2) × (ℝ × ℝ)) :
    coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] (nonnegCoefficients w)) =
      (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] (nonnegCoefficients w) := by
  have hX := commutator_diag_self
  have h3 := commutator_diag_cube
  rw [coordinateSymbol_coordinateSymbol]
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i
    · change -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ))) =
        (2 : ℝ) • -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
            (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ)
              !![Complex.I, 0; 0, -Complex.I] (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ)))
      rw [map_add, map_smul, map_smul, hX]
      module
    · change -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ))) =
        (2 : ℝ) • -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
            (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ)
              !![Complex.I, 0; 0, -Complex.I] (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ)))
      rw [map_add, map_smul, map_smul, hX]
      module
    · change -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
            (w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
              (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ)
                !![Complex.I, 0; 0, -Complex.I] (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ)))) =
        (2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [map_add, map_smul, map_smul, hX, smul_zero, zero_add, map_smul, h3]
      module
  · change -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
            (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ)
              !![Complex.I, 0; 0, -Complex.I] (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ)))) =
      (2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [map_add, map_smul, map_smul, hX, smul_zero, zero_add, map_smul, h3]
    module

/-- Coefficients `v` in `su(2)` on which the square of the action of the operator of the
connection `diag(i, -i) dx₀` is twice the action are of the form `nonnegCoefficients w`. -/
theorem exists_nonnegCoefficients_eq
    {v : (Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ}
    (hv : v ∈ su2Coefficients)
    (h : coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) =
      (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) :
    ∃ w, nonnegCoefficients w = v := by
  rw [mem_su2Coefficients] at hv
  rw [coordinateSymbol_coordinateSymbol] at h
  have h2 : -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] (v.1 2))) =
      (2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] (v.1 1) :=
    congrFun (congrArg Prod.fst h) 2
  have h3 : -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] v.2)) =
      (2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] (v.1 0) :=
    congrArg Prod.snd h
  refine ⟨((⟨v.1 0, hv.1 0⟩, ⟨v.1 1, hv.1 1⟩), ((v.1 2 0 0).im, (v.2 0 0).im)), ?_⟩
  rw [nonnegCoefficients_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i
    · rfl
    · rfl
    · change (v.1 2 0 0).im • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (v.1 1) = v.1 2
      conv_rhs => rw [eq_smul_diag_sub_of_mem_su2 (hv.1 2)]
      rw [sub_eq_add_neg, ← smul_neg, h2]
      module
  · change (v.2 0 0).im • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (v.1 0) = v.2
    conv_rhs => rw [eq_smul_diag_sub_of_mem_su2 hv.2]
    rw [sub_eq_add_neg, ← smul_neg, h3]
    module

/-- The map `nonnegCoefficients` is injective. -/
theorem nonnegCoefficients_injective : Function.Injective nonnegCoefficients := by
  refine (injective_iff_map_eq_zero nonnegCoefficients).mpr fun w hw => ?_
  rw [nonnegCoefficients_apply] at hw
  have h0 : (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrFun (congrArg Prod.fst hw) 0
  have h1 : (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrFun (congrArg Prod.fst hw) 1
  have h2 : w.2.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (w.1.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrFun (congrArg Prod.fst hw) 2
  have h3 : w.2.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (w.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrArg Prod.snd hw
  rw [h1, map_zero, smul_zero, add_zero] at h2
  rw [h0, map_zero, smul_zero, add_zero] at h3
  have hx : ∀ x : ℝ, x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      x = 0 := fun x hx => by
    have := congrFun (congrFun hx 0) 0
    simpa using this
  refine Prod.ext (Prod.ext (Subtype.ext h0) (Subtype.ext h1)) (Prod.ext (hx _ h2) (hx _ h3))

/-- **The non-negative spectrum at the end of the path.** The spectral subspace for `[0, 3]` of
the operator of the connection `diag(i, -i) dx₀` on the flat three-torus consists of the pairs
with constant coefficients `nonnegCoefficients w`: the sums of eigenvectors for `0` and `2`. -/
theorem spectralSubspace_diag_one :
    SpectralFlow.spectralSubspace (oddSignatureOperator
      (coordinateConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) =
    LinearMap.range (constantPair ∘ₗ nonnegCoefficients) := by
  refine le_antisymm (iSup₂_le fun μ hμ p hp => ?_) ?_
  · obtain ⟨v, hv1, hv2, rfl, hv⟩ := exists_constantPair_of_mem_eigenspace_diag (t := 1)
      (by rw [abs_one]; exact Real.one_le_pi_div_two) (abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩) hp
    have h0 := smul_eq_zero_of_coordinateSymbol_eq hv
    rw [one_smul] at hv
    have hNN : coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v) =
        (2 : ℝ) • coordinateSymbol !![Complex.I, 0; 0, -Complex.I] v := by
      rcases smul_eq_zero.mp h0 with hμ0 | hv0
      · rcases mul_eq_zero.mp hμ0 with hμ1 | hμ2
        · rw [hμ1, zero_smul] at hv
          rw [hv, map_zero, smul_zero]
        · have hμ3 : μ = 2 := by nlinarith [hμ.1]
          rw [hμ3] at hv
          rw [hv, map_smul, hv]
      · rw [hv0, map_zero, map_zero, smul_zero]
    obtain ⟨w, rfl⟩ := exists_nonnegCoefficients_eq (mem_su2Coefficients.mpr ⟨hv1, hv2⟩) hNN
    exact LinearMap.mem_range.mpr ⟨w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    have hv := nonnegCoefficients_mem_su2Coefficients w
    have hN := coordinateSymbol_mem_su2Coefficients hv
    have h2 := coordinateSymbol_coordinateSymbol_nonnegCoefficients w
    have e0 := constantPair_mem_eigenspace_diag (t := 1) (μ := 0)
      (Submodule.sub_mem _ hv (Submodule.smul_mem _ (1 / 2 : ℝ) hN)) (by
        rw [map_sub, map_smul, h2]
        module)
    have e2 := constantPair_mem_eigenspace_diag (t := 1) (μ := 2)
      (Submodule.smul_mem _ (1 / 2 : ℝ) hN) (by
        rw [map_smul, h2]
        module)
    have hsum : (constantPair ∘ₗ nonnegCoefficients) w =
        constantPair (nonnegCoefficients w - (1 / 2 : ℝ) • coordinateSymbol
          (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) (nonnegCoefficients w)) +
        constantPair ((1 / 2 : ℝ) • coordinateSymbol
          (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) (nonnegCoefficients w)) := by
      rw [← map_add, sub_add_cancel]
      rfl
    rw [hsum]
    have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have m2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    exact Submodule.add_mem _ (SpectralFlow.eigenspace_le_spectralSubspace _ m0 e0)
      (SpectralFlow.eigenspace_le_spectralSubspace _ m2 e2)

/-- The operator of the connection `diag(i, -i) dx₀` on the flat three-torus has eight
eigenvalues in `[0, 3]`, counted with multiplicity: four times `0` and four times `2`. -/
theorem eigenCount_diag_one :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) = 8 := by
  have hinj : Function.Injective (constantPair ∘ₗ nonnegCoefficients) :=
    (constantPair_injective (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp nonnegCoefficients_injective
  unfold SpectralFlow.eigenCount
  rw [spectralSubspace_diag_one, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, SU2Rep.finrank_su2, Module.finrank_self]

/-- For `SU(2)` on the flat three-torus, the operator of the trivial connection, the start of the
path `t ↦ t diag(i, -i) dx₀`, has twelve eigenvalues in `[0, 3]`, counted with multiplicity:
twelve times `0`. -/
theorem eigenCount_diag_zero :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) = 12 := by
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hspec : SpectralFlow.spectralSubspace (oddSignatureOperator
      (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) =
      SpectralFlow.eigenspace (oddSignatureOperator
        (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
            Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 :=
    le_antisymm
      (iSup₂_le fun μ hμ => eigenspace_diag_le (t := 0) (by simp)
        (abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩))
      (SpectralFlow.eigenspace_le_spectralSubspace _ m0)
  unfold SpectralFlow.eigenCount
  rw [hspec, coordinateConnection_zero_smul _ diag_mem_lieAlgebra_specialUnitaryGroup,
    finrank_eigenspace_zero_flatTorus, span_lieAlgebra_specialUnitaryGroup_two,
    SU2Rep.finrank_su2]

/-- The coefficients `(x₀ X, x₁ X, x₂ X; y X)`, for real numbers `x₀`, `x₁`, `x₂`, `y`, where
`X = diag(i, -i)`: the constant coefficients of the kernel of the operator of the connection
`X dx₀`. -/
noncomputable def kernelCoefficients : ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
    ((Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ) :=
  (LinearMap.pi fun i => (LinearMap.toSpanSingleton ℝ (Matrix (Fin 2) (Fin 2) ℂ)
      !![Complex.I, 0; 0, -Complex.I]).comp (LinearMap.proj i)).prodMap
    (LinearMap.toSpanSingleton ℝ (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I])

/-- The value of `kernelCoefficients`. -/
theorem kernelCoefficients_apply (w : (Fin 3 → ℝ) × ℝ) :
    kernelCoefficients w =
      (fun i => w.1 i • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ),
        w.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

/-- A real multiple of `diag(i, -i)` vanishes only if the factor does. -/
theorem eq_zero_of_smul_diag_eq_zero {x : ℝ}
    (hx : x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = 0) : x = 0 := by
  have := congrFun (congrFun hx 0) 0
  simpa using this

/-- The map `kernelCoefficients` is injective. -/
theorem kernelCoefficients_injective : Function.Injective kernelCoefficients := by
  refine (injective_iff_map_eq_zero kernelCoefficients).mpr fun w hw => ?_
  rw [kernelCoefficients_apply] at hw
  exact Prod.ext (funext fun i => eq_zero_of_smul_diag_eq_zero (congrFun (congrArg Prod.fst hw) i))
    (eq_zero_of_smul_diag_eq_zero (congrArg Prod.snd hw))

/-- **The kernel at the end of the path.** The kernel of the operator of the connection
`diag(i, -i) dx₀` on the flat three-torus consists of the pairs with constant coefficients
`kernelCoefficients w`: the coefficients in `su(2)` that commute with `diag(i, -i)`, which are
its real multiples. -/
theorem eigenspace_zero_diag_one :
    SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 =
    LinearMap.range (constantPair ∘ₗ kernelCoefficients) := by
  refine le_antisymm (fun p hp => ?_) ?_
  · obtain ⟨v, hv1, hv2, rfl, hv⟩ := exists_constantPair_of_mem_eigenspace_diag (t := 1)
      (μ := 0) (by rw [abs_one]; exact Real.one_le_pi_div_two) (by simp) hp
    rw [one_smul, zero_smul, coordinateSymbol_apply] at hv
    have he : -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] v.2) = 0 :=
      congrFun (congrArg Prod.fst hv) 0
    have h2 : -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (v.1 2)) = 0 := congrFun (congrArg Prod.fst hv) 1
    have h1 : commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (v.1 1) = 0 := congrFun (congrArg Prod.fst hv) 2
    have h0 : commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (v.1 0) = 0 := congrArg Prod.snd hv
    refine ⟨(fun i => (v.1 i 0 0).im, (v.2 0 0).im), congrArg constantPair ?_⟩
    rw [kernelCoefficients_apply]
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i
      · exact (eq_smul_diag_of_commutator_eq_zero (hv1 0) h0).symm
      · exact (eq_smul_diag_of_commutator_eq_zero (hv1 1) h1).symm
      · exact (eq_smul_diag_of_commutator_eq_zero (hv1 2) (neg_eq_zero.mp h2)).symm
    · exact (eq_smul_diag_of_commutator_eq_zero hv2 (neg_eq_zero.mp he)).symm
  · rintro _ ⟨w, rfl⟩
    have hz : ∀ x : ℝ, commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := fun x => by
      rw [map_smul, commutator_diag_self, smul_zero]
    refine constantPair_mem_eigenspace_diag (t := 1) (μ := 0)
      (mem_su2Coefficients.mpr ⟨fun i => SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2,
        SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2⟩) ?_
    rw [one_smul, zero_smul, kernelCoefficients_apply, coordinateSymbol_apply]
    simp only [hz, neg_zero]
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl

/-- The eigenvalue zero of the operator of the connection `diag(i, -i) dx₀` on the flat
three-torus has the multiplicity four: one for the three-forms and three for the one-forms with
constant coefficients along `diag(i, -i)`. -/
theorem eigenCount_zero_diag :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 4 := by
  have hinj : Function.Injective (constantPair ∘ₗ kernelCoefficients) :=
    (constantPair_injective (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp kernelCoefficients_injective
  rw [eigenCount_singleton, coordinateConnection_congr (one_smul ℝ _).symm
    diag_mem_lieAlgebra_specialUnitaryGroup
    (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1), eigenspace_zero_diag_one,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_self]
  simp

/-- The action on constant coefficients of the operator of the connection `diag(i, -i) dx₀`, as
an operator on the coefficients with values in `su(2)`. -/
noncomputable def su2Symbol : End ℝ su2Coefficients :=
  (coordinateSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)).restrict
    fun _ hv => coordinateSymbol_mem_su2Coefficients hv

/-- The cube of `su2Symbol` is four times `su2Symbol`. -/
theorem su2Symbol_cube (v : su2Coefficients) :
    su2Symbol (su2Symbol (su2Symbol v)) = (4 : ℝ) • su2Symbol v :=
  Subtype.ext (coordinateSymbol_diag_cube v)

/-- **The window `[-3, 3]` along the path.** For `|t| ≤ π / 2` and `|μ| ≤ 3`, the eigenvectors
for `μ` of the operator of the connection `t diag(i, -i) dx₀` on the flat three-torus are the pairs
with constant coefficients `v` in `su(2)` that the action on constant coefficients, multiplied
by `t`, multiplies by `μ`: in the window the operator is the operator `t • su2Symbol` of a space
of dimension twelve. -/
theorem eigenspace_diag_eq_map {t μ : ℝ} (ht : |t| ≤ Real.pi / 2) (hμ : |μ| ≤ 3) :
    SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ =
    (SpectralFlow.eigenspace ((t • su2Symbol).toPMap ⊤) μ).map
      (constantPair ∘ₗ su2Coefficients.subtype) := by
  rw [SpectralFlow.eigenspace_toPMap]
  refine le_antisymm (fun p hp => ?_) ?_
  · obtain ⟨v, hv1, hv2, rfl, hv⟩ := exists_constantPair_of_mem_eigenspace_diag ht hμ hp
    refine ⟨⟨v, mem_su2Coefficients.mpr ⟨hv1, hv2⟩⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff]
    exact Subtype.ext hv
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff] at hw
    exact constantPair_mem_eigenspace_diag w.2 (congrArg Subtype.val hw)

/-- **A gap level along a path of multiples.** If `c` is continuous on `[σ, τ]` with
`|c t| ≤ 1` there, then `3` is a gap level over `[σ, τ]` of the operators of the connections
`c t diag(i, -i) dx₀` on the flat three-torus: in the window `[-3, 3]` their eigenvalues are
`0`, `2 c t` and `-2 c t`, which move continuously and never reach `± 3`. -/
theorem isGapLevel_diag {c : ℝ → ℝ} {σ τ : ℝ} (hc : ContinuousOn c (Set.Icc σ τ))
    (hb : ∀ t ∈ Set.Icc σ τ, |c t| ≤ 1) :
    SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (c t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) σ τ 3 :=
  (isGapLevel_smul_of_cube su2Symbol su2Symbol_cube hc hb).of_eigenspace_eq_map
    (constantPair ∘ₗ su2Coefficients.subtype)
    (constantPair_injective.comp Subtype.val_injective)
    fun t ht _ hμ => eigenspace_diag_eq_map ((hb t ht).trans Real.one_le_pi_div_two)
      (abs_le.mpr hμ)

/-- **The integer along the straight path.** For `SU(2)` on the flat three-torus, the operators
of the connections `t diag(i, -i) dx₀`, `t` from `0` to `1`, have the spectral flow `-4`: the
twelve eigenvalues `0` of the start split into four eigenvalues `0`, four eigenvalues `2 t` and
four eigenvalues `-2 t`, and nothing else enters `[-3, 3]`, so there are twelve eigenvalues in
`[0, 3]` at the start and eight at the end. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-4) := by
  have hgap : SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 3 :=
    isGapLevel_diag (c := fun t => t) continuousOn_id
      fun t ht => abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hflow := SpectralFlow.IsGapLevel.isSpectralFlow zero_le_one hgap
  simp only [eigenCount_diag_one, eigenCount_diag_zero] at hflow
  convert hflow using 1
  norm_num

/-- **The integer along the reversed path.** Run backwards, from the connection
`diag(i, -i) dx₀` to the trivial connection, the same operators have the spectral flow `4`, not
`-4`: eight eigenvalues in `[0, 3]` at the start and twelve at the end.  The direction of the
path is seen by the integer, although the classes of `4` and `-4` modulo eight agree. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_reverse :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((1 - t) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (1 - t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 4 := by
  have hgap : SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((1 - t) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (1 - t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 3 :=
    isGapLevel_diag (c := fun t => 1 - t) (continuousOn_const.sub continuousOn_id)
      fun t ht => abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hflow := SpectralFlow.IsGapLevel.isSpectralFlow zero_le_one hgap
  simp only [sub_self, sub_zero, eigenCount_diag_one, eigenCount_diag_zero] at hflow
  convert hflow using 1
  norm_num

/-- **Other paths of multiples.** For `SU(2)` on the flat three-torus, along every path
`t ↦ c t diag(i, -i) dx₀` with `c` continuous on `[0, 1]`, `c 0 = 0`, `c 1 = 1` and `|c t| ≤ 1`,
the operators have the same spectral flow `-4` as along the straight path `c t = t`. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_path {c : ℝ → ℝ}
    (hc : ContinuousOn c (Set.Icc 0 1)) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |c t| ≤ 1)
    (h0 : c 0 = 0) (h1 : c 1 = 1) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (c t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-4) := by
  have hflow := SpectralFlow.IsGapLevel.isSpectralFlow zero_le_one (isGapLevel_diag hc hb)
  simp only [h0, h1, eigenCount_diag_one, eigenCount_diag_zero] at hflow
  convert hflow using 1
  norm_num

/-- **A connection with a flow.** For `SU(2)` on the flat three-torus, the spectral flow modulo
eight of the flat connection `diag(i, -i) dx₀` is zero, the class of `-8`: the spectral flow `-4`
of the operators along the path `t ↦ t diag(i, -i) dx₀` from the trivial connection, less the
multiplicity four of the eigenvalue zero at its end.  The trivial connection has the class four
instead. -/
theorem isSpectralFlow_coordinateConnection_diag :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (coordinateConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup) 0 := by
  refine ⟨-4, ?_, ?_⟩
  · simp only [smul_coordinateConnection]
    exact IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag
  · rw [eigenCount_zero_diag]
    decide

/-- **Zero and nothing else.** For `SU(2)` on the flat three-torus, a class modulo eight is the
spectral flow of the flat connection `diag(i, -i) dx₀` if and only if it is zero; in particular
four, the class of the spectral flow `-4` of the operators alone, is not. -/
theorem isSpectralFlow_coordinateConnection_diag_iff (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (coordinateConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup) i ↔ i = 0 :=
  ⟨fun h => h.unique isSpectralFlow_coordinateConnection_diag,
    fun h => h ▸ isSpectralFlow_coordinateConnection_diag⟩

/-- The diagonal matrix `diag(-i, i)` lies in the Lie algebra of `SU(2)`. -/
theorem neg_diag_mem_lieAlgebra_specialUnitaryGroup :
    (!![-Complex.I, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [lieAlgebra_specialUnitaryGroup_two]
  have h := SU2Rep.su2.neg_mem SU2Rep.diag_mem_su2
  have e : (!![-Complex.I, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) =
      -!![Complex.I, 0; 0, -Complex.I] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [e]
  exact h

/-- The element `u = [[0, 1], [-1, 0]]` of `SU(2)` conjugates `diag(i, -i)` to `diag(-i, i)`:
`u⁻¹ diag(i, -i) u = diag(-i, i)`. -/
theorem inv_rotJ_mul_diag_mul_rotJ :
    (SU2Rep.rotJ⁻¹).1 * (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
      SU2Rep.rotJ.1 = !![-Complex.I, 0; 0, Complex.I] := by
  rw [SU2Rep.coe_inv_rotJ, SU2Rep.coe_rotJ]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **A gauge transform on the torus.** The element `u = [[0, 1], [-1, 0]]` of `SU(2)`, as a
constant gauge transformation, carries the flat connection `diag(i, -i) dx₀` on the flat
three-torus to `u⁻¹ diag(i, -i) u dx₀ = diag(-i, i) dx₀`.  So a class modulo eight is the
spectral flow of the connection `diag(-i, i) dx₀` if and only if it is zero, as for
`diag(i, -i) dx₀`. -/
theorem isSpectralFlow_coordinateConnection_neg_diag_iff (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (coordinateConnection (!![-Complex.I, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        neg_diag_mem_lieAlgebra_specialUnitaryGroup) i ↔ i = 0 := by
  rw [← isSpectralFlow_coordinateConnection_diag_iff]
  refine IsSpectralFlow.iff_of_units_conj
    (Units.map (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype (toUnits SU2Rep.rotJ))
    SU2Rep.rotJ.2 (SU2Rep.rotJ⁻¹).2 (fun q w => ?_) i
  refine (coordinateConnection_apply _ _ q w).trans ?_
  rw [← inv_rotJ_mul_diag_mul_rotJ, ← smul_mul_assoc, ← mul_smul_comm]
  exact congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (SU2Rep.rotJ⁻¹).1 * X * SU2Rep.rotJ.1)
    (coordinateConnection_apply _ _ q w).symm

/-- On the flat three-torus `ℝ³ / ℤ³`, a closed oriented three-manifold, there is a flat
`SU(2)`-connection `A`, with form `w ↦ w₀ diag(i, -i)`, which is not the trivial connection, for
which the operators along the path `t ↦ t • A` have the spectral flow `-4`, the eigenvalue zero
of the operator of `A` has the multiplicity four, and the spectral flow modulo eight is zero,
the class of `-4 - 4`, and no other class. -/
theorem exists_isFlat_isSpectralFlow_flatTorus :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)),
        A q ![w] = w 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat ∧ A ≠ Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-4) ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 4 ∧
      ∀ i : ZMod 8, IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔ i = 0 := by
  refine ⟨coordinateConnection _ diag_mem_lieAlgebra_specialUnitaryGroup,
    fun q w => coordinateConnection_apply _ _ q w, isFlat_coordinateConnection _ _, fun h => ?_,
    ?_, eigenCount_zero_diag, isSpectralFlow_coordinateConnection_diag_iff⟩
  swap
  · simp only [smul_coordinateConnection]
    exact IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag
  have h1 := coordinateConnection_apply (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
    diag_mem_lieAlgebra_specialUnitaryGroup (FlatTorus.proj 0) (EuclideanSpace.single 0 1)
  rw [h] at h1
  have h2 : (0 : Matrix (Fin 2) (Fin 2) ℂ) =
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 •
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := h1
  have h3 := congrFun (congrFun h2 0) 0
  simp at h3
  exact Complex.I_ne_zero h3.symm

/-- **Two values on Mathlib's torus.** The torus `UnitAddTorus (Fin 3)`, the product of three
circles `ℝ / ℤ`, carries a structure of smooth three-manifold for which the quotient map
`ℝ³ → ℝ³ / ℤ³` is a local diffeomorphism, a Riemannian metric which is the inner product of `ℝ³`
on every tangent space, an orientation and a flat `SU(2)`-connection whose spectral flow modulo
eight is zero, while that of the trivial connection is four. -/
theorem exists_isSpectralFlow_unitAddTorus :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (UnitAddTorus (Fin 3)))
      (_ : IsManifold (𝓡 3) ∞ (UnitAddTorus (Fin 3)))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : UnitAddTorus (Fin 3) => TangentSpace (𝓡 3) x))
      (o : Manifold.Orientation (𝓡 3) (UnitAddTorus (Fin 3)))
      (A : Connection (𝓡 3) (UnitAddTorus (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
        (fun (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) => (x i : UnitAddCircle)) ∧
      (∀ (q : UnitAddTorus (Fin 3)) (v w : EuclideanSpace ℝ (Fin 3)),
        g.inner q v w = inner ℝ v w) ∧
      A.IsFlat ∧ IsSpectralFlow g o A 0 ∧
      IsSpectralFlow g o
        (Connection.trivial (𝓡 3) (UnitAddTorus (Fin 3)) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
        4 :=
  ⟨(inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)),
    (inferInstance : IsManifold (𝓡 3) ∞ (FlatTorus 3)), FlatTorus.metric 3,
    FlatTorus.orientation 3, coordinateConnection _ diag_mem_lieAlgebra_specialUnitaryGroup,
    FlatTorus.isLocalDiffeomorph_proj ∞, FlatTorus.metric_inner, isFlat_coordinateConnection _ _,
    isSpectralFlow_coordinateConnection_diag,
    isSpectralFlow_trivial_flatTorus_specialUnitaryGroup⟩

end SU2

/-! ### A gauge transform of the trivial connection on the torus -/

section Period

open Manifold

open scoped Matrix.Norms.L2Operator

/-- **The shift by `π`.** On the flat three-torus one linear equivalence of the pairs of forms
carries, for all real numbers `x` and `μ`, the eigenspace for `μ` of the operator of the
connection `x diag(i, -i) dx₀` onto that of the operator of `(x - π) diag(i, -i) dx₀`: the
conjugation by the function `diag(e^{2πi x₀}, 1)` on the torus. -/
theorem exists_eigenspace_diag_sub_pi :
    ∃ U : (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) ≃ₗ[ℝ]
      (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)),
      ∀ x μ : ℝ, SpectralFlow.eigenspace (oddSignatureOperator
        (coordinateConnection
          ((x - Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (x - Real.pi)))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ =
      (SpectralFlow.eigenspace (oddSignatureOperator
        (coordinateConnection (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup x))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ).map (U : _ →ₗ[ℝ] _) :=
  ⟨torusShiftEquiv, fun x μ => eigenspace_oddSignatureOperator_torusShift x μ
    (fun q v => by rw [coordinateConnection_apply, smul_smul, mul_comm])
    (fun q v => by rw [coordinateConnection_apply, smul_smul, mul_comm])⟩

/-- **The reflection.** On the flat three-torus one linear equivalence of the pairs of forms
carries, for all real numbers `x` and `μ`, the eigenspace for `μ` of the operator of the
connection `x diag(i, -i) dx₀` onto that of the operator of `-x diag(i, -i) dx₀`: the
conjugation by the element `[[0, 1], [-1, 0]]` of `SU(2)`. -/
theorem exists_eigenspace_diag_neg :
    ∃ U : (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) ≃ₗ[ℝ]
      (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
        ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)),
      ∀ x μ : ℝ, SpectralFlow.eigenspace (oddSignatureOperator
        (coordinateConnection (-x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (-x)))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ =
      (SpectralFlow.eigenspace (oddSignatureOperator
        (coordinateConnection (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup x))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ).map (U : _ →ₗ[ℝ] _) := by
  set u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    Units.map (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype (toUnits SU2Rep.rotJ)
  have hmem : ∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) * X * u ∈
        Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun X hX => by
    have h := units_conj_mem_span_lieAlgebra u⁻¹ (SU2Rep.rotJ⁻¹).2
      (by rw [inv_inv]; exact SU2Rep.rotJ.2) hX
    rwa [inv_inv] at h
  have hmem' : ∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (u : Matrix (Fin 2) (Fin 2) ℂ) * X * ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℂ) ∈
        Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun X hX =>
    units_conj_mem_span_lieAlgebra u SU2Rep.rotJ.2 (SU2Rep.rotJ⁻¹).2 hX
  have hc : ∀ x : ℝ, Conjugates
      (fun _ : FlatTorus 3 => ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ : FlatTorus 3 => (u : Matrix (Fin 2) (Fin 2) ℂ))
      (coordinateConnection (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup x))
      (coordinateConnection (-x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (-x))) := fun x =>
    conjugates_const u.inv_mul u.mul_inv hmem fun q v => by
      have e : (!![-Complex.I, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) =
          -!![Complex.I, 0; 0, -Complex.I] := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp
      have h1 : ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * u =
          -!![Complex.I, 0; 0, -Complex.I] := inv_rotJ_mul_diag_mul_rotJ.trans e
      refine (coordinateConnection_apply _ _ q v).trans (Eq.trans ?_
        (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ =>
          ((u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) * X * u)
          (coordinateConnection_apply _ _ q v)).symm)
      rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h1, neg_smul, smul_neg,
        smul_neg, smul_neg]
  exact ⟨(conjFormEquiv _ _ (fun _ => u.inv_mul) (fun _ => u.mul_inv) 1).prodCongr
      (conjFormEquiv _ _ (fun _ => u.inv_mul) (fun _ => u.mul_inv) 3),
    fun x μ => (hc x).eigenspace_oddSignatureOperator ((hc x).symm fun _ => hmem') _ _ μ⟩

/-- **The kernel along the path.** For `0 < |x| ≤ π / 2`, the eigenvalue zero of the operator
of the connection `x diag(i, -i) dx₀` on the flat three-torus has the multiplicity four, as for
`x = 1`. -/
theorem eigenCount_zero_smul_diag {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ Real.pi / 2) :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup x))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 4 := by
  have hinj : Function.Injective (constantPair ∘ₗ kernelCoefficients) :=
    (constantPair_injective (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp kernelCoefficients_injective
  have h1 : SpectralFlow.eigenspace (oddSignatureOperator
      (coordinateConnection (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup x))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 =
      SpectralFlow.eigenspace (oddSignatureOperator
        (coordinateConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
            Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 := by
    rw [eigenspace_diag_eq_map hx (by simp),
      eigenspace_diag_eq_map (t := 1) (by rw [abs_one]; exact Real.one_le_pi_div_two) (by simp),
      SpectralFlow.eigenspace_toPMap, SpectralFlow.eigenspace_toPMap,
      eigenspace_smul_zero su2Symbol hx0, one_smul]
  rw [eigenCount_singleton, h1, eigenspace_zero_diag_one,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_self]
  simp

/-- For `1 ≤ |x| ≤ π / 2`, the operator of the connection `x diag(i, -i) dx₀` on the flat
three-torus has four eigenvalues in `[0, 1]`, counted with multiplicity: four times `0`.  In
the window `[-3, 3]` its eigenvalues are `0` and `± 2 x`. -/
theorem eigenCount_Icc_zero_one_smul_diag {x : ℝ} (hx1 : 1 ≤ |x|) (hx : |x| ≤ Real.pi / 2) :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup x))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 1) = 4 := by
  have hx0 : x ≠ 0 := fun h => by
    rw [h, abs_zero] at hx1
    linarith
  have h4 := eigenCount_zero_smul_diag hx0 hx
  unfold SpectralFlow.eigenCount at h4 ⊢
  rw [SpectralFlow.spectralSubspace_eq_of_subset _ (s := {0}) (s' := Set.Icc 0 1)
    (by simp) fun μ hμ hμ0 => by
      have hμ1 : |μ| ≤ 1 := abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩
      rw [eigenspace_diag_eq_map hx (hμ1.trans (by norm_num)), SpectralFlow.eigenspace_toPMap,
        eigenspace_smul_eq_bot_of_cube su2Symbol su2Symbol_cube hx1 (by simpa using hμ0) hμ1,
        Submodule.map_bot]]
  exact h4

/-- **Nothing flows away from the trivial connection.** If `c` is continuous on `[σ, τ]` with
`1 ≤ |c t| ≤ π / 2` there, the operators of the connections `c t diag(i, -i) dx₀` on the flat
three-torus have the spectral flow zero over `[σ, τ]`: one is a gap level, and in the window
`[-1, 1]` their only eigenvalue is `0`, with the multiplicity four. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le {c : ℝ → ℝ} {σ τ : ℝ}
    (hστ : σ ≤ τ) (hc : ContinuousOn c (Set.Icc σ τ))
    (hb : ∀ t ∈ Set.Icc σ τ, 1 ≤ |c t| ∧ |c t| ≤ Real.pi / 2) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (c t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) σ τ 0 := by
  have hgap : SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (c t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) σ τ 1 :=
    (isGapLevel_smul_of_cube_of_one_le su2Symbol su2Symbol_cube hc
        fun t ht => (hb t ht).1).of_eigenspace_eq_map
      (constantPair ∘ₗ su2Coefficients.subtype)
      (constantPair_injective.comp Subtype.val_injective)
      fun t ht μ hμ => eigenspace_diag_eq_map (hb t ht).2
        (abs_le.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)
  have hflow := SpectralFlow.IsGapLevel.isSpectralFlow hστ hgap
  rw [eigenCount_Icc_zero_one_smul_diag (hb τ ⟨hστ, le_rfl⟩).1 (hb τ ⟨hστ, le_rfl⟩).2,
    eigenCount_Icc_zero_one_smul_diag (hb σ ⟨le_rfl, hστ⟩).1 (hb σ ⟨le_rfl, hστ⟩).2,
    sub_self] at hflow
  exact hflow

/-- The operator of the connection `-diag(i, -i) dx₀` on the flat three-torus has eight
eigenvalues in `[0, 3]`, counted with multiplicity, as that of `diag(i, -i) dx₀`. -/
theorem eigenCount_diag_neg_one :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection ((-1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (-1)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (Set.Icc 0 3) = 8 := by
  obtain ⟨U, hU⟩ := exists_eigenspace_diag_neg
  exact (SpectralFlow.eigenCount_eq_of_eigenspace_eq_map U (hU 1) _).trans eigenCount_diag_one

/-- Along every path `t ↦ c t diag(i, -i) dx₀` on the flat three-torus, the operators have
the same spectral flows as along the path `t ↦ (c t - π) diag(i, -i) dx₀`. -/
theorem isSpectralFlow_diag_sub_pi_iff {c : ℝ → ℝ} {α β : ℝ} {n : ℤ} :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((c t - Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t - Real.pi)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) α β n ↔
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection (c t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) α β n := by
  obtain ⟨U, hU⟩ := exists_eigenspace_diag_sub_pi
  exact SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map U fun t μ => hU (c t) μ

/-- **The kernel at the half period and at the period.** The eigenvalue zero of the operators
of the connections `π diag(i, -i) dx₀` and `2π diag(i, -i) dx₀` on the flat three-torus has the
multiplicity twelve, as for the trivial connection. -/
theorem eigenCount_zero_pi_diag :
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection
        (Real.pi • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup Real.pi))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 ∧
    SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection
        ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 := by
  have h0 : SpectralFlow.eigenCount (oddSignatureOperator
      (coordinateConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 := by
    rw [eigenCount_singleton, coordinateConnection_zero_smul _
      diag_mem_lieAlgebra_specialUnitaryGroup, finrank_eigenspace_zero_flatTorus,
      span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2]
  obtain ⟨U, hU⟩ := exists_eigenspace_diag_sub_pi
  have h1 := SpectralFlow.eigenCount_eq_of_eigenspace_eq_map U (hU Real.pi) {0}
  simp only [sub_self] at h1
  have h2 := SpectralFlow.eigenCount_eq_of_eigenspace_eq_map U (hU (2 * Real.pi)) {0}
  have e : 2 * Real.pi - Real.pi = Real.pi := by ring
  simp only [e] at h2
  exact ⟨h1.symm.trans h0, h2.symm.trans (h1.symm.trans h0)⟩

/-- **The integers along the path to `2π diag(i, -i) dx₀`.** For `SU(2)` on the flat
three-torus, the operators of the connections `2π t diag(i, -i) dx₀` have the spectral flow `-4`
over `[0, 1/4]`, zero over `[1/4, 3/4]` and `4` over `[3/4, 1]`.  The interval is cut into
seven pieces: on the pieces around `t = 0`, `1/2` and `1` three is a gap level, and the numbers
of eigenvalues in `[0, 3]` at their ends are `12` and `8`, `8` and `8`, `8` and `12`; on the
four pieces in between one is a gap level, with four eigenvalues in `[0, 1]` at every point.
The pieces beyond `t = 1/4` are carried back to `|x| ≤ π / 2` by the shift by `π`. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_two_pi_diag :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 (1 / 4) (-4) ∧
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 / 4) (3 / 4) 0 ∧
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (3 / 4) 1 4 := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε * (2 * Real.pi) = 1 := ⟨1 / (2 * Real.pi), by field_simp⟩
  have hε0 : 0 < ε := by nlinarith
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  have hc0 : Continuous fun t : ℝ => t * (2 * Real.pi) := continuous_id.mul continuous_const
  have hc1 : Continuous fun t : ℝ => t * (2 * Real.pi) - Real.pi := hc0.sub continuous_const
  have hc2 : Continuous fun t : ℝ => t * (2 * Real.pi) - Real.pi - Real.pi :=
    hc1.sub continuous_const
  -- the seven pieces
  have p1 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 ε (-4) := by
    have hflow := SpectralFlow.IsGapLevel.isSpectralFlow hε0.le
      (isGapLevel_diag (c := fun t => t * (2 * Real.pi)) hc0.continuousOn fun t ht =>
        abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    simp only [hε, zero_mul, eigenCount_diag_one, eigenCount_diag_zero] at hflow
    convert hflow using 1
    norm_num
  have p2 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) ε (1 / 4) 0 :=
    IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le
      (c := fun t => t * (2 * Real.pi)) hε4 hc0.continuousOn fun t ht =>
        ⟨le_abs.mpr (Or.inl (by nlinarith [ht.1])),
          abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
  have p3 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 / 4) (1 / 2 - ε) 0 :=
    (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi))).mp
      (IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le
        (c := fun t => t * (2 * Real.pi) - Real.pi) (by linarith) hc1.continuousOn fun t ht =>
          ⟨le_abs.mpr (Or.inr (by nlinarith [ht.2])),
            abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩)
  have p4 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 / 2 - ε) (1 / 2 + ε) 0 := by
    have hflow := SpectralFlow.IsGapLevel.isSpectralFlow (by linarith : 1 / 2 - ε ≤ 1 / 2 + ε)
      (isGapLevel_diag (c := fun t => t * (2 * Real.pi) - Real.pi) hc1.continuousOn fun t ht =>
        abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    have e1 : (1 / 2 + ε) * (2 * Real.pi) - Real.pi = 1 := by linear_combination hε
    have e2 : (1 / 2 - ε) * (2 * Real.pi) - Real.pi = -1 := by linear_combination -hε
    simp only [e1, e2, eigenCount_diag_one, eigenCount_diag_neg_one, sub_self] at hflow
    exact (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi))).mp hflow
  have p5 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 / 2 + ε) (3 / 4) 0 :=
    (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi))).mp
      (IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le
        (c := fun t => t * (2 * Real.pi) - Real.pi) (by linarith) hc1.continuousOn fun t ht =>
          ⟨le_abs.mpr (Or.inl (by nlinarith [ht.1])),
            abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩)
  have p6 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (3 / 4) (1 - ε) 0 :=
    (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi))).mp
      ((isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi) - Real.pi)).mp
        (IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le
          (c := fun t => t * (2 * Real.pi) - Real.pi - Real.pi) (by linarith) hc2.continuousOn
          fun t ht => ⟨le_abs.mpr (Or.inr (by nlinarith [ht.2])),
            abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩))
  have p7 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 - ε) 1 4 := by
    have hflow := SpectralFlow.IsGapLevel.isSpectralFlow (by linarith : 1 - ε ≤ 1)
      (isGapLevel_diag (c := fun t => t * (2 * Real.pi) - Real.pi - Real.pi) hc2.continuousOn
        fun t ht => abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    have e1 : (1 : ℝ) * (2 * Real.pi) - Real.pi - Real.pi = 0 := by ring
    have e2 : (1 - ε) * (2 * Real.pi) - Real.pi - Real.pi = -1 := by linear_combination -hε
    simp only [e1, e2, eigenCount_diag_zero, eigenCount_diag_neg_one] at hflow
    have h4 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
        (coordinateConnection ((t * (2 * Real.pi) - Real.pi - Real.pi) •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup
            (t * (2 * Real.pi) - Real.pi - Real.pi)))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 - ε) 1 4 := by
      convert hflow using 1
      norm_num
    exact (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi))).mp
      ((isSpectralFlow_diag_sub_pi_iff (c := fun t => t * (2 * Real.pi) - Real.pi)).mp h4)
  refine ⟨?_, ?_, ?_⟩
  · have h := p1.append p2
    rwa [add_zero] at h
  · have h := (p3.append p4).append p5
    rwa [add_zero, add_zero] at h
  · have h := p6.append p7
    rwa [zero_add] at h

/-- **A gauge transform of the trivial connection.** On the flat three-torus the
`SU(2)`-connection `2π diag(i, -i) dx₀` is gauge equivalent to the trivial connection
(`GaugeEquivalenceSanity.exists_gaugeEquivalent_trivial_flatTorus`, through the gauge
transformation `cos (2π x₀) + sin (2π x₀) diag(i, -i)`). -/
theorem gaugeEquivalent_trivial_coordinateConnection_two_pi_diag :
    GaugeEquivalent
      (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (coordinateConnection
        ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi))) := by
  obtain ⟨A, hA, h⟩ := GaugeEquivalenceSanity.exists_gaugeEquivalent_trivial_flatTorus
  have e : A = coordinateConnection
      ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi)) :=
    Connection.ext_apply fun q w => (hA q w).trans
      ((coordinateConnection_apply _ _ q w).trans (by rw [smul_smul, mul_comm])).symm
  exact e ▸ h

/-- **Four and nothing else.** For `SU(2)` on the flat three-torus, a class modulo eight is the
spectral flow of the connection `2π diag(i, -i) dx₀` if and only if it is four, the class of
`0 - 12`: the operators along its path have the spectral flow `-4 + 0 + 4 = 0`, and the
eigenvalue zero of its operator has the multiplicity twelve.  This is the class of the trivial
connection, to which it is gauge equivalent. -/
theorem isSpectralFlow_coordinateConnection_two_pi_diag_iff (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (coordinateConnection
        ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi))) i ↔
      i = 4 := by
  have hfam : (fun t : ℝ => oddSignatureOperator (t • coordinateConnection
      ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) =
      fun t : ℝ => oddSignatureOperator
        (coordinateConnection
          ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
        (FlatTorus.metric 3) (FlatTorus.orientation 3) := by
    funext t
    rw [smul_coordinateConnection]
    exact congrArg
      (fun A => oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3))
      (coordinateConnection_congr (smul_smul t (2 * Real.pi) _) _ _)
  obtain ⟨h1, h2, h3⟩ := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_two_pi_diag
  have h : IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (coordinateConnection
        ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi))) 4 := by
    refine ⟨-4 + 0 + 4, ?_, ?_⟩
    · rw [hfam]
      exact (h1.append h2).append h3
    · rw [eigenCount_zero_pi_diag.2]
      decide
  exact ⟨fun hi => hi.unique h, fun hi => hi ▸ h⟩

/-- **Gauge equivalent connections with the same class.** On the flat three-torus there is an
`SU(2)`-connection `A`, with form `w ↦ 2π w₀ diag(i, -i)`, which is gauge equivalent to the
trivial connection and has the same spectral flow modulo eight, four and no other class,
although the paths of the two connections differ: along the path `t ↦ t • A` the operators
have the spectral flow zero, the sum of the three integers of
`IsSpectralFlow.oddSignatureOperator_isSpectralFlow_two_pi_diag`, and the eigenvalue zero of
the operator of `A` has the multiplicity twelve. -/
theorem exists_gaugeEquivalent_isSpectralFlow_flatTorus :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)), A q ![w] =
        (2 * Real.pi * w 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      GaugeEquivalent
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) A ∧
      IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) 4 ∧
      (∀ i : ZMod 8, IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔ i = 4) ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 0 ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 := by
  have hfam : (fun t : ℝ => oddSignatureOperator (t • coordinateConnection
      ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) =
      fun t : ℝ => oddSignatureOperator
        (coordinateConnection
          ((t * (2 * Real.pi)) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * (2 * Real.pi))))
        (FlatTorus.metric 3) (FlatTorus.orientation 3) := by
    funext t
    rw [smul_coordinateConnection]
    exact congrArg
      (fun A => oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3))
      (coordinateConnection_congr (smul_smul t (2 * Real.pi) _) _ _)
  obtain ⟨h1, h2, h3⟩ := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_two_pi_diag
  refine ⟨coordinateConnection _
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi)),
    fun q w => (coordinateConnection_apply _ _ q w).trans (by rw [smul_smul, mul_comm]),
    gaugeEquivalent_trivial_coordinateConnection_two_pi_diag,
    isSpectralFlow_trivial_flatTorus_specialUnitaryGroup,
    isSpectralFlow_coordinateConnection_two_pi_diag_iff, ?_, eigenCount_zero_pi_diag.2⟩
  rw [hfam]
  convert (h1.append h2).append h3 using 1
  norm_num

/-- **The integers up to the half period.** Let `s` be positive and `τ s = π / 2`. For `SU(2)` on
the flat three-torus, the operators of the connections `t s diag(i, -i) dx₀` have the spectral flow
`-4` over `[0, τ]` and `4` over `[τ, 2 τ]`: the eigenvalues which leave zero at the trivial
connection come back to zero at `π diag(i, -i) dx₀`. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_mul {s τ : ℝ} (hs : 0 < s)
    (hτ : τ * s = Real.pi / 2) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 τ (-4) ∧
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) τ (2 * τ) 4 := by
  have hπ3 := Real.pi_gt_three
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε * s = 1 := ⟨1 / s, by field_simp⟩
  have hle : ∀ {x y : ℝ}, x * s ≤ y * s → x ≤ y := fun h => le_of_mul_le_mul_right h hs
  have hmul : ∀ {x y : ℝ}, x ≤ y → x * s ≤ y * s := fun h => mul_le_mul_of_nonneg_right h hs.le
  have hε0 : 0 ≤ ε := hle (by linarith)
  have hετ : ε ≤ τ := hle (by linarith)
  have hc0 : Continuous fun t : ℝ => t * s := continuous_id.mul continuous_const
  have hc1 : Continuous fun t : ℝ => t * s - Real.pi := hc0.sub continuous_const
  have p1 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 ε (-4) := by
    have hflow := SpectralFlow.IsGapLevel.isSpectralFlow hε0
      (isGapLevel_diag (c := fun t => t * s) hc0.continuousOn fun t ht =>
        abs_le.mpr ⟨by linarith [hmul ht.1], by linarith [hmul ht.2]⟩)
    simp only [hε, zero_mul, eigenCount_diag_one, eigenCount_diag_zero] at hflow
    convert hflow using 1
    norm_num
  have p2 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) ε τ 0 :=
    IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le
      (c := fun t => t * s) hετ hc0.continuousOn fun t ht =>
        ⟨le_abs.mpr (Or.inl (by linarith [hmul ht.1])),
          abs_le.mpr ⟨by linarith [hmul ht.1], by linarith [hmul ht.2]⟩⟩
  have p3 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) τ (2 * τ - ε) 0 :=
    (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * s)).mp
      (IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_of_one_le
        (c := fun t => t * s - Real.pi) (by linarith) hc1.continuousOn fun t ht =>
          ⟨le_abs.mpr (Or.inr (by linarith [hmul ht.2])),
            abs_le.mpr ⟨by linarith [hmul ht.1], by linarith [hmul ht.2]⟩⟩)
  have p4 : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) (2 * τ - ε) (2 * τ) 4 := by
    have hflow := SpectralFlow.IsGapLevel.isSpectralFlow (by linarith : 2 * τ - ε ≤ 2 * τ)
      (isGapLevel_diag (c := fun t => t * s - Real.pi) hc1.continuousOn fun t ht =>
        abs_le.mpr ⟨by linarith [hmul ht.1], by linarith [hmul ht.2]⟩)
    have e1 : 2 * τ * s - Real.pi = 0 := by linear_combination 2 * hτ
    have e2 : (2 * τ - ε) * s - Real.pi = -1 := by linear_combination 2 * hτ - hε
    simp only [e1, e2, eigenCount_diag_zero, eigenCount_diag_neg_one] at hflow
    refine (isSpectralFlow_diag_sub_pi_iff (c := fun t => t * s)).mp ?_
    convert hflow using 1
    norm_num
  have h1 := p1.append p2
  have h2 := p3.append p4
  rw [add_zero] at h1
  rw [zero_add] at h2
  exact ⟨h1, h2⟩

/-- The operators along the path `t ↦ t • A` of the connection `s diag(i, -i) dx₀` on the flat
three-torus are those of the connections `t s diag(i, -i) dx₀`. -/
theorem oddSignatureOperator_smul_diag (s : ℝ) :
    (fun t : ℝ => oddSignatureOperator (t • coordinateConnection
      (s • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup s))
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) =
    fun t : ℝ => oddSignatureOperator
      (coordinateConnection
        ((t * s) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (t * s)))
      (FlatTorus.metric 3) (FlatTorus.orientation 3) := by
  funext t
  rw [smul_coordinateConnection]
  exact congrArg
    (fun A => oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3))
    (coordinateConnection_congr (smul_smul t s _) _ _)

/-- **The flow does not stop halfway.** On the flat three-torus there is a flat `SU(2)`-connection
`A`, with form `w ↦ π w₀ diag(i, -i)`, for which the operators along the path `t ↦ t • A` have the
spectral flow `-4` up to `t = 1/2` and `4` from there on, the eigenvalue zero of the operator of
`A` has the multiplicity twelve, and the spectral flow modulo eight is four, the class of `0 - 12`,
and no other class: not zero, the class of `-4 - 12`, which the first half of the path gives. -/
theorem exists_isFlat_isSpectralFlow_four_of_halves :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)), A q ![w] =
        (Real.pi * w 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 (1 / 2) (-4) ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) (1 / 2) 1 4 ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 ∧
      ∀ i : ZMod 8, IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔ i = 4 := by
  obtain ⟨h1, h2⟩ := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_mul
    (s := Real.pi) (τ := 1 / 2) Real.pi_pos (by ring)
  have e : (2 * (1 / 2) : ℝ) = 1 := by norm_num
  rw [e] at h2
  refine ⟨coordinateConnection _
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup Real.pi),
    fun q w => (coordinateConnection_apply _ _ q w).trans (by rw [smul_smul, mul_comm]),
    isFlat_coordinateConnection _ _, ?_⟩
  rw [← oddSignatureOperator_smul_diag] at h1 h2
  refine ⟨h1, h2, eigenCount_zero_pi_diag.1, fun i => ?_⟩
  rw [isSpectralFlow_iff_of_isSpectralFlow (h1.append h2), eigenCount_zero_pi_diag.1]
  have h8 : ((-4 + 4 : ℤ) : ZMod 8) - ((12 : ℕ) : ZMod 8) = 4 := by decide
  rw [h8]

/-- **The flow does not go past the connection.** On the flat three-torus there is a flat
`SU(2)`-connection `A`, with form `w ↦ (π / 2) w₀ diag(i, -i)`, for which the operators of the
connections `t • A` have the spectral flow `-4` over `[0, 1]` and `4` over `[1, 2]`, the eigenvalue
zero of the operator of `A` has the multiplicity four, and the spectral flow modulo eight is zero,
the class of `-4 - 4`, and no other class: not four, the class of `0 - 4`, which the path from the
trivial connection to `2 • A` gives. -/
theorem exists_isFlat_isSpectralFlow_zero_of_halves :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (w : EuclideanSpace ℝ (Fin 3)), A q ![w] =
        (Real.pi / 2 * w 0) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-4) ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 1 2 4 ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 4 ∧
      ∀ i : ZMod 8, IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔ i = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_diag_mul
    (s := Real.pi / 2) (τ := 1) (by positivity) (one_mul _)
  have h4 := eigenCount_zero_smul_diag (x := Real.pi / 2) (by positivity)
    (abs_of_pos (by positivity)).le
  rw [mul_one] at h2
  rw [← oddSignatureOperator_smul_diag] at h1 h2
  refine ⟨coordinateConnection _
      (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (Real.pi / 2)),
    fun q w => (coordinateConnection_apply _ _ q w).trans (by rw [smul_smul, mul_comm]),
    isFlat_coordinateConnection _ _, h1, h2, h4, fun i => ?_⟩
  rw [isSpectralFlow_iff_of_isSpectralFlow h1, h4]
  have h8 : ((-4 : ℤ) : ZMod 8) - ((4 : ℕ) : ZMod 8) = 0 := by decide
  rw [h8]

end Period

/-- For an abelian group on the flat three-torus, inside a commutative algebra of finite
dimension, the spectral flow modulo eight of every connection is that of the trivial connection,
the class of minus four times the dimension of the Lie algebra, and nothing else: the operators
along the path are those of the trivial connection. -/
theorem isSpectralFlow_flatTorus_iff_of_commutative {𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
    (A : Connection (𝓡 3) (FlatTorus 3) G) (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔
      i = -((4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) : ℕ) : ZMod 8) := by
  have hop : oddSignatureOperator A (FlatTorus.metric 3) (FlatTorus.orientation 3) =
      oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3) :=
    IsSpectralFlow.oddSignatureOperator_eq_of_commutative _ _
  have hcount : SpectralFlow.eigenCount (oddSignatureOperator A
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} =
      4 * finrank ℝ (Submodule.span ℝ (lieAlgebra G)) := by
    rw [hop, eigenCount_singleton, finrank_eigenspace_zero_flatTorus]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h.eq_neg_eigenCount_of_commutative, hcount]
  · obtain ⟨n, hn, h0⟩ := isSpectralFlow_trivial_flatTorus G
    have hconst : (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) =
        fun t : ℝ => oddSignatureOperator (t • Connection.trivial (𝓡 3) (FlatTorus 3) G)
          (FlatTorus.metric 3) (FlatTorus.orientation 3) :=
      funext fun t => IsSpectralFlow.oddSignatureOperator_eq_of_commutative _ _
    refine ⟨n, hconst ▸ hn, ?_⟩
    rw [hop]
    exact h0.trans h.symm

end FlatTorus

/-! ### The half-turn manifold -/

section HalfTurn

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On the half-turn manifold the domain of the operator consists of all pairs of a smooth
one-form and a smooth three-form with values in the Lie algebra. -/
theorem Connection.mem_domain_oddSignatureOperator_halfTurn
    {A : Connection (𝓡 3) HalfTurn G}
    {p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A HalfTurn.metric HalfTurn.orientation).domain ↔
      p.1 ∈ lieAlgebraForms (𝓡 3) HalfTurn G 1 ∧ p.2 ∈ lieAlgebraForms (𝓡 3) HalfTurn G 3 := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3⟩,
      ⟨Manifold.IsSmoothForm.hodgeStar_halfTurn h1.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h1.2 x) v⟩,
      ⟨Manifold.IsSmoothForm.hodgeStar_halfTurn h3.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h3.2 x) v⟩⟩

/-- A form on the half-turn manifold is a smooth form with values in the Lie algebra if and only
if its pull-back to the three-torus is. -/
theorem toTorus_mem_lieAlgebraForms_iff {k : ℕ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] 𝔸} :
    HalfTurn.toTorus η ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G k ↔
      η ∈ lieAlgebraForms (𝓡 3) HalfTurn G k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(HalfTurn.isSmoothForm_toTorus_iff η).mp h1, fun Q w => ?_⟩
    obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
    have h3 := HalfTurn.apply_eq_pullback_apply η z w
    rw [← HalfTurn.toTorus_apply_proj] at h3
    rw [h3]
    exact h2 _ _
  · rintro ⟨h1, h2⟩
    exact ⟨(HalfTurn.isSmoothForm_toTorus_iff η).mpr h1, fun q v => h2 _ _⟩

/-- The pull-back to the three-torus of a connection on the half-turn manifold. -/
noncomputable def halfTurnToTorus (A : Connection (𝓡 3) HalfTurn G) :
    Connection (𝓡 3) (FlatTorus 3) G where
  toFun := HalfTurn.toTorus A.toFun
  smooth' := (HalfTurn.isSmoothForm_toTorus_iff _).mpr A.smooth'
  mem_lieAlgebra' := fun _ _ => A.mem_lieAlgebra' _ _

/-- The covariant exterior derivative commutes with the pull-back from the half-turn manifold to
the three-torus. -/
theorem toTorus_covariantExtDeriv (A : Connection (𝓡 3) HalfTurn G) {k : ℕ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) :
    HalfTurn.toTorus (A.covariantExtDeriv η) =
      (halfTurnToTorus A).covariantExtDeriv (HalfTurn.toTorus η) := by
  change HalfTurn.toTorus (Manifold.extDeriv (𝓡 3) η +
    Manifold.wedgeOne (𝓡 3) (commutator 𝔸) A.toFun η) = _
  rw [HalfTurn.toTorus_add, HalfTurn.toTorus_extDeriv hη]
  have hw : HalfTurn.toTorus (Manifold.wedgeOne (𝓡 3) (commutator 𝔸) A.toFun η) =
      Manifold.wedgeOne (𝓡 3) (commutator 𝔸) (HalfTurn.toTorus A.toFun) (HalfTurn.toTorus η) := by
    funext q
    exact congrFun (Manifold.pullback_wedgeOne HalfTurn.proj (commutator 𝔸) A.toFun η)
      (FlatTorus.lift q)
  rw [hw]
  rfl

/-- The pull-back to the three-torus of a pair of a one-form and a three-form on the half-turn
manifold, as a linear map. -/
noncomputable def toTorusPair :
    (((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)) →ₗ[ℝ]
    (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)) where
  toFun p := (HalfTurn.toTorus p.1, HalfTurn.toTorus p.2)
  map_add' _ _ := Prod.ext (HalfTurn.toTorus_add _ _) (HalfTurn.toTorus_add _ _)
  map_smul' _ _ := Prod.ext (HalfTurn.toTorus_smul _ _) (HalfTurn.toTorus_smul _ _)

/-- The components of the pull-back of a pair. -/
theorem toTorusPair_apply
    (p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)) :
    toTorusPair p = (HalfTurn.toTorus p.1, HalfTurn.toTorus p.2) :=
  rfl

/-- A pair of forms on the half-turn manifold is determined by its pull-back to the torus. -/
theorem toTorusPair_injective : Function.Injective (toTorusPair (𝔸 := 𝔸)) := by
  intro p p' h
  exact Prod.ext (HalfTurn.toTorus_injective (congrArg Prod.fst h))
    (HalfTurn.toTorus_injective (congrArg Prod.snd h))

/-- A pair of forms on the half-turn manifold lies in the domain of the operator of a connection
if and only if its pull-back to the torus lies in the domain of the operator of the pulled-back
connection. -/
theorem toTorusPair_mem_domain_iff {A : Connection (𝓡 3) HalfTurn G}
    {p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    toTorusPair p ∈ (oddSignatureOperator (halfTurnToTorus A) (FlatTorus.metric 3)
        (FlatTorus.orientation 3)).domain ↔
      p ∈ (oddSignatureOperator A HalfTurn.metric HalfTurn.orientation).domain := by
  rw [Connection.mem_domain_oddSignatureOperator_flatTorus,
    Connection.mem_domain_oddSignatureOperator_halfTurn, toTorusPair_apply,
    toTorus_mem_lieAlgebraForms_iff, toTorus_mem_lieAlgebraForms_iff]

/-- **The operator on the half-turn manifold and on the torus.** The operator of a connection on
the half-turn manifold commutes with the pull-back to the three-torus: the pull-back of its
value on `(a, b)` is the value on the pull-back of `(a, b)` of the operator of the pulled-back
connection on the flat three-torus. -/
theorem toTorusPair_oddSignatureOperator (A : Connection (𝓡 3) HalfTurn G)
    (p : (oddSignatureOperator A HalfTurn.metric HalfTurn.orientation).domain) :
    toTorusPair (oddSignatureOperator A HalfTurn.metric HalfTurn.orientation p) =
      oddSignatureOperator (halfTurnToTorus A) (FlatTorus.metric 3) (FlatTorus.orientation 3)
        ⟨toTorusPair p.1, toTorusPair_mem_domain_iff.mpr p.2⟩ := by
  have ha : Manifold.IsSmoothForm (𝓡 3) p.1.1 := p.2.1.1.1
  have hb : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar HalfTurn.metric HalfTurn.orientation 0 p.1.2) := p.2.2.2.1
  have ha2 : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar HalfTurn.metric HalfTurn.orientation 2 p.1.1) := p.2.2.1.1
  rw [IsSpectralFlow.oddSignatureOperator_apply, IsSpectralFlow.oddSignatureOperator_apply,
    toTorusPair_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [HalfTurn.toTorus_sub, Manifold.HalfTurn.toTorus_hodgeStar,
      toTorus_covariantExtDeriv A ha, toTorus_covariantExtDeriv A hb,
      Manifold.HalfTurn.toTorus_hodgeStar]
    rfl
  · dsimp only
    rw [toTorus_covariantExtDeriv A ha2, Manifold.HalfTurn.toTorus_hodgeStar]
    rfl

/-- **Eigenvectors on the half-turn manifold.** A pair of forms on the half-turn manifold is an
eigenvector for `μ` of the operator of a connection if and only if its pull-back to the
three-torus is an eigenvector for `μ` of the operator of the pulled-back connection. -/
theorem mem_eigenspace_halfTurn_iff (A : Connection (𝓡 3) HalfTurn G) {μ : ℝ}
    {p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ SpectralFlow.eigenspace (oddSignatureOperator A HalfTurn.metric HalfTurn.orientation) μ ↔
      toTorusPair p ∈ SpectralFlow.eigenspace (oddSignatureOperator (halfTurnToTorus A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ := by
  rw [SpectralFlow.mem_eigenspace, SpectralFlow.mem_eigenspace]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨toTorusPair_mem_domain_iff.mpr hp, ?_⟩
    rw [← toTorusPair_oddSignatureOperator A ⟨p, hp⟩, h, map_smul]
  · rintro ⟨hp, h⟩
    have hp' := toTorusPair_mem_domain_iff.mp hp
    refine ⟨hp', toTorusPair_injective ?_⟩
    rw [toTorusPair_oddSignatureOperator A ⟨p, hp'⟩, map_smul]
    exact h

/-- The one-form `c dx₀` on the half-turn manifold, with a constant coefficient `c` in the
algebra: at every point it takes a tangent vector `w` to `w₀ • c`.  It is well defined because
the rotation by a half turn about the first axis does not change the first coordinate. -/
noncomputable def halfTurnOneForm (c : 𝔸) :
    (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸 := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸 (0 : Fin 1)
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight c)

/-- The one-form `c dx₀` takes a tangent vector `w` to `w₀ • c`. -/
theorem halfTurnOneForm_apply (c : 𝔸) (Q : HalfTurn) (w : EuclideanSpace ℝ (Fin 3)) :
    halfTurnOneForm c Q ![w] = w 0 • c :=
  rfl

/-- The three-form `e dx₀ ∧ dx₁ ∧ dx₂` on the half-turn manifold, with the constant coefficient
`e` in the algebra: the Hodge star of the constant function `e`. -/
noncomputable def halfTurnThreeForm (e : 𝔸) :
    (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸 :=
  Manifold.hodgeStar HalfTurn.metric HalfTurn.orientation 3
    (fun _ : HalfTurn =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e)

/-- The coefficient of the three-form `e dx₀ ∧ dx₁ ∧ dx₂` is `e`. -/
theorem halfTurnThreeForm_apply (e : 𝔸) (Q : HalfTurn) :
    halfTurnThreeForm e Q
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = e :=
  Manifold.hodgeStar_zero_form_euclidean
    (fun _ : EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e) 0

/-- The pull-back to the torus of the one-form `c dx₀` on the half-turn manifold is the one-form
`c dx₀` of the torus. -/
theorem toTorus_halfTurnOneForm (c : 𝔸) :
    HalfTurn.toTorus (halfTurnOneForm c) = constantOneForm (Pi.single 0 c) := by
  funext q
  refine ContinuousAlternatingMap.ext_one_form
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
  rw [Manifold.euclidean_three_basis]
  refine Eq.trans ?_ (constantOneForm_apply (Pi.single 0 c) q i).symm
  have h1 : HalfTurn.toTorus (halfTurnOneForm c) q ![EuclideanSpace.single i 1] =
      EuclideanSpace.proj (0 : Fin 3) (mfderiv (𝓡 3) (𝓡 3) HalfTurn.proj (FlatTorus.lift q)
        (EuclideanSpace.single i 1)) • c :=
    rfl
  have h2 : EuclideanSpace.proj (0 : Fin 3) (mfderiv (𝓡 3) (𝓡 3) HalfTurn.proj (FlatTorus.lift q)
      (EuclideanSpace.single i 1)) = (EuclideanSpace.single i (1 : ℝ)) 0 :=
    (HalfTurn.isDeckLinear_mfderiv_proj (FlatTorus.lift q)).apply_zero _
  refine h1.trans ?_
  rw [h2]
  fin_cases i <;> simp

/-- The pull-back to the torus of the three-form `e dx₀ ∧ dx₁ ∧ dx₂` on the half-turn manifold
is the three-form `e dx₀ ∧ dx₁ ∧ dx₂` of the torus. -/
theorem toTorus_halfTurnThreeForm (e : 𝔸) :
    HalfTurn.toTorus (halfTurnThreeForm e) = constantThreeForm e := by
  exact (Manifold.HalfTurn.toTorus_hodgeStar (l := 3) (fun _ : HalfTurn =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e)).trans rfl

/-- The coefficients `(c, 0, 0; e)` of the pairs of forms on the torus which come from the
half-turn manifold, as a linear map of `(c, e)`. -/
noncomputable def axisCoefficients : (𝔸 × 𝔸) →ₗ[ℝ] ((Fin 3 → 𝔸) × 𝔸) :=
  (LinearMap.single ℝ (fun _ : Fin 3 => 𝔸) 0).prodMap LinearMap.id

/-- The coefficients `(c, 0, 0; e)`. -/
theorem axisCoefficients_apply (v : 𝔸 × 𝔸) : axisCoefficients v = (Pi.single 0 v.1, v.2) :=
  rfl

/-- The coefficients `(c, 0, 0; e)` determine `c` and `e`. -/
theorem axisCoefficients_injective : Function.Injective (axisCoefficients (𝔸 := 𝔸)) := by
  intro v w h
  rw [axisCoefficients_apply, axisCoefficients_apply] at h
  exact Prod.ext (Pi.single_injective 0 (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- The pull-back to the torus of the pair `(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` of forms on the half-turn
manifold is the pair with constant coefficients `(c, 0, 0; e)`. -/
theorem toTorusPair_mk (v : 𝔸 × 𝔸) :
    toTorusPair (halfTurnOneForm v.1, halfTurnThreeForm v.2) =
      constantPair (axisCoefficients v) :=
  Prod.ext (toTorus_halfTurnOneForm v.1) (toTorus_halfTurnThreeForm v.2)

/-- The pair `(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` of a one-form and a three-form on the half-turn
manifold with constant coefficients, as a linear map of `(c, e)`. -/
noncomputable def halfTurnPair : (𝔸 × 𝔸) →ₗ[ℝ]
    (((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)) where
  toFun v := (halfTurnOneForm v.1, halfTurnThreeForm v.2)
  map_add' v w := toTorusPair_injective (by
    rw [map_add, toTorusPair_mk, toTorusPair_mk, toTorusPair_mk, map_add, map_add])
  map_smul' t v := toTorusPair_injective (by
    rw [map_smul, toTorusPair_mk, toTorusPair_mk, map_smul, map_smul]
    rfl)

/-- The pair with constant coefficients `c` and `e` consists of `c dx₀` and
`e dx₀ ∧ dx₁ ∧ dx₂`. -/
theorem halfTurnPair_apply (v : 𝔸 × 𝔸) :
    halfTurnPair v = (halfTurnOneForm v.1, halfTurnThreeForm v.2) :=
  rfl

/-- The pull-back to the torus of the pair with constant coefficients `(c; e)` on the half-turn
manifold is the pair with constant coefficients `(c, 0, 0; e)`. -/
theorem toTorusPair_halfTurnPair (v : 𝔸 × 𝔸) :
    toTorusPair (halfTurnPair v) = constantPair (axisCoefficients v) :=
  toTorusPair_mk v

/-- The coefficients determine the pair with constant coefficients. -/
theorem halfTurnPair_injective : Function.Injective (halfTurnPair (𝔸 := 𝔸)) := by
  intro v w h
  have h1 := congrArg toTorusPair h
  rw [toTorusPair_halfTurnPair, toTorusPair_halfTurnPair] at h1
  exact axisCoefficients_injective (constantPair_injective h1)

/-- The connection `X dx₀` on the half-turn manifold, for an element `X` of the Lie algebra of
the group: its form takes a tangent vector `w` to `w₀ • X`. -/
noncomputable def halfTurnConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    Connection (𝓡 3) HalfTurn G where
  toFun := halfTurnOneForm X
  smooth' := (HalfTurn.isSmoothForm_toTorus_iff _).mp (by
    rw [toTorus_halfTurnOneForm]
    exact isSmoothForm_constantOneForm _)
  mem_lieAlgebra' := fun _ w => smul_mem_lieAlgebra hX (EuclideanSpace.proj (0 : Fin 3) (w 0))

/-- The form of the connection `X dx₀` on a tangent vector `w` is `w₀ • X`. -/
theorem halfTurnConnection_apply (X : 𝔸) (hX : X ∈ lieAlgebra G) (Q : HalfTurn)
    (w : EuclideanSpace ℝ (Fin 3)) : halfTurnConnection X hX Q ![w] = w 0 • X :=
  rfl

/-- The pull-back to the torus of the connection `X dx₀` on the half-turn manifold is the
connection `X dx₀` of the torus. -/
theorem halfTurnToTorus_halfTurnConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    halfTurnToTorus (halfTurnConnection X hX) = coordinateConnection X hX := by
  refine Connection.ext_apply fun q v => ?_
  have h1 : halfTurnToTorus (halfTurnConnection X hX) q ![v] =
      constantOneForm (Pi.single 0 X) q ![v] :=
    congrArg (fun a : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸 => a q ![v])
      (toTorus_halfTurnOneForm X)
  have h2 : ∀ w : EuclideanSpace ℝ (Fin 3), ∑ i, w i • (Pi.single 0 X : Fin 3 → 𝔸) i = w 0 • X := by
    intro w
    rw [Fin.sum_univ_three]
    simp
  exact ((h1.trans (constantOneForm_apply_vec _ q v)).trans (h2 v)).trans
    (coordinateConnection_apply X hX q v).symm

/-- A connection on the half-turn manifold whose pull-back to the torus is flat is flat. -/
theorem isFlat_of_isFlat_halfTurnToTorus {A : Connection (𝓡 3) HalfTurn G}
    (h : (halfTurnToTorus A).IsFlat) : A.IsFlat := by
  have hc : HalfTurn.toTorus A.curvature = (halfTurnToTorus A).curvature := by
    change HalfTurn.toTorus (Manifold.extDeriv (𝓡 3) A.toFun +
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun) = _
    rw [HalfTurn.toTorus_add, HalfTurn.toTorus_extDeriv A.smooth']
    have hw : HalfTurn.toTorus
        (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun) =
        Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ 𝔸) (HalfTurn.toTorus A.toFun)
          (HalfTurn.toTorus A.toFun) := by
      funext q
      exact congrFun (Manifold.pullback_wedgeOne HalfTurn.proj (ContinuousLinearMap.mul ℝ 𝔸)
        A.toFun A.toFun) (FlatTorus.lift q)
    rw [hw]
    rfl
  have h0 : HalfTurn.toTorus A.curvature = HalfTurn.toTorus 0 := by
    rw [hc]
    funext q
    exact (h q).trans (congrFun (HalfTurn.pullback_zero (V := 𝔸) (k := 2)) (FlatTorus.lift q)).symm
  exact fun Q => congrFun (HalfTurn.toTorus_injective h0) Q

/-- The connection `X dx₀` on the half-turn manifold is flat. -/
theorem isFlat_halfTurnConnection (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    (halfTurnConnection X hX).IsFlat :=
  isFlat_of_isFlat_halfTurnToTorus (by
    rw [halfTurnToTorus_halfTurnConnection]
    exact isFlat_coordinateConnection X hX)

/-- The connection `0 dx₀` on the half-turn manifold is the trivial connection. -/
theorem halfTurnConnection_zero (h0 : (0 : 𝔸) ∈ lieAlgebra G) :
    halfTurnConnection 0 h0 = Connection.trivial (𝓡 3) HalfTurn G :=
  Connection.ext_apply fun Q v => (halfTurnConnection_apply 0 h0 Q v).trans (smul_zero _)

/-- The connection `X dx₀` on the half-turn manifold only depends on `X`. -/
theorem halfTurnConnection_congr {X Y : 𝔸} (h : X = Y) (hX : X ∈ lieAlgebra G)
    (hY : Y ∈ lieAlgebra G) : halfTurnConnection X hX = halfTurnConnection Y hY := by
  subst h
  rfl

/-- The multiples of the connection `X dx₀` on the half-turn manifold are the connections
`t X dx₀`. -/
theorem smul_halfTurnConnection (t : ℝ) (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    t • halfTurnConnection X hX = halfTurnConnection (t • X) (smul_mem_lieAlgebra hX t) :=
  Connection.ext_apply fun Q w =>
    ((congrArg (fun Y : 𝔸 => t • Y) (halfTurnConnection_apply X hX Q w)).trans
      (smul_comm t _ X)).trans (halfTurnConnection_apply (t • X) _ Q w).symm

/-- The connection `(0 X) dx₀` on the half-turn manifold is the trivial connection. -/
theorem halfTurnConnection_zero_smul (X : 𝔸) (hX : X ∈ lieAlgebra G) :
    halfTurnConnection ((0 : ℝ) • X) (smul_mem_lieAlgebra hX 0) =
      Connection.trivial (𝓡 3) HalfTurn G := by
  have h0 : (0 : 𝔸) ∈ lieAlgebra G := by
    simpa using smul_mem_lieAlgebra hX 0
  exact (halfTurnConnection_congr (zero_smul ℝ X) _ h0).trans (halfTurnConnection_zero h0)

/-- A pair of forms on the half-turn manifold is an eigenvector for `μ` of the operator of the
connection `X dx₀` if and only if its pull-back to the three-torus is an eigenvector for `μ` of
the operator of the connection `X dx₀` of the torus. -/
theorem mem_eigenspace_halfTurnConnection_iff (X : 𝔸) (hX : X ∈ lieAlgebra G) {μ : ℝ}
    {p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ SpectralFlow.eigenspace (oddSignatureOperator (halfTurnConnection X hX)
        HalfTurn.metric HalfTurn.orientation) μ ↔
      toTorusPair p ∈ SpectralFlow.eigenspace (oddSignatureOperator (coordinateConnection X hX)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ := by
  rw [mem_eigenspace_halfTurn_iff, halfTurnToTorus_halfTurnConnection]

/-- The action of the operator of the connection `X dx₀` of the half-turn manifold on constant
coefficients: the coefficients `(c; e)` are sent to `(-[X, e]; [X, c])`. -/
noncomputable def axisSymbol (X : 𝔸) : (𝔸 × 𝔸) →ₗ[ℝ] (𝔸 × 𝔸) where
  toFun v := (-(commutator 𝔸 X v.2), commutator 𝔸 X v.1)
  map_add' v w := by simp [add_comm]
  map_smul' t v := by simp

/-- The value of `axisSymbol`. -/
theorem axisSymbol_apply (X : 𝔸) (v : 𝔸 × 𝔸) :
    axisSymbol X v = (-(commutator 𝔸 X v.2), commutator 𝔸 X v.1) :=
  rfl

/-- On the coefficients `(c, 0, 0; e)` the action on constant coefficients of the operator of
the torus is the action of the operator of the half-turn manifold. -/
theorem coordinateSymbol_axisCoefficients (X : 𝔸) (v : 𝔸 × 𝔸) :
    coordinateSymbol X (axisCoefficients v) = axisCoefficients (axisSymbol X v) := by
  rw [axisCoefficients_apply, axisCoefficients_apply, coordinateSymbol_apply, axisSymbol_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp
  · simp

/-- Twice the action on constant coefficients: both coefficients go to minus their double
bracket with `X`. -/
theorem axisSymbol_axisSymbol (X : 𝔸) (v : 𝔸 × 𝔸) :
    axisSymbol X (axisSymbol X v) =
      (-(commutator 𝔸 X (commutator 𝔸 X v.1)), -(commutator 𝔸 X (commutator 𝔸 X v.2))) := by
  simp [axisSymbol_apply]

/-- A pair with constant coefficients `v` in the Lie algebra is an eigenvector for `μ` of the
operator of the connection `X dx₀` on the half-turn manifold as soon as the action of the
operator on constant coefficients multiplies `v` by `μ`. -/
theorem halfTurnPair_mem_eigenspace (X : 𝔸) (hX : X ∈ lieAlgebra G) {μ : ℝ} {v : 𝔸 × 𝔸}
    (hc : v.1 ∈ Submodule.span ℝ (lieAlgebra G)) (he : v.2 ∈ Submodule.span ℝ (lieAlgebra G))
    (hv : axisSymbol X v = μ • v) :
    halfTurnPair v ∈ SpectralFlow.eigenspace (oddSignatureOperator (halfTurnConnection X hX)
      HalfTurn.metric HalfTurn.orientation) μ := by
  rw [mem_eigenspace_halfTurnConnection_iff, toTorusPair_halfTurnPair]
  refine constantPair_mem_eigenspace X hX (fun i => ?_) he ?_
  · rw [axisCoefficients_apply]
    fin_cases i
    · simpa using hc
    · simp
    · simp
  · rw [coordinateSymbol_axisCoefficients, hv, map_smul]

/-- The action on constant coefficients is linear in `X`. -/
theorem axisSymbol_smul (t : ℝ) (X : 𝔸) (v : 𝔸 × 𝔸) :
    axisSymbol (t • X) v = t • axisSymbol X v := by
  simp [axisSymbol_apply]

/-- The value of the one-form with constant coefficients `c` on the image of a vector `eⱼ`,
`j ≠ 0`, of the standard basis under the rotation by a half turn about the first axis is
`-c j`. -/
theorem constantOneForm_apply_rot (c : Fin 3 → 𝔸) (q : FlatTorus 3) {j : Fin 3} (hj : j ≠ 0) :
    constantOneForm c q ![HalfTurn.rot (EuclideanSpace.single j (1 : ℝ))] = -c j := by
  rw [constantOneForm_apply_vec, Fin.sum_univ_three]
  simp only [HalfTurn.rot_apply]
  fin_cases j
  · exact absurd rfl hj
  · simp
  · simp

/-- **Pairs on the torus which come from the half-turn manifold.** If the pull-back to the torus
of a pair of forms on the half-turn manifold has constant coefficients `v`, then
`v = (c, 0, 0; e)`: the coefficients of `dx₁` and `dx₂`, which the half turn reverses, vanish. -/
theorem eq_axisCoefficients_of_toTorusPair_eq
    {p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} {v : (Fin 3 → 𝔸) × 𝔸}
    (h : toTorusPair p = constantPair v) : v = axisCoefficients (v.1 0, v.2) := by
  have hinv := HalfTurn.pullback_toTorus_screw p.1 0
  have h1 : HalfTurn.toTorus p.1 = constantOneForm v.1 := congrArg Prod.fst h
  rw [h1] at hinv
  have key : ∀ j : Fin 3, j ≠ 0 → v.1 j = 0 := by
    intro j hj
    have h2 := DFunLike.congr_fun hinv ![EuclideanSpace.single j (1 : ℝ)]
    have h3 : constantOneForm v.1 (FlatTorus.proj (HalfTurn.screw 0))
        ![HalfTurn.rot (EuclideanSpace.single j (1 : ℝ))] =
        constantOneForm v.1 (FlatTorus.proj 0) ![EuclideanSpace.single j (1 : ℝ)] := by
      refine Eq.trans ?_ h2
      change _ = constantOneForm v.1 (FlatTorus.proj (HalfTurn.screw 0))
        (fun i => HalfTurn.rot (![EuclideanSpace.single j (1 : ℝ)] i))
      congr 1
      funext i
      fin_cases i
      rfl
    rw [constantOneForm_apply_rot _ _ hj, constantOneForm_apply] at h3
    have h4 : (2 : ℝ) • v.1 j = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h3]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  rw [axisCoefficients_apply]
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i
  · simp
  · simpa using key 1 (by decide)
  · simpa using key 2 (by decide)

end HalfTurn

section HalfTurnSU2

open Manifold

open scoped Matrix.Norms.L2Operator

/-- **Small eigenvalues on the half-turn manifold for `SU(2)`.** For the connections
`t diag(i, -i) dx₀` on the half-turn manifold with `|t| ≤ 1`, an eigenvector of the operator for
a number `μ` with `|μ| ≤ 3` is a pair `(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` with constant coefficients
`c`, `e` in `su(2)`, and the action of the operator on constant coefficients multiplies `(c; e)`
by `μ`. -/
theorem exists_halfTurnPair_of_mem_eigenspace_diag {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 3)
    {p : ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)}
    (hp : p ∈ SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) μ) :
    ∃ w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ,
      w.1 ∈ SU2Rep.su2 ∧ w.2 ∈ SU2Rep.su2 ∧ p = halfTurnPair w ∧
        t • axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) w =
          μ • w := by
  have hp' := (mem_eigenspace_halfTurnConnection_iff _ _).mp hp
  obtain ⟨v, hv1, hv2, hpv, hv⟩ := exists_constantPair_of_mem_eigenspace_diag
    (ht.trans Real.one_le_pi_div_two) hμ hp'
  have hax := eq_axisCoefficients_of_toTorusPair_eq hpv
  refine ⟨(v.1 0, v.2), hv1 0, hv2, toTorusPair_injective ?_, axisCoefficients_injective ?_⟩
  · rw [toTorusPair_halfTurnPair, ← hax]
    exact hpv
  · rw [map_smul, map_smul, ← coordinateSymbol_axisCoefficients, ← hax]
    exact hv

/-- A pair `(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` with constant coefficients in `su(2)` is an eigenvector
for `μ` of the operator of the connection `t diag(i, -i) dx₀` on the half-turn manifold as soon
as the action on constant coefficients, multiplied by `t`, multiplies `(c; e)` by `μ`. -/
theorem halfTurnPair_mem_eigenspace_diag {t μ : ℝ}
    {w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : w.1 ∈ SU2Rep.su2) (h2 : w.2 ∈ SU2Rep.su2)
    (h : t • axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) w =
      μ • w) :
    halfTurnPair w ∈ SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) μ := by
  refine halfTurnPair_mem_eigenspace _ _ ?_ ?_ ((axisSymbol_smul t _ w).trans h)
  · rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact h1
  · rw [span_lieAlgebra_specialUnitaryGroup_two]
    exact h2

/-- The coefficients `(c; e)` with values in `su(2)`: a real vector space of dimension six. -/
noncomputable def su2Pairs :
    Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
  SU2Rep.su2.prod SU2Rep.su2

/-- Membership in `su2Pairs`. -/
theorem mem_su2Pairs {w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ} :
    w ∈ su2Pairs ↔ w.1 ∈ SU2Rep.su2 ∧ w.2 ∈ SU2Rep.su2 :=
  Submodule.mem_prod

/-- The action on constant coefficients of the operator of the connection `diag(i, -i) dx₀` of
the half-turn manifold preserves the coefficients in `su(2)`. -/
theorem axisSymbol_mem_su2Pairs {w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (hw : w ∈ su2Pairs) :
    axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) w ∈ su2Pairs := by
  rw [mem_su2Pairs] at hw ⊢
  have hJ : ∀ c ∈ SU2Rep.su2, commutator (Matrix (Fin 2) (Fin 2) ℂ)
      !![Complex.I, 0; 0, -Complex.I] c ∈ SU2Rep.su2 := fun c hc =>
    mul_sub_mul_mem_su2 SU2Rep.diag_mem_su2 hc
  exact ⟨SU2Rep.su2.neg_mem (hJ _ hw.2), hJ _ hw.1⟩

/-- The cube of the action on constant coefficients of the operator of the connection
`diag(i, -i) dx₀` of the half-turn manifold is four times that action: its eigenvalues are `0`,
`2` and `-2`. -/
theorem axisSymbol_diag_cube (w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
      (axisSymbol !![Complex.I, 0; 0, -Complex.I]
        (axisSymbol !![Complex.I, 0; 0, -Complex.I] w)) =
      (4 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w := by
  apply axisCoefficients_injective
  rw [← coordinateSymbol_axisCoefficients, ← coordinateSymbol_axisCoefficients,
    ← coordinateSymbol_axisCoefficients, coordinateSymbol_diag_cube, map_smul,
    coordinateSymbol_axisCoefficients]

/-- If the action on constant coefficients of the operator of the connection
`t diag(i, -i) dx₀` of the half-turn manifold multiplies `w` by `μ`, then
`μ (μ ^ 2 - 4 t ^ 2) w = 0`: the eigenvalues are `0` and `± 2 t`. -/
theorem smul_eq_zero_of_axisSymbol_eq {t μ : ℝ}
    {w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (hw : t • axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) w =
      μ • w) : (μ * (μ ^ 2 - 4 * t ^ 2)) • w = 0 := by
  apply axisCoefficients_injective
  rw [map_smul, map_zero]
  refine smul_eq_zero_of_coordinateSymbol_eq (t := t) ?_
  rw [coordinateSymbol_axisCoefficients, ← map_smul, hw, map_smul]

/-- For `|t| ≤ 1` the numbers `3` and `-3` are not eigenvalues of the operator of the connection
`t diag(i, -i) dx₀` on the half-turn manifold. -/
theorem eigenspace_halfTurn_diag_eq_bot {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| = 3) :
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) μ = ⊥ := by
  refine eq_bot_iff.mpr fun p hp => ?_
  have hp' := (mem_eigenspace_halfTurnConnection_iff _ _).mp hp
  rw [eigenspace_diag_eq_bot ht hμ, Submodule.mem_bot] at hp'
  rw [Submodule.mem_bot]
  exact toTorusPair_injective (hp'.trans (map_zero _).symm)

/-- The pairs `(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` on the half-turn manifold with constant coefficients
in `su(2)`, as a linear map of the coefficients. -/
noncomputable def su2HalfTurnPair : (SU2Rep.su2 × SU2Rep.su2) →ₗ[ℝ]
    (((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ×
      ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) :=
  halfTurnPair ∘ₗ (SU2Rep.su2.subtype.prodMap SU2Rep.su2.subtype)

/-- The coefficients in `su(2)` determine the pair. -/
theorem su2HalfTurnPair_injective : Function.Injective su2HalfTurnPair :=
  halfTurnPair_injective.comp (fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

/-- **The kernel on the half-turn manifold.** For `SU(2)` the kernel of the operator of the
trivial connection on the half-turn manifold consists of the pairs
`(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` with constant coefficients `c`, `e` in `su(2)`: the forms `dx₁` and
`dx₂` of the torus do not come from the half-turn manifold. -/
theorem eigenspace_halfTurn_diag_zero :
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      HalfTurn.metric HalfTurn.orientation) 0 = LinearMap.range su2HalfTurnPair := by
  refine le_antisymm (fun p hp => ?_) ?_
  · obtain ⟨w, h1, h2, rfl, -⟩ := exists_halfTurnPair_of_mem_eigenspace_diag
      (t := 0) (μ := 0) (by simp) (by simp) hp
    exact ⟨(⟨w.1, h1⟩, ⟨w.2, h2⟩), rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact halfTurnPair_mem_eigenspace_diag u.1.2 u.2.2 (by rw [zero_smul, zero_smul])

/-- For `|t| ≤ 1` and `|μ| ≤ 3`, the eigenvectors for `μ` of the operator of the connection
`t diag(i, -i) dx₀` on the half-turn manifold lie in the kernel of the operator of the trivial
connection, the case `t = 0`. -/
theorem eigenspace_halfTurn_diag_le {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 3) :
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) μ ≤
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      HalfTurn.metric HalfTurn.orientation) 0 := by
  intro p hp
  obtain ⟨w, h1, h2, rfl, -⟩ := exists_halfTurnPair_of_mem_eigenspace_diag ht hμ hp
  exact halfTurnPair_mem_eigenspace_diag h1 h2 (by rw [zero_smul, zero_smul])

/-- **The spectrum in `[-3, 3]` along the path on the half-turn manifold.** For `|t| ≤ 1` the
spectral subspace for `[-3, 3]` of the operator of the connection `t diag(i, -i) dx₀` on the
half-turn manifold is the kernel of the operator of the trivial connection, the case `t = 0`:
the pairs with constant coefficients `(c; e)` in `su(2)`, a space of dimension six, which the
operator splits into its eigenspaces for `0`, `2 t` and `-2 t`. -/
theorem spectralSubspace_halfTurn_diag {t : ℝ} (ht : |t| ≤ 1) :
    SpectralFlow.spectralSubspace (oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) (Set.Icc (-3) 3) =
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      HalfTurn.metric HalfTurn.orientation) 0 := by
  refine le_antisymm (iSup₂_le fun μ hμ => eigenspace_halfTurn_diag_le ht (abs_le.mpr hμ))
    fun p hp => ?_
  obtain ⟨w, hw1, hw2, rfl, -⟩ := exists_halfTurnPair_of_mem_eigenspace_diag
    (t := 0) (μ := 0) (by simp) (by simp) hp
  have hw : w ∈ su2Pairs := mem_su2Pairs.mpr ⟨hw1, hw2⟩
  have hN := axisSymbol_mem_su2Pairs hw
  have hNN := axisSymbol_mem_su2Pairs hN
  have hcube := axisSymbol_diag_cube w
  have ht' := abs_le.mp ht
  -- the three components of `w`
  have h0 : w - (1 / 4 : ℝ) • axisSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) ∈
      su2Pairs := Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hNN)
  have hp : (1 / 8 : ℝ) • (axisSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) +
      (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w) ∈ su2Pairs :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hNN (Submodule.smul_mem _ _ hN))
  have hm : (1 / 8 : ℝ) • (axisSymbol (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ) (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) -
      (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w) ∈ su2Pairs :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hNN (Submodule.smul_mem _ _ hN))
  have e0 := halfTurnPair_mem_eigenspace_diag (t := t) (μ := 0) (mem_su2Pairs.mp h0).1
    (mem_su2Pairs.mp h0).2 (by
      rw [map_sub, map_smul, hcube]
      module)
  have ep := halfTurnPair_mem_eigenspace_diag (t := t) (μ := 2 * t) (mem_su2Pairs.mp hp).1
    (mem_su2Pairs.mp hp).2 (by
      rw [map_smul, map_add, map_smul, hcube]
      module)
  have em := halfTurnPair_mem_eigenspace_diag (t := t) (μ := -(2 * t)) (mem_su2Pairs.mp hm).1
    (mem_su2Pairs.mp hm).2 (by
      rw [map_smul, map_sub, map_smul, hcube]
      module)
  have hsum : halfTurnPair w =
      halfTurnPair (w - (1 / 4 : ℝ) • axisSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (axisSymbol !![Complex.I, 0; 0, -Complex.I] w)) +
      halfTurnPair ((1 / 8 : ℝ) • (axisSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) +
        (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w)) +
      halfTurnPair ((1 / 8 : ℝ) • (axisSymbol (!![Complex.I, 0; 0, -Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) -
        (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w)) := by
    rw [← map_add, ← map_add]
    congr 1
    module
  rw [hsum]
  have m0 : (0 : ℝ) ∈ Set.Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have mp : 2 * t ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have mm : -(2 * t) ∈ Set.Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
  exact Submodule.add_mem _ (Submodule.add_mem _
    (SpectralFlow.eigenspace_le_spectralSubspace _ m0 e0)
    (SpectralFlow.eigenspace_le_spectralSubspace _ mp ep))
    (SpectralFlow.eigenspace_le_spectralSubspace _ mm em)

/-- The coefficients `(c; x X + [X, c] / 2)`, for `c` in `su(2)` and a real number `x`, where
`X = diag(i, -i)`: the constant coefficients of the sums of eigenvectors for `0` and for `2` of
the operator of the connection `X dx₀` on the half-turn manifold. -/
noncomputable def nonnegAxis : (SU2Rep.su2 × ℝ) →ₗ[ℝ]
    (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) where
  toFun u := ((u.1 : Matrix (Fin 2) (Fin 2) ℂ),
    u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (u.1 : Matrix (Fin 2) (Fin 2) ℂ))
  map_add' u u' := by
    refine Prod.ext rfl ?_
    change (u + u').2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          ((u + u').1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (u.1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        (u'.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (u'.1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [Prod.snd_add, Prod.fst_add, Submodule.coe_add, map_add]
    module
  map_smul' t u := by
    refine Prod.ext rfl ?_
    change (t • u).2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          ((t • u).1 : Matrix (Fin 2) (Fin 2) ℂ) =
        t • (u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (u.1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [Prod.smul_snd, Prod.smul_fst, Submodule.coe_smul, map_smul, smul_eq_mul]
    module

/-- The value of `nonnegAxis`. -/
theorem nonnegAxis_apply (u : SU2Rep.su2 × ℝ) :
    nonnegAxis u = ((u.1 : Matrix (Fin 2) (Fin 2) ℂ),
      u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (u.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

/-- The coefficients `nonnegAxis u` have values in `su(2)`. -/
theorem nonnegAxis_mem_su2Pairs (u : SU2Rep.su2 × ℝ) : nonnegAxis u ∈ su2Pairs := by
  rw [mem_su2Pairs]
  exact ⟨u.1.2, SU2Rep.su2.add_mem (SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2)
    (SU2Rep.su2.smul_mem _ (mul_sub_mul_mem_su2 SU2Rep.diag_mem_su2 u.1.2))⟩

/-- On the coefficients `nonnegAxis u` the square of the action of the operator of the
connection `diag(i, -i) dx₀` of the half-turn manifold is twice the action: they are sums of
eigenvectors for `0` and for `2`. -/
theorem axisSymbol_axisSymbol_nonnegAxis (u : SU2Rep.su2 × ℝ) :
    axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (axisSymbol !![Complex.I, 0; 0, -Complex.I] (nonnegAxis u)) =
      (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] (nonnegAxis u) := by
  have hX := commutator_diag_self
  have h3 := commutator_diag_cube
  rw [axisSymbol_axisSymbol, axisSymbol_apply, nonnegAxis_apply]
  refine Prod.ext ?_ ?_
  · change -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (u.1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      (2 : ℝ) • -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ)
            !![Complex.I, 0; 0, -Complex.I] (u.1 : Matrix (Fin 2) (Fin 2) ℂ)))
    rw [map_add, map_smul, map_smul, hX]
    module
  · change -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
          (u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
            (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ)
              !![Complex.I, 0; 0, -Complex.I] (u.1 : Matrix (Fin 2) (Fin 2) ℂ)))) =
      (2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (u.1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [map_add, map_smul, map_smul, hX, smul_zero, zero_add, map_smul, h3]
    module

/-- Coefficients `w` in `su(2)` on which the square of the action of the operator of the
connection `diag(i, -i) dx₀` of the half-turn manifold is twice the action are of the form
`nonnegAxis u`. -/
theorem exists_nonnegAxis_eq {w : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (hw : w ∈ su2Pairs)
    (h : axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) =
      (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w) :
    ∃ u, nonnegAxis u = w := by
  rw [mem_su2Pairs] at hw
  rw [axisSymbol_axisSymbol, axisSymbol_apply] at h
  have h3 : -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      (commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] w.2)) =
      (2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] w.1 :=
    congrArg Prod.snd h
  refine ⟨(⟨w.1, hw.1⟩, (w.2 0 0).im), ?_⟩
  rw [nonnegAxis_apply]
  refine Prod.ext rfl ?_
  change (w.2 0 0).im • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
      w.1 = w.2
  conv_rhs => rw [eq_smul_diag_sub_of_mem_su2 hw.2]
  rw [sub_eq_add_neg, ← smul_neg, h3]
  module

/-- The map `nonnegAxis` is injective. -/
theorem nonnegAxis_injective : Function.Injective nonnegAxis := by
  refine (injective_iff_map_eq_zero nonnegAxis).mpr fun u hu => ?_
  rw [nonnegAxis_apply] at hu
  have h0 : (u.1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrArg Prod.fst hu
  have h3 : u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℝ) • commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (u.1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := congrArg Prod.snd hu
  rw [h0, map_zero, smul_zero, add_zero] at h3
  have hx : u.2 = 0 := by
    have := congrFun (congrFun h3 0) 0
    simpa using this
  exact Prod.ext (Subtype.ext h0) hx

/-- **The non-negative spectrum at the end of the path on the half-turn manifold.** The spectral
subspace for `[0, 3]` of the operator of the connection `diag(i, -i) dx₀` on the half-turn
manifold consists of the pairs with constant coefficients `nonnegAxis u`: the sums of
eigenvectors for `0` and `2`. -/
theorem spectralSubspace_halfTurn_diag_one :
    SpectralFlow.spectralSubspace (oddSignatureOperator
      (halfTurnConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      HalfTurn.metric HalfTurn.orientation) (Set.Icc 0 3) =
    LinearMap.range (halfTurnPair ∘ₗ nonnegAxis) := by
  refine le_antisymm (iSup₂_le fun μ hμ p hp => ?_) ?_
  · obtain ⟨w, hw1, hw2, rfl, hw⟩ := exists_halfTurnPair_of_mem_eigenspace_diag (t := 1)
      (by simp) (abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩) hp
    have h0 := smul_eq_zero_of_axisSymbol_eq hw
    rw [one_smul] at hw
    have hNN : axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        (axisSymbol !![Complex.I, 0; 0, -Complex.I] w) =
        (2 : ℝ) • axisSymbol !![Complex.I, 0; 0, -Complex.I] w := by
      rcases smul_eq_zero.mp h0 with hμ0 | hw0
      · rcases mul_eq_zero.mp hμ0 with hμ1 | hμ2
        · rw [hμ1, zero_smul] at hw
          rw [hw, map_zero, smul_zero]
        · have hμ3 : μ = 2 := by nlinarith [hμ.1]
          rw [hμ3] at hw
          rw [hw, map_smul, hw]
      · rw [hw0, map_zero, map_zero, smul_zero]
    obtain ⟨u, rfl⟩ := exists_nonnegAxis_eq (mem_su2Pairs.mpr ⟨hw1, hw2⟩) hNN
    exact LinearMap.mem_range.mpr ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩
    have hv := nonnegAxis_mem_su2Pairs u
    have hN := axisSymbol_mem_su2Pairs hv
    have h2 := axisSymbol_axisSymbol_nonnegAxis u
    have hd : nonnegAxis u - (1 / 2 : ℝ) • axisSymbol
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) (nonnegAxis u) ∈ su2Pairs :=
      Submodule.sub_mem _ hv (Submodule.smul_mem _ (1 / 2 : ℝ) hN)
    have hh : (1 / 2 : ℝ) • axisSymbol
        (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) (nonnegAxis u) ∈ su2Pairs :=
      Submodule.smul_mem _ (1 / 2 : ℝ) hN
    have e0 := halfTurnPair_mem_eigenspace_diag (t := 1) (μ := 0) (mem_su2Pairs.mp hd).1
      (mem_su2Pairs.mp hd).2 (by
        rw [map_sub, map_smul, h2]
        module)
    have e2 := halfTurnPair_mem_eigenspace_diag (t := 1) (μ := 2) (mem_su2Pairs.mp hh).1
      (mem_su2Pairs.mp hh).2 (by
        rw [map_smul, h2]
        module)
    have hsum : (halfTurnPair ∘ₗ nonnegAxis) u =
        halfTurnPair (nonnegAxis u - (1 / 2 : ℝ) • axisSymbol
          (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) (nonnegAxis u)) +
        halfTurnPair ((1 / 2 : ℝ) • axisSymbol
          (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) (nonnegAxis u)) := by
      rw [← map_add, sub_add_cancel]
      rfl
    rw [hsum]
    have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
    have m2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
    exact Submodule.add_mem _ (SpectralFlow.eigenspace_le_spectralSubspace _ m0 e0)
      (SpectralFlow.eigenspace_le_spectralSubspace _ m2 e2)

/-- The operator of the connection `diag(i, -i) dx₀` on the half-turn manifold has four
eigenvalues in `[0, 3]`, counted with multiplicity: twice `0` and twice `2`. -/
theorem eigenCount_halfTurn_diag_one :
    SpectralFlow.eigenCount (oddSignatureOperator
      (halfTurnConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      HalfTurn.metric HalfTurn.orientation) (Set.Icc 0 3) = 4 := by
  have hinj : Function.Injective (halfTurnPair ∘ₗ nonnegAxis) :=
    (halfTurnPair_injective (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp nonnegAxis_injective
  unfold SpectralFlow.eigenCount
  rw [spectralSubspace_halfTurn_diag_one, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_prod, SU2Rep.finrank_su2, Module.finrank_self]

/-- For `SU(2)` on the half-turn manifold, the operator of the trivial connection, the start of
the path `t ↦ t diag(i, -i) dx₀`, has six eigenvalues in `[0, 3]`, counted with multiplicity:
six times `0`. -/
theorem eigenCount_halfTurn_diag_zero :
    SpectralFlow.eigenCount (oddSignatureOperator
      (halfTurnConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      HalfTurn.metric HalfTurn.orientation) (Set.Icc 0 3) = 6 := by
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hspec : SpectralFlow.spectralSubspace (oddSignatureOperator
      (halfTurnConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
      HalfTurn.metric HalfTurn.orientation) (Set.Icc 0 3) =
      SpectralFlow.eigenspace (oddSignatureOperator
        (halfTurnConnection ((0 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
            Matrix (Fin 2) (Fin 2) ℂ))
          (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 0))
        HalfTurn.metric HalfTurn.orientation) 0 :=
    le_antisymm
      (iSup₂_le fun μ hμ => eigenspace_halfTurn_diag_le (t := 0) (by simp)
        (abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩))
      (SpectralFlow.eigenspace_le_spectralSubspace _ m0)
  unfold SpectralFlow.eigenCount
  rw [hspec, eigenspace_halfTurn_diag_zero,
    LinearMap.finrank_range_of_inj su2HalfTurnPair_injective, Module.finrank_prod,
    SU2Rep.finrank_su2]

/-- For `SU(2)` on the half-turn manifold, the eigenvalue zero of the operator of the trivial
connection has the multiplicity six: three for the three-forms and three for the one-forms
`c dx₀` with constant coefficient in `su(2)`. -/
theorem eigenCount_zero_trivial_halfTurn :
    SpectralFlow.eigenCount (oddSignatureOperator
      (Connection.trivial (𝓡 3) HalfTurn (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HalfTurn.metric HalfTurn.orientation) {0} = 6 := by
  rw [eigenCount_singleton, ← halfTurnConnection_zero_smul (!![Complex.I, 0; 0, -Complex.I] :
    Matrix (Fin 2) (Fin 2) ℂ) diag_mem_lieAlgebra_specialUnitaryGroup,
    eigenspace_halfTurn_diag_zero, LinearMap.finrank_range_of_inj su2HalfTurnPair_injective,
    Module.finrank_prod, SU2Rep.finrank_su2]

/-- The coefficients `(x X; y X)`, for real numbers `x`, `y`, where `X = diag(i, -i)`: the
constant coefficients of the kernel of the operator of the connection `X dx₀` of the half-turn
manifold. -/
noncomputable def kernelAxis :
    (ℝ × ℝ) →ₗ[ℝ] (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
  (LinearMap.toSpanSingleton ℝ (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]).prodMap
    (LinearMap.toSpanSingleton ℝ (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I])

/-- The value of `kernelAxis`. -/
theorem kernelAxis_apply (u : ℝ × ℝ) :
    kernelAxis u = (u.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ),
      u.2 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :=
  rfl

/-- The map `kernelAxis` is injective. -/
theorem kernelAxis_injective : Function.Injective kernelAxis := by
  refine (injective_iff_map_eq_zero kernelAxis).mpr fun u hu => ?_
  rw [kernelAxis_apply] at hu
  exact Prod.ext (eq_zero_of_smul_diag_eq_zero (congrArg Prod.fst hu))
    (eq_zero_of_smul_diag_eq_zero (congrArg Prod.snd hu))

/-- **The kernel at the end of the path on the half-turn manifold.** The kernel of the operator
of the connection `diag(i, -i) dx₀` on the half-turn manifold consists of the pairs
`(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` with constant coefficients `c`, `e` that are real multiples of
`diag(i, -i)`. -/
theorem eigenspace_zero_halfTurn_diag_one :
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection ((1 : ℝ) • (!![Complex.I, 0; 0, -Complex.I] :
          Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1))
      HalfTurn.metric HalfTurn.orientation) 0 = LinearMap.range (halfTurnPair ∘ₗ kernelAxis) := by
  refine le_antisymm (fun p hp => ?_) ?_
  · obtain ⟨w, h1, h2, rfl, hw⟩ := exists_halfTurnPair_of_mem_eigenspace_diag
      (t := 1) (μ := 0) (by simp) (by simp) hp
    rw [one_smul, zero_smul, axisSymbol_apply] at hw
    have he : -(commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] w.2) = 0 :=
      congrArg Prod.fst hw
    have hc : commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I] w.1 = 0 :=
      congrArg Prod.snd hw
    refine ⟨((w.1 0 0).im, (w.2 0 0).im), congrArg halfTurnPair ?_⟩
    rw [kernelAxis_apply]
    exact Prod.ext (eq_smul_diag_of_commutator_eq_zero h1 hc).symm
      (eq_smul_diag_of_commutator_eq_zero h2 (neg_eq_zero.mp he)).symm
  · rintro _ ⟨u, rfl⟩
    have hz : ∀ x : ℝ, commutator (Matrix (Fin 2) (Fin 2) ℂ) !![Complex.I, 0; 0, -Complex.I]
        (x • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := fun x => by
      rw [map_smul, commutator_diag_self, smul_zero]
    refine halfTurnPair_mem_eigenspace_diag (t := 1) (μ := 0)
      (SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2) (SU2Rep.su2.smul_mem _ SU2Rep.diag_mem_su2) ?_
    rw [one_smul, zero_smul, kernelAxis_apply, axisSymbol_apply]
    simp only [hz, neg_zero]
    rfl

/-- For `SU(2)` on the half-turn manifold, the eigenvalue zero of the operator of the connection
`diag(i, -i) dx₀` has the multiplicity two. -/
theorem eigenCount_zero_halfTurn_diag :
    SpectralFlow.eigenCount (oddSignatureOperator
      (halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup)
      HalfTurn.metric HalfTurn.orientation) {0} = 2 := by
  have hinj : Function.Injective (halfTurnPair ∘ₗ kernelAxis) :=
    (halfTurnPair_injective (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp kernelAxis_injective
  rw [eigenCount_singleton, halfTurnConnection_congr (one_smul ℝ _).symm
    diag_mem_lieAlgebra_specialUnitaryGroup
    (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup 1),
    eigenspace_zero_halfTurn_diag_one, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
    Module.finrank_self]

/-- The action on constant coefficients of the operator of the connection `diag(i, -i) dx₀` of
the half-turn manifold, as an operator on the coefficients `(c; e)` with values in `su(2)`. -/
noncomputable def su2AxisSymbol : End ℝ su2Pairs :=
  (axisSymbol (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)).restrict
    fun _ hw => axisSymbol_mem_su2Pairs hw

/-- The cube of `su2AxisSymbol` is four times `su2AxisSymbol`. -/
theorem su2AxisSymbol_cube (w : su2Pairs) :
    su2AxisSymbol (su2AxisSymbol (su2AxisSymbol w)) = (4 : ℝ) • su2AxisSymbol w :=
  Subtype.ext (axisSymbol_diag_cube w)

/-- **The window `[-3, 3]` on the half-turn manifold.** For `|t| ≤ 1` and `|μ| ≤ 3`, the
eigenvectors for `μ` of the operator of the connection `t diag(i, -i) dx₀` on the half-turn
manifold are the pairs `(c dx₀, e dx₀ ∧ dx₁ ∧ dx₂)` with constant coefficients in `su(2)` that
the action on constant coefficients, multiplied by `t`, multiplies by `μ`: in the window the
operator is the operator `t • su2AxisSymbol` of a space of dimension six. -/
theorem eigenspace_halfTurn_diag_eq_map {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 3) :
    SpectralFlow.eigenspace (oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) μ =
    (SpectralFlow.eigenspace ((t • su2AxisSymbol).toPMap ⊤) μ).map
      (halfTurnPair ∘ₗ su2Pairs.subtype) := by
  rw [SpectralFlow.eigenspace_toPMap]
  refine le_antisymm (fun p hp => ?_) ?_
  · obtain ⟨w, hw1, hw2, rfl, hw⟩ := exists_halfTurnPair_of_mem_eigenspace_diag ht hμ hp
    refine ⟨⟨w, mem_su2Pairs.mpr ⟨hw1, hw2⟩⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff]
    exact Subtype.ext hw
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff] at hw
    exact halfTurnPair_mem_eigenspace_diag (mem_su2Pairs.mp w.2).1 (mem_su2Pairs.mp w.2).2
      (congrArg Subtype.val hw)

/-- **A gap level along a path of multiples on the half-turn manifold.** If `c` is continuous
on `[σ, τ]` with `|c t| ≤ 1` there, then `3` is a gap level over `[σ, τ]` of the operators of
the connections `c t diag(i, -i) dx₀` on the half-turn manifold: in the window `[-3, 3]` their
eigenvalues are `0`, `2 c t` and `-2 c t`, which move continuously and never reach `± 3`. -/
theorem isGapLevel_halfTurn_diag {c : ℝ → ℝ} {σ τ : ℝ} (hc : ContinuousOn c (Set.Icc σ τ))
    (hb : ∀ t ∈ Set.Icc σ τ, |c t| ≤ 1) :
    SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (halfTurnConnection (c t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (c t)))
      HalfTurn.metric HalfTurn.orientation) σ τ 3 :=
  (isGapLevel_smul_of_cube su2AxisSymbol su2AxisSymbol_cube hc hb).of_eigenspace_eq_map
    (halfTurnPair ∘ₗ su2Pairs.subtype)
    (halfTurnPair_injective.comp Subtype.val_injective)
    fun t ht _ hμ => eigenspace_halfTurn_diag_eq_map (hb t ht) (abs_le.mpr hμ)

/-- **The integer along the straight path on the half-turn manifold.** For `SU(2)` on the
half-turn manifold, the operators of the connections `t diag(i, -i) dx₀`, `t` from `0` to `1`,
have the spectral flow `-2`: the six eigenvalues `0` of the start split into two eigenvalues
`0`, two eigenvalues `2 t` and two eigenvalues `-2 t`, and nothing else enters `[-3, 3]`, so
there are six eigenvalues in `[0, 3]` at the start and four at the end. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) 0 1 (-2) := by
  have hgap : SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (halfTurnConnection (t • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup t))
      HalfTurn.metric HalfTurn.orientation) 0 1 3 :=
    isGapLevel_halfTurn_diag (c := fun t => t) continuousOn_id
      fun t ht => abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hflow := SpectralFlow.IsGapLevel.isSpectralFlow zero_le_one hgap
  simp only [eigenCount_halfTurn_diag_one, eigenCount_halfTurn_diag_zero] at hflow
  convert hflow using 1
  norm_num

/-- **The integer along the reversed path on the half-turn manifold.** Run backwards, from the
connection `diag(i, -i) dx₀` to the trivial connection, the same operators have the spectral
flow `2`, not `-2`: four eigenvalues in `[0, 3]` at the start and six at the end. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn_reverse :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (halfTurnConnection
        ((1 - t) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (1 - t)))
      HalfTurn.metric HalfTurn.orientation) 0 1 2 := by
  have hgap : SpectralFlow.IsGapLevel (fun t : ℝ => oddSignatureOperator
      (halfTurnConnection
        ((1 - t) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (1 - t)))
      HalfTurn.metric HalfTurn.orientation) 0 1 3 :=
    isGapLevel_halfTurn_diag (c := fun t => 1 - t) (continuousOn_const.sub continuousOn_id)
      fun t ht => abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hflow := SpectralFlow.IsGapLevel.isSpectralFlow zero_le_one hgap
  simp only [sub_self, sub_zero, eigenCount_halfTurn_diag_one, eigenCount_halfTurn_diag_zero]
    at hflow
  convert hflow using 1
  norm_num

/-- **The class on the half-turn manifold.** For `SU(2)` on the half-turn manifold with its
flat metric, the spectral flow modulo eight of the flat connection `diag(i, -i) dx₀` is four,
the class of `-4`: the spectral flow `-2` of the operators along the path
`t ↦ t diag(i, -i) dx₀` from the trivial connection, less the multiplicity two of the eigenvalue
zero at its end.  With the multiplicity added, or left out, the class would be `0` or `6`. -/
theorem isSpectralFlow_halfTurnConnection_diag :
    IsSpectralFlow HalfTurn.metric HalfTurn.orientation
      (halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup) 4 := by
  refine ⟨-2, ?_, ?_⟩
  · simp only [smul_halfTurnConnection]
    exact IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn
  · rw [eigenCount_zero_halfTurn_diag]
    decide

/-- **Four and nothing else.** For `SU(2)` on the half-turn manifold with its flat metric, a
class modulo eight is the spectral flow of the flat connection `diag(i, -i) dx₀` if and only if
it is four; in particular neither six, the class of the spectral flow `-2` of the operators
alone, nor zero is. -/
theorem isSpectralFlow_halfTurnConnection_diag_iff (i : ZMod 8) :
    IsSpectralFlow HalfTurn.metric HalfTurn.orientation
      (halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup) i ↔ i = 4 :=
  ⟨fun h => h.unique isSpectralFlow_halfTurnConnection_diag,
    fun h => h ▸ isSpectralFlow_halfTurnConnection_diag⟩

/-- **A gauge transform on the half-turn manifold.** The element `u = [[0, 1], [-1, 0]]` of
`SU(2)`, as a constant gauge transformation, carries the flat connection `diag(i, -i) dx₀` on
the half-turn manifold to `u⁻¹ diag(i, -i) u dx₀ = diag(-i, i) dx₀`.  So a class modulo eight
is the spectral flow of the connection `diag(-i, i) dx₀` if and only if it is four, as for
`diag(i, -i) dx₀`. -/
theorem isSpectralFlow_halfTurnConnection_neg_diag_iff (i : ZMod 8) :
    IsSpectralFlow HalfTurn.metric HalfTurn.orientation
      (halfTurnConnection (!![-Complex.I, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        neg_diag_mem_lieAlgebra_specialUnitaryGroup) i ↔ i = 4 := by
  rw [← isSpectralFlow_halfTurnConnection_diag_iff]
  refine IsSpectralFlow.iff_of_units_conj
    (Units.map (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype (toUnits SU2Rep.rotJ))
    SU2Rep.rotJ.2 (SU2Rep.rotJ⁻¹).2 (fun Q w => ?_) i
  refine (halfTurnConnection_apply _ _ Q w).trans ?_
  rw [← inv_rotJ_mul_diag_mul_rotJ, ← smul_mul_assoc, ← mul_smul_comm]
  exact congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (SU2Rep.rotJ⁻¹).1 * X * SU2Rep.rotJ.1)
    (halfTurnConnection_apply _ _ Q w).symm

/-- **A class which is not its own negative.** For `SU(2)` on the half-turn manifold with its
flat metric, the spectral flow modulo eight of the trivial connection is two, the class of `-6`:
nothing flows along the constant path, and the eigenvalue zero of the operator has the
multiplicity six.  The classes `2` and `6` differ, so this value is sensitive to the sign with
which the eigenvalue zero is counted at the end of the path. -/
theorem isSpectralFlow_trivial_halfTurn :
    IsSpectralFlow HalfTurn.metric HalfTurn.orientation
      (Connection.trivial (𝓡 3) HalfTurn (Matrix.specialUnitaryGroup (Fin 2) ℂ)) 2 := by
  have h0 := halfTurnConnection_zero_smul (!![Complex.I, 0; 0, -Complex.I] :
    Matrix (Fin 2) (Fin 2) ℂ) diag_mem_lieAlgebra_specialUnitaryGroup
  refine ⟨0, ?_, ?_⟩
  · simp only [Connection.smul_trivial]
    rw [← h0]
    refine SpectralFlow.isSpectralFlow_constant zero_le_one (a := 3) (by norm_num)
      (eigenspace_halfTurn_diag_eq_bot (by simp) (by norm_num))
      (eigenspace_halfTurn_diag_eq_bot (by simp) (by norm_num)) ?_
    rw [spectralSubspace_halfTurn_diag (t := 0) (by simp), eigenspace_halfTurn_diag_zero]
    exact LinearMap.finiteDimensional_range _
  · rw [eigenCount_zero_trivial_halfTurn]
    decide

/-- **Flow, multiplicities and class.** There is a compact three-manifold with a Riemannian
metric, an orientation and a flat `SU(2)`-connection `A` for which the operators along the path
`t ↦ t • A` have the spectral flow `-2`, the eigenvalue zero has the multiplicity two for the
operator of `A` and six for that of the trivial connection, and the spectral flow modulo eight
is four, the class of `-2 - 2`, and no other class: not six, the class of `-2`, and not zero,
the class of `-2 + 2` and of `-2 - 6`. -/
theorem exists_isFlat_isSpectralFlow_four_of_count :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M)
      (_ : ChartedSpace E3 M) (_ : IsManifold 𝓘(ℝ, E3) ∞ M)
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x))
      (o : Manifold.Orientation 𝓘(ℝ, E3) M)
      (A : Connection 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      A.IsFlat ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 (-2) ∧
      SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} = 2 ∧
      SpectralFlow.eigenCount (oddSignatureOperator
        (Connection.trivial 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) g o) {0} = 6 ∧
      ∀ i : ZMod 8, IsSpectralFlow g o A i ↔ i = 4 := by
  refine ⟨HalfTurn, inferInstance, inferInstance, inferInstance, inferInstance,
    HalfTurn.metric, HalfTurn.orientation,
    halfTurnConnection _ diag_mem_lieAlgebra_specialUnitaryGroup,
    isFlat_halfTurnConnection _ _, ?_, eigenCount_zero_halfTurn_diag,
    eigenCount_zero_trivial_halfTurn, isSpectralFlow_halfTurnConnection_diag_iff⟩
  simp only [smul_halfTurnConnection]
  exact IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn

/-- **A closed flat three-manifold with spectral flow four.** There is a compact three-manifold
`M`, the quotient of `ℝ³` by the translations by `ℤ³` and the screw motion
`(x, y, z) ↦ (x + 1/2, -y, -z)`, with a Riemannian metric, an orientation and a flat
`SU(2)`-connection `A`, which pulls back to `diag(i, -i) dx₀` on `ℝ³`, whose spectral flow
modulo eight is four and no other class, while that of the trivial connection is two, the class
of `-6`.  On the three-torus every class is its own negative; here that of the trivial
connection is not. -/
theorem exists_isFlat_isSpectralFlow_four :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M)
      (_ : ChartedSpace E3 M) (_ : IsManifold 𝓘(ℝ, E3) ∞ M) (π : E3 → M)
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x))
      (o : Manifold.Orientation 𝓘(ℝ, E3) M)
      (A : Connection 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      Function.Surjective π ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ π ∧
      (∀ x y : E3, π x = π y ↔ (∀ i, ∃ n : ℤ, y i - x i = n) ∨
        ((∃ n : ℤ, y 0 - x 0 - 1 / 2 = n) ∧ (∃ n : ℤ, y 1 + x 1 = n) ∧
          ∃ n : ℤ, y 2 + x 2 = n)) ∧
      (∀ z v : E3, A (π z) ![mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) π z v] =
        v 0 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      A.IsFlat ∧ (∀ i : ZMod 8, IsSpectralFlow g o A i ↔ i = 4) ∧
      IsSpectralFlow g o
        (Connection.trivial 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) 2 :=
  ⟨HalfTurn, inferInstance, inferInstance, inferInstance, inferInstance, HalfTurn.proj,
    HalfTurn.metric, HalfTurn.orientation,
    halfTurnConnection _ diag_mem_lieAlgebra_specialUnitaryGroup,
    HalfTurn.proj_surjective, HalfTurn.isLocalDiffeomorph_proj ∞,
    fun _ _ => HalfTurn.proj_eq_proj_iff_exists,
    fun z v => congrArg (· • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
      ((HalfTurn.isDeckLinear_mfderiv_proj z).apply_zero v),
    isFlat_halfTurnConnection _ _, isSpectralFlow_halfTurnConnection_diag_iff,
    isSpectralFlow_trivial_halfTurn⟩

/-- The integers counted along the paths of the two flat `SU(2)`-connections of these tests on
the half-turn manifold, for both orientations: `0` and `0` for the trivial connection, `-2` and
`-2` for `diag(i, -i) dx₀`. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn_neg_orientation :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • Connection.trivial (𝓡 3) HalfTurn (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HalfTurn.metric HalfTurn.orientation) 0 1 0 ∧
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • Connection.trivial (𝓡 3) HalfTurn (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HalfTurn.metric (-HalfTurn.orientation)) 0 1 0 ∧
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup)
      HalfTurn.metric HalfTurn.orientation) 0 1 (-2) ∧
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup)
      HalfTurn.metric (-HalfTurn.orientation)) 0 1 (-2) := by
  obtain ⟨n, hn, hclass⟩ := isSpectralFlow_trivial_halfTurn
  have hn0 : n = 0 := by
    simp only [Connection.smul_trivial] at hn
    exact hn.eq_zero_of_constant
  subst hn0
  have hdiag : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup)
      HalfTurn.metric HalfTurn.orientation) 0 1 (-2) := by
    simp only [smul_halfTurnConnection]
    exact IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn
  refine ⟨hn, ?_, hdiag, ?_⟩
  · have h := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_neg hn
    simp only [eigenCount_zero_trivial_halfTurn] at h
    simp only [IsSpectralFlow.oddSignatureOperator_neg_orientation]
    convert h using 1
    norm_num
  · have h := IsSpectralFlow.oddSignatureOperator_isSpectralFlow_neg hdiag
    simp only [eigenCount_zero_trivial_halfTurn, eigenCount_zero_halfTurn_diag] at h
    simp only [IsSpectralFlow.oddSignatureOperator_neg_orientation]
    convert h using 1
    norm_num

/-- **No other rule makes the exponent odd.** Let a rule for the eigenvalue zero take off `c`
times its multiplicity at `A` and add `c'` times its multiplicity at the trivial connection.
If, for the flat `SU(2)`-connections on the half-turn manifold, the integer `2 I + h_A + h_θ` of
this rule changes sign when the orientation is reversed, then `c = 1` and `c' = 0`: the rule is
that of the definition.  The trivial connection gives `c = c' + 1` and the connection
`diag(i, -i) dx₀` gives `c = 3 c' + 1`. -/
theorem eq_one_and_eq_zero_of_phaseExponent_neg_orientation (c c' : ℤ)
    (h : ∀ (A : Connection (𝓡 3) HalfTurn (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (n n' : ℤ),
      A.IsFlat →
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        HalfTurn.metric HalfTurn.orientation) 0 1 n →
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        HalfTurn.metric (-HalfTurn.orientation)) 0 1 n' →
      IsSpectralFlow.phaseExponent c c' HalfTurn.metric (-HalfTurn.orientation) A n' =
        -IsSpectralFlow.phaseExponent c c' HalfTurn.metric HalfTurn.orientation A n) :
    c = 1 ∧ c' = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn_neg_orientation
  have e1 := h _ 0 0 ConnectionSanity.isFlat_trivial h1 h2
  have e2 := h _ (-2) (-2) (isFlat_halfTurnConnection _ _) h3 h4
  unfold IsSpectralFlow.phaseExponent at e1 e2
  simp only [IsSpectralFlow.oddSignatureOperator_neg_orientation,
    SpectralFlow.eigenCount_neg_singleton_zero, eigenCount_zero_trivial_halfTurn,
    eigenCount_zero_halfTurn_diag] at e1 e2
  push_cast at e1 e2
  constructor <;> linarith

end HalfTurnSU2

/-! ### The Hantzsche–Wendt manifold -/

section HantzscheWendt

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

open scoped Bundle in
/-- On the Hantzsche–Wendt manifold, the quotient of `ℝ³` by the translations by `ℤ³` and the
screw motions `(x, y, z) ↦ (x + 1/2, -y + 1/2, -z)` and `(x, y, z) ↦ (-x, y + 1/2, -z + 1/2)`,
the Hodge star commutes with the pull-back to `ℝ³`. -/
theorem pullback_hodgeStar_hantzscheWendt {k l : ℕ}
    (η : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] 𝔸) :
    HantzscheWendt.pullback
        (Manifold.hodgeStar HantzscheWendt.metric HantzscheWendt.orientation l η) =
      Manifold.hodgeStar (Manifold.flatMetric (EuclideanSpace ℝ (Fin 3)))
        (Manifold.Orientation.euclidean 3) l (HantzscheWendt.pullback η) := by
  funext z
  let _ : Bundle.RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x) :=
    ⟨(Manifold.flatMetric (EuclideanSpace ℝ (Fin 3))).toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace (𝓡 3) z) = finrank ℝ (EuclideanSpace ℝ (Fin 3))) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have key : ∀ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HantzscheWendt.IsDeckLinear L → ∀ α : TangentSpace (𝓡 3) z [⋀^Fin k]→L[ℝ] 𝔸,
      (((Manifold.Orientation.euclidean 3).toFun z).hodgeStar l α).compContinuousLinearMap L =
        ((Manifold.Orientation.euclidean 3).toFun z).hodgeStar l
          (α.compContinuousLinearMap L) := by
    rintro L ⟨g, rfl⟩ α
    let φ : TangentSpace (𝓡 3) z ≃ₗᵢ[ℝ] TangentSpace (𝓡 3) z :=
      LinearEquiv.isometryOfInner (HantzscheWendt.rot g).toLinearEquiv
        (fun u v => (HantzscheWendt.rot g).inner_map_map u v)
    exact _root_.Orientation.hodgeStar_compContinuousLinearMap _ φ
      (by
        change 0 < LinearMap.det
          ((HantzscheWendt.rot g).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
        rw [HantzscheWendt.det_rot]
        exact one_pos) α
  exact key _ (HantzscheWendt.isDeckLinear_mfderiv_proj z) (η (HantzscheWendt.proj z))

/-- On the Hantzsche–Wendt manifold the Hodge star commutes with the pull-back to the
three-torus along the four-fold cover. -/
theorem toTorus_hodgeStar_hantzscheWendt {k l : ℕ}
    (η : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] 𝔸) :
    HantzscheWendt.toTorus
        (Manifold.hodgeStar HantzscheWendt.metric HantzscheWendt.orientation l η) =
      Manifold.hodgeStar (FlatTorus.metric 3) (FlatTorus.orientation 3) l
        (HantzscheWendt.toTorus η) := by
  apply FlatTorus.pullback_injective
  rw [HantzscheWendt.pullback_toTorus, pullback_hodgeStar_hantzscheWendt,
    Manifold.FlatTorus.pullback_hodgeStar, HantzscheWendt.pullback_toTorus]

/-- On the Hantzsche–Wendt manifold the Hodge star of a smooth form is smooth. -/
theorem isSmoothForm_hodgeStar_hantzscheWendt {k l : ℕ}
    {η : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] 𝔸}
    (h : Manifold.IsSmoothForm (𝓡 3) η) :
    Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar HantzscheWendt.metric HantzscheWendt.orientation l η) := by
  rw [HantzscheWendt.isSmoothForm_iff, pullback_hodgeStar_hantzscheWendt]
  have h1 : Manifold.IsSmoothForm (𝓡 3) (HantzscheWendt.pullback η) :=
    (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := k) _).mpr
      ((HantzscheWendt.isSmoothForm_iff η).mp h)
  exact (Manifold.isSmoothForm_self_iff (E := EuclideanSpace ℝ (Fin 3)) (V := 𝔸) (k := l) _).mp
    (h1.hodgeStar_flat _)

/-- On the Hantzsche–Wendt manifold the domain of the operator consists of all pairs of a smooth
one-form and a smooth three-form with values in the Lie algebra. -/
theorem Connection.mem_domain_oddSignatureOperator_hantzscheWendt
    {A : Connection (𝓡 3) HantzscheWendt G}
    {p : ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ (oddSignatureOperator A HantzscheWendt.metric HantzscheWendt.orientation).domain ↔
      p.1 ∈ lieAlgebraForms (𝓡 3) HantzscheWendt G 1 ∧
        p.2 ∈ lieAlgebraForms (𝓡 3) HantzscheWendt G 3 := by
  constructor
  · intro h
    exact ⟨h.1.1, h.1.2⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3⟩,
      ⟨isSmoothForm_hodgeStar_hantzscheWendt h1.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h1.2 x) v⟩,
      ⟨isSmoothForm_hodgeStar_hantzscheWendt h3.1,
        fun x v => Manifold.hodgeStar_apply_mem _ _ _ (h3.2 x) v⟩⟩

/-- A form on the Hantzsche–Wendt manifold is a smooth form with values in the Lie algebra if
and only if its pull-back to the three-torus is. -/
theorem toTorus_mem_lieAlgebraForms_hantzscheWendt_iff {k : ℕ}
    {η : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin k]→L[ℝ] 𝔸} :
    HantzscheWendt.toTorus η ∈ lieAlgebraForms (𝓡 3) (FlatTorus 3) G k ↔
      η ∈ lieAlgebraForms (𝓡 3) HantzscheWendt G k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(HantzscheWendt.isSmoothForm_toTorus_iff η).mp h1, fun Q w => ?_⟩
    obtain ⟨z, rfl⟩ := HantzscheWendt.proj_surjective Q
    have h3 := HantzscheWendt.apply_eq_pullback_apply η z w
    rw [← HantzscheWendt.toTorus_apply_proj] at h3
    rw [h3]
    exact h2 _ _
  · rintro ⟨h1, h2⟩
    exact ⟨(HantzscheWendt.isSmoothForm_toTorus_iff η).mpr h1, fun q v => h2 _ _⟩

/-- The pull-back to the three-torus of a pair of a one-form and a three-form on the
Hantzsche–Wendt manifold, as a linear map. -/
noncomputable def hantzscheWendtToTorus :
    (((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)) →ₗ[ℝ]
    (((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 3]→L[ℝ] 𝔸)) where
  toFun p := (HantzscheWendt.toTorus p.1, HantzscheWendt.toTorus p.2)
  map_add' _ _ := Prod.ext (HantzscheWendt.toTorus_add _ _) (HantzscheWendt.toTorus_add _ _)
  map_smul' _ _ := Prod.ext (HantzscheWendt.toTorus_smul _ _) (HantzscheWendt.toTorus_smul _ _)

/-- The components of the pull-back of a pair. -/
theorem hantzscheWendtToTorus_apply
    (p : ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)) :
    hantzscheWendtToTorus p = (HantzscheWendt.toTorus p.1, HantzscheWendt.toTorus p.2) :=
  rfl

/-- A pair of forms on the Hantzsche–Wendt manifold is determined by its pull-back to the
torus. -/
theorem hantzscheWendtToTorus_injective :
    Function.Injective (hantzscheWendtToTorus (𝔸 := 𝔸)) := by
  intro p p' h
  exact Prod.ext (HantzscheWendt.toTorus_injective (congrArg Prod.fst h))
    (HantzscheWendt.toTorus_injective (congrArg Prod.snd h))

/-- A pair of forms on the Hantzsche–Wendt manifold lies in the domain of the operator of the
trivial connection if and only if its pull-back to the torus lies in the domain of the operator
of the trivial connection of the torus. -/
theorem hantzscheWendtToTorus_mem_domain_iff
    {p : ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    hantzscheWendtToTorus p ∈ (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain ↔
      p ∈ (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation).domain := by
  rw [Connection.mem_domain_oddSignatureOperator_flatTorus,
    Connection.mem_domain_oddSignatureOperator_hantzscheWendt, hantzscheWendtToTorus_apply,
    toTorus_mem_lieAlgebraForms_hantzscheWendt_iff,
    toTorus_mem_lieAlgebraForms_hantzscheWendt_iff]

/-- **The operator on the Hantzsche–Wendt manifold and on the torus.** The operator of the
trivial connection on the Hantzsche–Wendt manifold commutes with the pull-back to the
three-torus: the pull-back of its value on `(a, b)` is the value on the pull-back of `(a, b)` of
the operator of the trivial connection on the flat three-torus. -/
theorem hantzscheWendtToTorus_oddSignatureOperator
    (p : (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
      HantzscheWendt.metric HantzscheWendt.orientation).domain) :
    hantzscheWendtToTorus (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation p) =
      oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G) (FlatTorus.metric 3)
        (FlatTorus.orientation 3)
        ⟨hantzscheWendtToTorus p.1, hantzscheWendtToTorus_mem_domain_iff.mpr p.2⟩ := by
  have ha : Manifold.IsSmoothForm (𝓡 3) p.1.1 := p.2.1.1.1
  have hb : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar HantzscheWendt.metric HantzscheWendt.orientation 0 p.1.2) :=
    p.2.2.2.1
  have ha2 : Manifold.IsSmoothForm (𝓡 3)
      (Manifold.hodgeStar HantzscheWendt.metric HantzscheWendt.orientation 2 p.1.1) :=
    p.2.2.1.1
  rw [IsSpectralFlow.oddSignatureOperator_trivial_apply,
    IsSpectralFlow.oddSignatureOperator_trivial_apply, hantzscheWendtToTorus_apply]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [HantzscheWendt.toTorus_sub, toTorus_hodgeStar_hantzscheWendt,
      HantzscheWendt.toTorus_extDeriv ha, HantzscheWendt.toTorus_extDeriv hb,
      toTorus_hodgeStar_hantzscheWendt]
    rfl
  · dsimp only
    rw [HantzscheWendt.toTorus_extDeriv ha2, toTorus_hodgeStar_hantzscheWendt]
    rfl

/-- A pair of forms on the Hantzsche–Wendt manifold is an eigenvector for `μ` of the operator of
the trivial connection if and only if its pull-back to the three-torus is an eigenvector for `μ`
of the operator of the trivial connection of the torus. -/
theorem mem_eigenspace_hantzscheWendt_iff {μ : ℝ}
    {p : ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)} :
    p ∈ SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) μ ↔
      hantzscheWendtToTorus p ∈ SpectralFlow.eigenspace
        (oddSignatureOperator (Connection.trivial (𝓡 3) (FlatTorus 3) G)
          (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ := by
  rw [SpectralFlow.mem_eigenspace, SpectralFlow.mem_eigenspace]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hantzscheWendtToTorus_mem_domain_iff.mpr hp, ?_⟩
    rw [← hantzscheWendtToTorus_oddSignatureOperator ⟨p, hp⟩, h, map_smul]
  · rintro ⟨hp, h⟩
    have hp' := hantzscheWendtToTorus_mem_domain_iff.mp hp
    refine ⟨hp', hantzscheWendtToTorus_injective ?_⟩
    rw [hantzscheWendtToTorus_oddSignatureOperator ⟨p, hp'⟩, map_smul]
    exact h

/-- **Eigenvectors on the Hantzsche–Wendt manifold.** Let `(a, b)` be an eigenvector, for a real
number `μ` with `|μ| < 2π`, of the operator of the trivial connection on the Hantzsche–Wendt
manifold.  Then `a = 0`, the coefficient `b (e₀, e₁, e₂)` is constant, and `(a, b) = 0` if
`μ ≠ 0`.  The pull-back of `(a, b)` to the torus has constant coefficients, and each of the
three coefficients of `a` is reversed by one of the screw motions: the manifold has no harmonic
one-form but zero. -/
theorem eq_zero_of_mem_eigenspace_hantzscheWendt {μ : ℝ} (hμ : |μ| < 2 * Real.pi)
    {p : ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) ×
      ((Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸)}
    (hp : p ∈ SpectralFlow.eigenspace (oddSignatureOperator
      (Connection.trivial (𝓡 3) HantzscheWendt G)
      HantzscheWendt.metric HantzscheWendt.orientation) μ) :
    p.1 = 0 ∧
      (∀ x y : EuclideanSpace ℝ (Fin 3),
        HantzscheWendt.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] =
          HantzscheWendt.pullback p.2 y ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1]) ∧
      (μ ≠ 0 → p = 0) := by
  have hp' := mem_eigenspace_hantzscheWendt_iff.mp hp
  obtain ⟨⟨hca, hcb⟩, hz⟩ := eq_const_of_mem_eigenspace_flatTorus hμ hp'
  have hpb1 : FlatTorus.pullback (hantzscheWendtToTorus p).1 = HantzscheWendt.pullback p.1 :=
    HantzscheWendt.pullback_toTorus p.1
  have hpb2 : FlatTorus.pullback (hantzscheWendtToTorus p).2 = HantzscheWendt.pullback p.2 :=
    HantzscheWendt.pullback_toTorus p.2
  rw [hpb1] at hca
  rw [hpb2] at hcb
  have hzero : ∀ (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3)),
      HantzscheWendt.pullback p.1 z ![EuclideanSpace.single i (1 : ℝ)] = 0 := by
    intro i z
    obtain ⟨g, hg⟩ : ∃ g : ZMod 2 × ZMod 2, FlatTorus.kleinSign g i ≠ 0 := by
      fin_cases i
      · exact ⟨(0, 1), by decide⟩
      · exact ⟨(1, 0), by decide⟩
      · exact ⟨(1, 0), by decide⟩
    have h2 := DFunLike.congr_fun (HantzscheWendt.pullback_screw p.1 g z)
      ![EuclideanSpace.single i (1 : ℝ)]
    have hrot : (fun j : Fin 1 => (HantzscheWendt.rot g).toContinuousLinearEquiv
        (![EuclideanSpace.single i (1 : ℝ)] j)) =
        fun j : Fin 1 => (fun _ : Fin 1 => (-1 : ℝ)) j • ![EuclideanSpace.single i (1 : ℝ)] j := by
      funext j
      fin_cases j
      ext m
      change HantzscheWendt.rot g (EuclideanSpace.single i (1 : ℝ)) m =
        ((-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) m
      rw [HantzscheWendt.rot_apply]
      by_cases hm : m = i
      · subst hm
        simp [hg]
      · simp [hm]
    have h3 : HantzscheWendt.pullback p.1 (HantzscheWendt.screw g z)
        (fun j : Fin 1 => (HantzscheWendt.rot g).toContinuousLinearEquiv
          (![EuclideanSpace.single i (1 : ℝ)] j)) =
        HantzscheWendt.pullback p.1 z ![EuclideanSpace.single i (1 : ℝ)] := h2
    rw [hrot, ContinuousAlternatingMap.map_smul_univ] at h3
    have h4 : HantzscheWendt.pullback p.1 (HantzscheWendt.screw g z)
        ![EuclideanSpace.single i (1 : ℝ)] =
        HantzscheWendt.pullback p.1 z ![EuclideanSpace.single i (1 : ℝ)] := hca i _ _
    rw [h4] at h3
    have h5 : (2 : ℝ) • HantzscheWendt.pullback p.1 z ![EuclideanSpace.single i (1 : ℝ)] = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h3]
      simp
    exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
  refine ⟨?_, hcb, fun hμ0 => hantzscheWendtToTorus_injective ((hz hμ0).trans (map_zero _).symm)⟩
  apply HantzscheWendt.pullback_injective
  rw [HantzscheWendt.pullback_zero]
  funext z
  refine ContinuousAlternatingMap.ext_one_form
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun i => ?_
  rw [Manifold.euclidean_three_basis]
  exact hzero i z

/-- On the Hantzsche–Wendt manifold the operator of the trivial connection has no eigenvalue `μ`
with `0 < |μ| < 2π`. -/
theorem eigenspace_oddSignatureOperator_trivial_hantzscheWendt_eq_bot {μ : ℝ} (hμ0 : μ ≠ 0)
    (hμ : |μ| < 2 * Real.pi) :
    SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
      HantzscheWendt.metric HantzscheWendt.orientation) μ = ⊥ :=
  eq_bot_iff.mpr fun _ hp =>
    (Submodule.mem_bot ℝ).mpr ((eq_zero_of_mem_eigenspace_hantzscheWendt hμ hp).2.2 hμ0)

/-- The three-form `e dx₀ ∧ dx₁ ∧ dx₂` on the Hantzsche–Wendt manifold, with the constant
coefficient `e` in the algebra: the Hodge star of the constant function `e`. -/
noncomputable def hantzscheWendtThreeForm (e : 𝔸) :
    (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 3]→L[ℝ] 𝔸 :=
  Manifold.hodgeStar HantzscheWendt.metric HantzscheWendt.orientation 3
    (fun _ : HantzscheWendt =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e)

/-- The pull-back to the torus of the three-form `e dx₀ ∧ dx₁ ∧ dx₂` on the Hantzsche–Wendt
manifold is the three-form `e dx₀ ∧ dx₁ ∧ dx₂` of the torus. -/
theorem toTorus_hantzscheWendtThreeForm (e : 𝔸) :
    HantzscheWendt.toTorus (hantzscheWendtThreeForm e) = constantThreeForm e :=
  (toTorus_hodgeStar_hantzscheWendt (l := 3) (fun _ : HantzscheWendt =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0) e)).trans rfl

/-- On the Hantzsche–Wendt manifold the pairs `(0, e dx₀ ∧ dx₁ ∧ dx₂)` with a constant
coefficient `e` in the Lie algebra are in the kernel of the operator of the trivial
connection. -/
theorem hantzscheWendtThreeForm_mem_eigenspace_zero {e : 𝔸}
    (he : e ∈ Submodule.span ℝ (lieAlgebra G)) :
    ((0 : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸),
        hantzscheWendtThreeForm e) ∈
      SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0 := by
  rw [mem_eigenspace_hantzscheWendt_iff, hantzscheWendtToTorus_apply,
    toTorus_hantzscheWendtThreeForm]
  have h0 : HantzscheWendt.toTorus
      (0 : (Q : HantzscheWendt) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] 𝔸) =
      constantOneForm (0 : Fin 3 → 𝔸) := by
    refine Eq.trans ?_ (congrArg Prod.fst (map_zero (constantPair (𝔸 := 𝔸)))).symm
    funext q
    exact congrFun HantzscheWendt.pullback_zero _
  rw [h0]
  exact constant_mem_eigenspace_zero_flatTorus (fun i => zero_mem _) he

/-- **The kernel on the Hantzsche–Wendt manifold.** For a group `G` in a finite-dimensional
algebra, the kernel of the operator of the trivial connection on the Hantzsche–Wendt manifold
is isomorphic to the Lie algebra of `G`: it consists of the pairs `(0, e dx₀ ∧ dx₁ ∧ dx₂)` with a
constant coefficient `e` in the Lie algebra, and the isomorphism takes a pair `(a, b)` to the
coefficient of `b`. -/
theorem exists_eigenspace_zero_hantzscheWendt_equiv :
    ∃ φ : SpectralFlow.eigenspace (oddSignatureOperator
        (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0 ≃ₗ[ℝ]
      Submodule.span ℝ (lieAlgebra G),
      ∀ p, (φ p : 𝔸) = HantzscheWendt.pullback p.1.2 0
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] := by
  have hmem : ∀ p ∈ SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0,
      p.2 ∈ lieAlgebraForms (𝓡 3) HantzscheWendt G 3 := fun p hp =>
    (Connection.mem_domain_oddSignatureOperator_hantzscheWendt.mp
      (SpectralFlow.eigenspace_le _ _ hp)).2
  let ev : SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0 →ₗ[ℝ]
      Submodule.span ℝ (lieAlgebra G) :=
    { toFun := fun p =>
        ⟨HantzscheWendt.pullback p.1.2 0 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1], (hmem p.1 p.2).2 _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨p, hp⟩ h0
    obtain ⟨h1, hc, -⟩ := eq_zero_of_mem_eigenspace_hantzscheWendt (μ := 0)
      (by simpa using Real.pi_pos) hp
    have h2 : HantzscheWendt.pullback p.2 0 ![EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = 0 := congrArg Subtype.val h0
    apply Subtype.ext
    refine Prod.ext h1 ?_
    change p.2 = 0
    apply HantzscheWendt.pullback_injective
    rw [HantzscheWendt.pullback_zero]
    funext z
    refine ContinuousAlternatingMap.ext_three_form
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ?_
    rw [Manifold.euclidean_three_basis, Manifold.euclidean_three_basis,
      Manifold.euclidean_three_basis]
    exact (hc z 0).trans h2
  have hsurj : Function.Surjective ev := by
    rintro ⟨e, he⟩
    refine ⟨⟨(0, hantzscheWendtThreeForm e), hantzscheWendtThreeForm_mem_eigenspace_zero he⟩,
      Subtype.ext ?_⟩
    change HantzscheWendt.pullback (hantzscheWendtThreeForm e) 0
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] = e
    rw [← HantzscheWendt.toTorus_apply_proj, toTorus_hantzscheWendtThreeForm]
    exact constantThreeForm_apply e _
  exact ⟨LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- For a group `G` in a finite-dimensional algebra, the kernel of the operator of the trivial
connection on the Hantzsche–Wendt manifold has the dimension of the Lie algebra of `G`. -/
theorem finrank_eigenspace_zero_hantzscheWendt :
    finrank ℝ (SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0) =
      finrank ℝ (Submodule.span ℝ (lieAlgebra G)) := by
  obtain ⟨φ, -⟩ := exists_eigenspace_zero_hantzscheWendt_equiv (G := G)
  exact φ.finrank_eq

/-- **Nothing flows for the trivial connection of the Hantzsche–Wendt manifold.** For a group
`G` of matrices in a finite-dimensional algebra, the operators along the path of the trivial
connection have the spectral flow zero: the path is constant, and the operator has the
eigenvalue zero, with a kernel of finite dimension, and no other eigenvalue of absolute value
less than `2π`; so one is a gap level. -/
theorem IsSpectralFlow.oddSignatureOperator_isSpectralFlow_trivial_hantzscheWendt
    [FiniteDimensional ℝ 𝔸] (G : Submonoid 𝔸) :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • Connection.trivial (𝓡 3) HantzscheWendt G)
      HantzscheWendt.metric HantzscheWendt.orientation) 0 1 0 := by
  have h2π : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hspec : SpectralFlow.spectralSubspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) (Set.Icc (-1) 1) ≤
      SpectralFlow.eigenspace (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0 :=
    iSup₂_le fun μ hμ => by
      by_cases h0 : μ = 0
      · rw [h0]
      · rw [eigenspace_oddSignatureOperator_trivial_hantzscheWendt_eq_bot h0
          (lt_of_le_of_lt (abs_le.mpr hμ) h2π)]
        exact bot_le
  obtain ⟨φ, -⟩ := exists_eigenspace_zero_hantzscheWendt_equiv (G := G)
  have hfin : FiniteDimensional ℝ (SpectralFlow.eigenspace
      (oddSignatureOperator (Connection.trivial (𝓡 3) HantzscheWendt G)
        HantzscheWendt.metric HantzscheWendt.orientation) 0) :=
    LinearEquiv.finiteDimensional φ.symm
  simp only [Connection.smul_trivial]
  exact SpectralFlow.isSpectralFlow_constant zero_le_one one_pos
    (eigenspace_oddSignatureOperator_trivial_hantzscheWendt_eq_bot one_ne_zero
      (by simpa using h2π))
    (eigenspace_oddSignatureOperator_trivial_hantzscheWendt_eq_bot (by norm_num)
      (by simpa using h2π))
    (Submodule.finiteDimensional_of_le hspec)

/-- **The Hantzsche–Wendt manifold.** On this closed flat three-manifold, with its flat metric
and any group `G` of matrices in a finite-dimensional algebra, the spectral flow modulo eight of
the trivial connection is the class of minus the dimension of the Lie algebra of `G`: nothing
flows along the constant path, and the eigenvalue zero of the operator, whose eigenvectors are
the pairs `(0, e dx₀ ∧ dx₁ ∧ dx₂)` with `e` in the Lie algebra, counts as negative at the end of
the path. -/
theorem isSpectralFlow_trivial_hantzscheWendt [FiniteDimensional ℝ 𝔸] (G : Submonoid 𝔸) :
    IsSpectralFlow HantzscheWendt.metric HantzscheWendt.orientation
      (Connection.trivial (𝓡 3) HantzscheWendt G)
      (-((finrank ℝ (Submodule.span ℝ (lieAlgebra G)) : ℕ) : ZMod 8)) := by
  refine ⟨0, IsSpectralFlow.oddSignatureOperator_isSpectralFlow_trivial_hantzscheWendt G, ?_⟩
  rw [eigenCount_singleton, finrank_eigenspace_zero_hantzscheWendt]
  push_cast
  ring

end HantzscheWendt

section HantzscheWendtSU2

open Manifold

open scoped Matrix.Norms.L2Operator

/-- For `SU(2)` on the Hantzsche–Wendt manifold, the eigenvalue zero of the operator of the
trivial connection has the multiplicity three, the dimension of `su(2)`: its eigenvectors are
the pairs `(0, e dx₀ ∧ dx₁ ∧ dx₂)` with a constant coefficient `e` in `su(2)`. -/
theorem eigenCount_zero_trivial_hantzscheWendt :
    SpectralFlow.eigenCount (oddSignatureOperator
      (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HantzscheWendt.metric HantzscheWendt.orientation) {0} = 3 := by
  rw [eigenCount_singleton, finrank_eigenspace_zero_hantzscheWendt,
    span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2]

/-- **The Hantzsche–Wendt manifold for `SU(2)`.** On this closed flat three-manifold the
spectral flow modulo eight of the trivial `SU(2)`-connection is five, the class of `-3`, and no
other class: nothing flows along the constant path, and the eigenvalue zero of the operator has
the multiplicity three, with no one-form among its eigenvectors. -/
theorem isSpectralFlow_trivial_hantzscheWendt_iff (i : ZMod 8) :
    IsSpectralFlow HantzscheWendt.metric HantzscheWendt.orientation
      (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔
      i = 5 := by
  have h := isSpectralFlow_trivial_hantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ)
  have h5 : (-((3 : ℕ) : ZMod 8)) = 5 := by decide
  rw [span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2, h5] at h
  exact ⟨fun hi => hi.unique h, fun hi => hi ▸ h⟩

/-- **An example with `H¹ = 0`.** On the Hantzsche–Wendt manifold the cohomology of degree one
of the trivial `SU(2)`-connection vanishes and that of degree zero has dimension three, the
eigenvalue zero of the operator of the trivial connection has the multiplicity three, the sum
of the two dimensions, and the spectral flow modulo eight of the trivial connection is five and
no other class. -/
theorem finrank_twistedCohomology_trivial_hantzscheWendt :
    finrank ℝ ((Connection.trivial (𝓡 3) HantzscheWendt
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) = 0 ∧
    finrank ℝ ((Connection.trivial (𝓡 3) HantzscheWendt
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 0) = 3 ∧
    SpectralFlow.eigenCount (oddSignatureOperator
      (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HantzscheWendt.metric HantzscheWendt.orientation) {0} = 3 ∧
    ∀ i : ZMod 8, IsSpectralFlow HantzscheWendt.metric HantzscheWendt.orientation
      (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔
      i = 5 := by
  have h1 := subsingleton_twistedCohomology_one_trivial_hantzscheWendt
    (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
  exact ⟨Module.finrank_zero_of_subsingleton, TwistedCohomologySanity.finrank_zero_trivial_su2,
    eigenCount_zero_trivial_hantzscheWendt, isSpectralFlow_trivial_hantzscheWendt_iff⟩

/-- **The rule at the trivial connection, where `H¹ = 0`.** Let a rule for the eigenvalue zero
take off `c` times its multiplicity at `A` and add `c'` times its multiplicity at the trivial
connection, with `c` and `c'` equal to zero or one: the four rules that count an eigenvalue
zero as non-negative or as negative at each end of the path.  On the Hantzsche–Wendt manifold,
where the eigenvalue zero of the operator of the trivial `SU(2)`-connection has the
multiplicity three as on the three-sphere, the integer `2 I + h_θ + h_θ` of the trivial
connection is divisible by eight, so that the trivial connection enters the formula of the
source with the phase `exp(-2πi (2 I + h_θ + h_θ) / 8) = 1`, for the rule of the definition,
`c = 1` and `c' = 0`, and for no other of the four. -/
theorem eight_dvd_phaseExponent_trivial_hantzscheWendt_iff {c c' : ℤ} (hc : c = 0 ∨ c = 1)
    (hc' : c' = 0 ∨ c' = 1) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HantzscheWendt.metric HantzscheWendt.orientation) 0 1 n) :
    (8 : ℤ) ∣ IsSpectralFlow.phaseExponent c c' HantzscheWendt.metric HantzscheWendt.orientation
      (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ)) n ↔
        c = 1 ∧ c' = 0 := by
  have h0 : n = 0 := hn.unique
    (IsSpectralFlow.oddSignatureOperator_isSpectralFlow_trivial_hantzscheWendt _)
  subst h0
  unfold IsSpectralFlow.phaseExponent
  rw [eigenCount_zero_trivial_hantzscheWendt]
  omega

/-- **The constant of the source at the trivial connection, where `H¹ = 0`.** On the
Hantzsche–Wendt manifold the first Betti number, a third of the dimension of the cohomology of
degree one of the trivial `SU(2)`-connection, is zero, and the eigenvalue zero of the operator
of the trivial connection has the multiplicity three, as on the three-sphere.  There the
constant of the source times the factor of the trivial connection is `1` for the rule of the
definition, `c = 1` and `c' = 0`, and for no other of the four rules. -/
theorem sourcePhase_trivial_hantzscheWendt_eq_one_iff {c c' : ℤ} (hc : c = 0 ∨ c = 1)
    (hc' : c' = 0 ∨ c' = 1) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator
      (t • Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      HantzscheWendt.metric HantzscheWendt.orientation) 0 1 n) :
    IsSpectralFlow.sourcePhase
        (finrank ℝ ((Connection.trivial (𝓡 3) HantzscheWendt
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).twistedCohomology 1) / 3)
        (n - c * SpectralFlow.eigenCount (oddSignatureOperator
            (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
            HantzscheWendt.metric HantzscheWendt.orientation) {0} +
          c' * SpectralFlow.eigenCount (oddSignatureOperator
            (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
            HantzscheWendt.metric HantzscheWendt.orientation) {0})
        (SpectralFlow.eigenCount (oddSignatureOperator
          (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ))
          HantzscheWendt.metric HantzscheWendt.orientation) {0}) = 1 ↔
      c = 1 ∧ c' = 0 := by
  rw [finrank_twistedCohomology_trivial_hantzscheWendt.1, Nat.zero_div]
  exact IsSpectralFlow.sourcePhase_trivial_eq_one_iff hc hc' hn
    eigenCount_zero_trivial_hantzscheWendt

/-- **A closed flat three-manifold without harmonic one-forms.** There is a compact
three-manifold `M` with a Riemannian metric and an orientation for which the kernel of the
operator of the trivial `SU(2)`-connection contains no pair `(a, b)` with `a ≠ 0` and has
dimension three, that of `su(2)`, and the spectral flow modulo eight of the trivial connection
is five, the class of `-3`, and no other class.  The manifold is the quotient of `ℝ³` by the
translations by `ℤ³` and the screw motions `(x, y, z) ↦ (x + 1/2, -y + 1/2, -z)`,
`(x, y, z) ↦ (-x, y + 1/2, -z + 1/2)` and their product `(x, y, z) ↦ (-x + 1/2, -y, z + 1/2)`:
the Hantzsche–Wendt manifold. -/
theorem exists_isSpectralFlow_trivial_five :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M)
      (_ : ChartedSpace E3 M) (_ : IsManifold 𝓘(ℝ, E3) ∞ M) (π : E3 → M)
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E3) ∞ E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x))
      (o : Manifold.Orientation 𝓘(ℝ, E3) M),
      (∀ i : ZMod 8, IsSpectralFlow g o
        (Connection.trivial 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔ i = 5) ∧
      SpectralFlow.eigenCount (oddSignatureOperator
        (Connection.trivial 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) g o) {0} = 3 ∧
      (∀ p ∈ SpectralFlow.eigenspace (oddSignatureOperator
        (Connection.trivial 𝓘(ℝ, E3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) g o) 0,
        p.1 = 0) ∧
      Function.Surjective π ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ π ∧
      ∀ x y : E3, π x = π y ↔ (∀ i, ∃ n : ℤ, y i - x i = n) ∨
        ((∃ n : ℤ, y 0 - x 0 - 1 / 2 = n) ∧ (∃ n : ℤ, y 1 + x 1 - 1 / 2 = n) ∧
          ∃ n : ℤ, y 2 + x 2 = n) ∨
        ((∃ n : ℤ, y 0 + x 0 = n) ∧ (∃ n : ℤ, y 1 - x 1 - 1 / 2 = n) ∧
          ∃ n : ℤ, y 2 + x 2 - 1 / 2 = n) ∨
        ((∃ n : ℤ, y 0 + x 0 - 1 / 2 = n) ∧ (∃ n : ℤ, y 1 + x 1 = n) ∧
          ∃ n : ℤ, y 2 - x 2 - 1 / 2 = n) :=
  ⟨HantzscheWendt, inferInstance, inferInstance, inferInstance, inferInstance,
    HantzscheWendt.proj, HantzscheWendt.metric, HantzscheWendt.orientation,
    isSpectralFlow_trivial_hantzscheWendt_iff, eigenCount_zero_trivial_hantzscheWendt,
    fun _ hp => (eq_zero_of_mem_eigenspace_hantzscheWendt (μ := 0)
      (by simpa using Real.pi_pos) hp).1,
    HantzscheWendt.proj_surjective, HantzscheWendt.isLocalDiffeomorph_proj ∞,
    fun _ _ => HantzscheWendt.proj_eq_proj_iff_exists⟩

end HantzscheWendtSU2

/-! ### A connection that is not mirror symmetric -/

section Constant

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The action on constant coefficients of the operator of a connection `c₀ dx₀ + c₁ dx₁ +
c₂ dx₂` with constant coefficients on the flat three-torus: the coefficients `(v₀, v₁, v₂; e)`
are sent to the covariant curl minus the covariant gradient, with the components
`[cₖ₊₁, vₖ₊₂] - [cₖ₊₂, vₖ₊₁] - [cₖ, e]`, indices modulo three, and to the covariant divergence
`[c₀, v₀] + [c₁, v₁] + [c₂, v₂]`. -/
noncomputable def constantSymbol (c : Fin 3 → 𝔸) :
    ((Fin 3 → 𝔸) × 𝔸) →ₗ[ℝ] ((Fin 3 → 𝔸) × 𝔸) where
  toFun v := (fun k => commutator 𝔸 (c (k + 1)) (v.1 (k + 2)) -
      commutator 𝔸 (c (k + 2)) (v.1 (k + 1)) - commutator 𝔸 (c k) v.2,
    ∑ i, commutator 𝔸 (c i) (v.1 i))
  map_add' v w := by
    refine Prod.ext (funext fun k => ?_) ?_
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' t v := by
    refine Prod.ext (funext fun k => ?_) ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        smul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        Finset.smul_sum]

/-- The value of `constantSymbol`. -/
theorem constantSymbol_apply (c : Fin 3 → 𝔸) (v : (Fin 3 → 𝔸) × 𝔸) :
    constantSymbol c v = (fun k => commutator 𝔸 (c (k + 1)) (v.1 (k + 2)) -
      commutator 𝔸 (c (k + 2)) (v.1 (k + 1)) - commutator 𝔸 (c k) v.2,
    ∑ i, commutator 𝔸 (c i) (v.1 i)) :=
  rfl

/-- The action on constant coefficients is linear in the coefficients of the connection. -/
theorem constantSymbol_smul (t : ℝ) (c : Fin 3 → 𝔸) (v : (Fin 3 → 𝔸) × 𝔸) :
    constantSymbol (t • c) v = t • constantSymbol c v := by
  refine Prod.ext (funext fun k => ?_) ?_
  · simp only [constantSymbol_apply, Pi.smul_apply, map_smul, Prod.smul_fst, smul_sub,
      FunLike.coe_smul]
  · simp only [constantSymbol_apply, Pi.smul_apply, map_smul, Prod.smul_snd, Finset.smul_sum,
      FunLike.coe_smul]

end Constant

section Quadratic

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The eigenvectors of an operator `N` with `N ^ 2 = N + 2` span the space: every vector `v` is
a third of the sum of `N v + v`, an eigenvector for `2`, and `2 v - N v`, one for `-1`. -/
theorem iSup_eigenspace_eq_top_of_sq {N : End ℝ W} (hN : ∀ v, N (N v) = N v + (2 : ℝ) • v) :
    ⨆ μ : ℝ, N.eigenspace μ = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  have h2 : N v + v ∈ N.eigenspace 2 := by
    rw [End.mem_eigenspace_iff, map_add, hN]
    module
  have h1 : (2 : ℝ) • v - N v ∈ N.eigenspace (-1) := by
    rw [End.mem_eigenspace_iff, map_sub, map_smul, hN]
    module
  have hv : v = (1 / 3 : ℝ) • (N v + v) + (1 / 3 : ℝ) • ((2 : ℝ) • v - N v) := by module
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 2 h2))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-1) h1))

/-- The multiple `x • N` of an operator with `N ^ 2 = N + 2` has no eigenvalues but `2 x` and
`-x`. -/
theorem eigenspace_smul_eq_bot_of_sq {N : End ℝ W} (hN : ∀ v, N (N v) = N v + (2 : ℝ) • v)
    {x μ : ℝ} (h2 : μ ≠ 2 * x) (h1 : μ ≠ -x) : (x • N).eigenspace μ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  rw [End.mem_eigenspace_iff, LinearMap.smul_apply] at hv
  have h3 : x • N (x • N v) = (x * μ) • v + (2 * x ^ 2) • v := by
    rw [map_smul, hN, smul_add, smul_add, hv]
    module
  have h4 : x • N (x • N v) = (μ * μ) • v := by
    rw [hv, map_smul, smul_comm, hv, smul_smul]
  have h5 : ((μ - 2 * x) * (μ + x)) • v = 0 := by
    have e : ((μ - 2 * x) * (μ + x)) • v =
        (μ * μ) • v - ((x * μ) • v + (2 * x ^ 2) • v) := by module
    rw [e, ← h4, h3, sub_self]
  exact (smul_eq_zero.mp h5).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h2) fun h => h1 (by linarith))

end Quadratic

section Chiral

open Manifold SU2Rep
open scoped Matrix.Norms.L2Operator Matrix

/-- The matrix `(x₀ E₀ + x₁ E₁ + x₂ E₂) / 2` of `su(2)` with the coordinates `x` in the basis
`E₀ / 2 = diag(i, -i) / 2`, `E₁ / 2 = [[0, 1], [-1, 0]] / 2`, `E₂ / 2 = [[0, i], [i, 0]] / 2`,
in which the commutator is the cross product of the coordinates. -/
noncomputable def chiralVector : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := su2Mat (x 0 / 2) (x 1 / 2) (x 2 / 2)
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su2Mat] <;> ring
  map_smul' t x := by
    rw [RingHom.id_apply, smul_su2Mat]
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The value of `chiralVector`. -/
theorem chiralVector_apply (x : Fin 3 → ℝ) :
    chiralVector x = su2Mat (x 0 / 2) (x 1 / 2) (x 2 / 2) :=
  rfl

/-- The matrices `chiralVector x` lie in `su(2)`. -/
theorem chiralVector_mem (x : Fin 3 → ℝ) : chiralVector x ∈ su2 :=
  su2Mat_mem _ _ _

/-- The commutator of two matrices `chiralVector x` is the matrix of the cross product. -/
theorem commutator_chiralVector (x y : Fin 3 → ℝ) :
    commutator (Matrix (Fin 2) (Fin 2) ℂ) (chiralVector x) (chiralVector y) =
      chiralVector (x ⨯₃ y) := by
  change chiralVector x * chiralVector y - chiralVector y * chiralVector x = _
  rw [chiralVector_apply, chiralVector_apply, chiralVector_apply, su2Mat_commutator, cross_apply]
  congr 1 <;> simp <;> ring

/-- The coordinates of a matrix in the basis `E₀ / 2`, `E₁ / 2`, `E₂ / 2` of `su(2)`, as linear
forms on all matrices: `Im (X₀₀ - X₁₁)`, `Re (X₀₁ - X₁₀)` and `Im (X₀₁ + X₁₀)`. -/
noncomputable def chiralCoordinate : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  ![Complex.imCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ 0 0)) -
      Complex.imCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ 1 1)),
    Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ 0 1)) -
      Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ 1 0)),
    Complex.imCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ 0 1)) +
      Complex.imCLM.comp (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ 1 0))]

/-- The coordinates of `chiralVector x` are `x`. -/
theorem chiralCoordinate_chiralVector (m : Fin 3) (x : Fin 3 → ℝ) :
    chiralCoordinate m (chiralVector x) = x m := by
  fin_cases m <;> simp [chiralCoordinate, chiralVector_apply, su2Mat]

/-- A matrix of `su(2)` is the matrix of its coordinates. -/
theorem chiralVector_chiralCoordinate {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    chiralVector (fun m => chiralCoordinate m X) = X := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  rw [chiralVector_apply]
  congr 1 <;> simp [chiralCoordinate, su2Mat]

/-- **The coordinates of a bracket.** The coordinates of the commutator of the basis matrix
`Eⱼ / 2` with any matrix `X` are the cross product of the `j`-th coordinate vector with the
coordinates of `X`. -/
theorem chiralCoordinate_commutator (j m : Fin 3) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    chiralCoordinate m (commutator (Matrix (Fin 2) (Fin 2) ℂ) (chiralVector (Pi.single j 1)) X) =
      (Pi.single j 1 ⨯₃ fun m' => chiralCoordinate m' X) m := by
  change chiralCoordinate m
    (chiralVector (Pi.single j 1) * X - X * chiralVector (Pi.single j 1)) = _
  fin_cases j <;> fin_cases m <;>
    simp [chiralCoordinate, chiralVector_apply, su2Mat, cross_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

/-- The connection `(E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2` on the flat three-torus, where
`E₀ = diag(i, -i)`, `E₁ = [[0, 1], [-1, 0]]`, `E₂ = [[0, i], [i, 0]]` span `su(2)` with
`[E₀, E₁] = 2 E₂` and its cyclic permutations: its form takes a tangent vector `w` to
`(w₀ E₀ + w₁ E₁ + w₂ E₂) / 2`. -/
noncomputable def chiralConnection :
    Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ) where
  toFun := constantOneForm fun j => chiralVector (Pi.single j 1)
  smooth' := isSmoothForm_constantOneForm _
  mem_lieAlgebra' := fun q w => by
    have key : ∀ u : EuclideanSpace ℝ (Fin 3),
        (∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (chiralVector (Pi.single j 1))) u ∈
          lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := fun u => by
      rw [sum_apply, lieAlgebra_specialUnitaryGroup_two]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (chiralVector_mem _)
    exact key (w 0)

/-- The coefficients of the connection `chiralConnection` are the basis matrices `Eⱼ / 2`. -/
theorem chiralConnection_apply_single (q : FlatTorus 3) (j : Fin 3) :
    chiralConnection q ![EuclideanSpace.single j 1] = chiralVector (Pi.single j 1) :=
  constantOneForm_apply _ q j

/-- The coefficients of the multiples of the connection `chiralConnection`. -/
theorem smul_chiralConnection_apply_single (t : ℝ) (q : FlatTorus 3) (j : Fin 3) :
    (t • chiralConnection) q ![EuclideanSpace.single j 1] =
      (t • fun j : Fin 3 => chiralVector (Pi.single j 1)) j :=
  congrArg (t • ·) (chiralConnection_apply_single q j)

/-- The coefficients with values in `su(2)` of a pair of forms, in coordinates: the nine
coordinates `w.1 j m` of the coefficients of the one-form and the three coordinates `w.2 m` of
the coefficient of the three-form give the coefficients
`(chiralVector (w.1 0), chiralVector (w.1 1), chiralVector (w.1 2); chiralVector w.2)`. -/
noncomputable def chiralLift : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ]
    ((Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) × Matrix (Fin 2) (Fin 2) ℂ) where
  toFun w := (fun j => chiralVector (w.1 j), chiralVector w.2)
  map_add' w w' := by
    refine Prod.ext (funext fun j => ?_) ?_
    · exact map_add chiralVector (w.1 j) (w'.1 j)
    · exact map_add chiralVector w.2 w'.2
  map_smul' t w := by
    refine Prod.ext (funext fun j => ?_) ?_
    · exact map_smul chiralVector t (w.1 j)
    · exact map_smul chiralVector t w.2

/-- The value of `chiralLift`. -/
theorem chiralLift_apply (w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    chiralLift w = (fun j => chiralVector (w.1 j), chiralVector w.2) :=
  rfl

/-- The coordinates determine the coefficients. -/
theorem chiralLift_injective : Function.Injective chiralLift := by
  intro w w' h
  refine Prod.ext (funext fun j => funext fun m => ?_) (funext fun m => ?_)
  · have h1 := congrArg (fun v => chiralCoordinate m (v.1 j)) h
    simpa [chiralLift_apply, chiralCoordinate_chiralVector] using h1
  · have h2 := congrArg (fun v => chiralCoordinate m v.2) h
    simpa [chiralLift_apply, chiralCoordinate_chiralVector] using h2

/-- The action on the coordinates of the operator of the connection `chiralConnection` on pairs
with constant coefficients: the brackets with the `Eⱼ / 2` are the cross products with the
coordinate vectors `eⱼ` of `ℝ³`, so `(a₀, a₁, a₂; b)` is sent to the curl
`eₖ₊₁ × aₖ₊₂ - eₖ₊₂ × aₖ₊₁ - eₖ × b` and the divergence `e₀ × a₀ + e₁ × a₁ + e₂ × a₂`. -/
noncomputable def chiralSymbol : End ℝ ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun w := (fun k => Pi.single (k + 1) 1 ⨯₃ w.1 (k + 2) - Pi.single (k + 2) 1 ⨯₃ w.1 (k + 1) -
      Pi.single k 1 ⨯₃ w.2,
    ∑ i, Pi.single i 1 ⨯₃ w.1 i)
  map_add' w w' := by
    refine Prod.ext (funext fun k => ?_) ?_
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' t w := by
    refine Prod.ext (funext fun k => ?_) ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        smul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        Finset.smul_sum]

/-- The value of `chiralSymbol`. -/
theorem chiralSymbol_apply (w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    chiralSymbol w = (fun k => Pi.single (k + 1) 1 ⨯₃ w.1 (k + 2) -
      Pi.single (k + 2) 1 ⨯₃ w.1 (k + 1) - Pi.single k 1 ⨯₃ w.2,
    ∑ i, Pi.single i 1 ⨯₃ w.1 i) :=
  rfl

/-- In coordinates, the action on constant coefficients of the operator of the connection with
the coefficients `Eⱼ / 2` is `chiralSymbol`. -/
theorem constantSymbol_chiralLift (w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    constantSymbol (fun j : Fin 3 => chiralVector (Pi.single j 1)) (chiralLift w) =
      chiralLift (chiralSymbol w) := by
  refine Prod.ext (funext fun k => ?_) ?_
  · simp only [constantSymbol_apply, chiralLift_apply, chiralSymbol_apply,
      commutator_chiralVector, map_sub]
  · simp only [constantSymbol_apply, chiralLift_apply, chiralSymbol_apply,
      commutator_chiralVector, map_sum]

/-- **The square of the symbol.** The operator `chiralSymbol` satisfies `L ^ 2 = L + 2`: its
eigenvalues are `2` and `-1`, and not their negatives. -/
theorem chiralSymbol_chiralSymbol (w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    chiralSymbol (chiralSymbol w) = chiralSymbol w + (2 : ℝ) • w := by
  refine Prod.ext (funext fun k => funext fun m => ?_) (funext fun m => ?_)
  · fin_cases k <;> fin_cases m <;>
      simp [chiralSymbol_apply, cross_apply, Fin.sum_univ_three] <;> ring
  · fin_cases m <;> simp [chiralSymbol_apply, cross_apply, Fin.sum_univ_three] <;> ring

/-- The eigenvectors of `chiralSymbol` for the eigenvalue `2`, in terms of a number `l` and a
vector `β` of `ℝ³`: the coefficients `aⱼ = l eⱼ + β × eⱼ` and `b = β`. -/
noncomputable def chiralTwo : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun x := (fun j => x.1 • Pi.single j 1 + x.2 ⨯₃ Pi.single j 1, x.2)
  map_add' x y := by
    refine Prod.ext (funext fun j => ?_) rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul,
      LinearMap.add_apply]
    abel
  map_smul' t x := by
    refine Prod.ext (funext fun j => ?_) rfl
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
      smul_add, smul_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The value of `chiralTwo`. -/
theorem chiralTwo_apply (x : ℝ × (Fin 3 → ℝ)) :
    chiralTwo x = (fun j => x.1 • Pi.single j 1 + x.2 ⨯₃ Pi.single j 1, x.2) :=
  rfl

/-- The vectors `chiralTwo x` are eigenvectors of `chiralSymbol` for the eigenvalue `2`. -/
theorem chiralSymbol_chiralTwo (x : ℝ × (Fin 3 → ℝ)) :
    chiralSymbol (chiralTwo x) = (2 : ℝ) • chiralTwo x := by
  refine Prod.ext (funext fun k => funext fun m => ?_) (funext fun m => ?_)
  · fin_cases k <;> fin_cases m <;>
      simp [chiralSymbol_apply, chiralTwo_apply, cross_apply, Fin.sum_univ_three,
        Matrix.vecHead, Matrix.vecTail] <;> ring
  · fin_cases m <;>
      simp [chiralSymbol_apply, chiralTwo_apply, cross_apply, Fin.sum_univ_three,
        Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The parameters `(l, β)` determine the eigenvector `chiralTwo (l, β)`. -/
theorem chiralTwo_injective : Function.Injective chiralTwo := by
  intro x y h
  have h2 : x.2 = y.2 := by simpa [chiralTwo_apply] using congrArg Prod.snd h
  have h1 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
  simp [chiralTwo_apply, cross_apply, Matrix.vecHead] at h1
  exact Prod.ext h1 h2

/-- Every eigenvector of `chiralSymbol` for the eigenvalue `2` is a vector `chiralTwo x`. -/
theorem exists_chiralTwo_eq {w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h : chiralSymbol w = (2 : ℝ) • w) : ∃ x, chiralTwo x = w := by
  refine ⟨(w.1 0 0, w.2), Prod.ext (funext fun j => funext fun m => ?_) rfl⟩
  have e : ∀ (k m : Fin 3), (chiralSymbol w).1 k m = 2 * w.1 k m := fun k m => by
    rw [h]
    rfl
  have f : ∀ m : Fin 3, (chiralSymbol w).2 m = 2 * w.2 m := fun m => by
    rw [h]
    rfl
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  have f0 := f 0
  have f1 := f 1
  have f2 := f 2
  simp [chiralSymbol_apply, cross_apply, Fin.sum_univ_three]
    at e00 e01 e02 e10 e11 e12 e20 e21 e22 f0 f1 f2
  fin_cases j <;> fin_cases m <;>
    simp [chiralTwo_apply, cross_apply, Matrix.vecHead, Matrix.vecTail] <;> linarith

/-- **Constant coefficients for the connections `t (E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2`.** Let `a₀`,
`a₁`, `a₂` and `b` be continuously differentiable functions on `ℝ³` with values in `su(2)`,
periodic of period one in every coordinate, such that `curl a - grad b = μ a` and
`div a = μ b` with the derivatives `∂ⱼ` replaced by `∂ⱼ + [t Eⱼ / 2, ·]`.  If `|t| ≤ 1` and
`|μ| ≤ 3`, they are constant: in the coordinates of `su(2)` the brackets are cross products, and
`(|μ| + 2 |t|) ^ 2 ≤ 25 < 4 π ^ 2`. -/
theorem exists_chiralVector_of_system {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 3)
    {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ}
    {b : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ}
    (ha : ∀ i, ContDiff ℝ 1 (a i)) (hb : ContDiff ℝ 1 b)
    (hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      a i (x + EuclideanSpace.single j 1) = a i x)
    (hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)), b (x + EuclideanSpace.single j 1) = b x)
    (hsa : ∀ i x, a i x ∈ su2) (hsb : ∀ x, b x ∈ su2)
    (h1 : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ (a (i + 2)) x (EuclideanSpace.single (i + 1) 1) +
          commutator (Matrix (Fin 2) (Fin 2) ℂ)
            ((t • fun j : Fin 3 => chiralVector (Pi.single j 1)) (i + 1)) (a (i + 2) x)) -
        (fderiv ℝ (a (i + 1)) x (EuclideanSpace.single (i + 2) 1) +
          commutator (Matrix (Fin 2) (Fin 2) ℂ)
            ((t • fun j : Fin 3 => chiralVector (Pi.single j 1)) (i + 2)) (a (i + 1) x)) -
        (fderiv ℝ b x (EuclideanSpace.single i 1) +
          commutator (Matrix (Fin 2) (Fin 2) ℂ)
            ((t • fun j : Fin 3 => chiralVector (Pi.single j 1)) i) (b x)) = μ • a i x)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ i, (fderiv ℝ (a i) x (EuclideanSpace.single i 1) +
        commutator (Matrix (Fin 2) (Fin 2) ℂ)
          ((t • fun j : Fin 3 => chiralVector (Pi.single j 1)) i) (a i x)) = μ • b x) :
    ∃ w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ),
      (∀ i x, a i x = chiralVector (w.1 i)) ∧ ∀ x, b x = chiralVector w.2 := by
  have hπ := Real.pi_gt_three
  have hμs : (|μ| + 2 * |t|) ^ 2 < 4 * Real.pi ^ 2 := by
    have h5 : |μ| + 2 * |t| ≤ 5 := by linarith
    have h0 : 0 ≤ |μ| + 2 * |t| := by positivity
    nlinarith
  have hφ : ∀ (j m : Fin 3) (v : Matrix (Fin 2) (Fin 2) ℂ),
      chiralCoordinate m (commutator (Matrix (Fin 2) (Fin 2) ℂ)
        ((t • fun j : Fin 3 => chiralVector (Pi.single j 1)) j) v) =
        t * (Pi.single j 1 ⨯₃ fun m' => chiralCoordinate m' v) m := by
    intro j m v
    rw [← chiralCoordinate_commutator]
    change chiralCoordinate m ((t • chiralVector (Pi.single j 1)) * v -
      v * (t • chiralVector (Pi.single j 1))) =
      t * chiralCoordinate m (chiralVector (Pi.single j 1) * v - v * chiralVector (Pi.single j 1))
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, smul_eq_mul]
  obtain ⟨k1, k2⟩ := UnitAddTorus.eq_of_periodic_cross_curl_sub_grad_eq_smul hμs
    (fun j => commutator (Matrix (Fin 2) (Fin 2) ℂ)
      ((t • fun j : Fin 3 => chiralVector (Pi.single j 1)) j))
    chiralCoordinate hφ ha hb hpa hpb h1 h2
  exact ⟨(fun i m => chiralCoordinate m (a i 0), fun m => chiralCoordinate m (b 0)),
    fun i x => by
      rw [← chiralVector_chiralCoordinate (hsa i x)]
      exact congrArg chiralVector (funext fun m => k1 i m x),
    fun x => by
      rw [← chiralVector_chiralCoordinate (hsb x)]
      exact congrArg chiralVector (funext fun m => k2 m x)⟩

/-- **The window `[-3, 3]` for a connection that is not mirror symmetric.** For `|t| ≤ 1` and
`|μ| ≤ 3`, the eigenvectors for `μ` of the operator of the connection
`t (E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2` on the flat three-torus are the pairs with constant
coefficients in `su(2)` whose coordinates `w` the operator `t • chiralSymbol` multiplies by
`μ`: in the window the operator is `t` times an operator of a space of dimension twelve with
the eigenvalues `2`, four times, and `-1`, eight times. -/
theorem eigenspace_chiral_eq_map {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 3) :
    SpectralFlow.eigenspace (oddSignatureOperator (t • chiralConnection)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) μ =
    (SpectralFlow.eigenspace ((t • chiralSymbol).toPMap ⊤) μ).map
      (constantPair ∘ₗ chiralLift) := by
  have hA : ∀ (q : FlatTorus 3) (j : Fin 3),
      (t • chiralConnection) q ![EuclideanSpace.single j 1] =
        (t • fun j : Fin 3 => chiralVector (Pi.single j 1)) j :=
    smul_chiralConnection_apply_single t
  -- the pairs with constant coefficients in `su(2)` lie in the domain
  have hdomc : ∀ w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ), constantPair (chiralLift w) ∈
      (oddSignatureOperator (t • chiralConnection)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)).domain := fun w =>
    constantPair_mem_domain _
      (fun i => by
        rw [span_lieAlgebra_specialUnitaryGroup_two]
        exact chiralVector_mem _)
      (by
        rw [span_lieAlgebra_specialUnitaryGroup_two]
        exact chiralVector_mem _)
  -- on them the derivatives vanish and the brackets with the coefficients remain
  have hconst : ∀ w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ),
      oddSignatureOperator (t • chiralConnection) (FlatTorus.metric 3) (FlatTorus.orientation 3)
          ⟨constantPair (chiralLift w), hdomc w⟩ =
        constantPair (chiralLift ((t • chiralSymbol) w)) := by
    intro w
    obtain ⟨v, hv⟩ : ∃ v, v = chiralLift w := ⟨_, rfl⟩
    have hvd := hdomc w
    simp only [← hv] at hvd ⊢
    have ha : ∀ j : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) =>
        FlatTorus.pullback (constantPair v).1 y ![EuclideanSpace.single j 1]) = fun _ => v.1 j :=
      fun j => funext fun y => constantOneForm_apply v.1 (FlatTorus.proj y) j
    have hb : (fun y : EuclideanSpace ℝ (Fin 3) =>
        FlatTorus.pullback (constantPair v).2 y ![EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) = fun _ => v.2 :=
      funext fun y => constantThreeForm_apply v.2 (FlatTorus.proj y)
    have da : ∀ (j : Fin 3) (x u : EuclideanSpace ℝ (Fin 3)),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
          FlatTorus.pullback (constantPair v).1 y ![EuclideanSpace.single j 1]) x u = 0 :=
      fun j x u => by rw [ha j]; simp
    have db : ∀ x u : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) =>
          FlatTorus.pullback (constantPair v).2 y ![EuclideanSpace.single 0 1,
            EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) x u = 0 :=
      fun x u => by rw [hb]; simp
    have hsymb : constantSymbol (t • fun j : Fin 3 => chiralVector (Pi.single j 1)) v =
        chiralLift ((t • chiralSymbol) w) := by
      rw [hv, constantSymbol_smul, constantSymbol_chiralLift, LinearMap.smul_apply, map_smul]
    rw [← hsymb]
    refine ext_pair_flatTorus (fun z i => ?_) (fun z => ?_)
    · refine (IsSpectralFlow.oddSignatureOperator_flatTorus_fst _ ⟨_, hvd⟩ z i).trans ?_
      refine (congrArg₂ (· - ·) (congrArg₂ (· - ·)
        (congrArg₂ (· + ·) (da (i + 2) z _)
          (congrArg₂ (fun P Q => commutator (Matrix (Fin 2) (Fin 2) ℂ) P Q)
            (hA (FlatTorus.proj z) (i + 1))
            (constantOneForm_apply v.1 (FlatTorus.proj z) (i + 2))))
        (congrArg₂ (· + ·) (da (i + 1) z _)
          (congrArg₂ (fun P Q => commutator (Matrix (Fin 2) (Fin 2) ℂ) P Q)
            (hA (FlatTorus.proj z) (i + 2))
            (constantOneForm_apply v.1 (FlatTorus.proj z) (i + 1)))))
        (congrArg₂ (· + ·) (db z _)
          (congrArg₂ (fun P Q => commutator (Matrix (Fin 2) (Fin 2) ℂ) P Q)
            (hA (FlatTorus.proj z) i)
            (constantThreeForm_apply v.2 (FlatTorus.proj z))))).trans ?_
      refine Eq.trans ?_ (constantOneForm_apply _ (FlatTorus.proj z) i).symm
      rw [zero_add, zero_add, zero_add]
      rfl
    · refine (IsSpectralFlow.oddSignatureOperator_flatTorus_snd _ ⟨_, hvd⟩ z).trans ?_
      refine (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (da i z _)
        (congrArg₂ (fun P Q => commutator (Matrix (Fin 2) (Fin 2) ℂ) P Q)
          (hA (FlatTorus.proj z) i)
          (constantOneForm_apply v.1 (FlatTorus.proj z) i))).trans ?_
      refine Eq.trans ?_ (constantThreeForm_apply _ (FlatTorus.proj z)).symm
      simp only [zero_add]
      rfl
  rw [SpectralFlow.eigenspace_toPMap]
  refine le_antisymm (fun p hp => ?_) ?_
  · -- an eigenvector has constant coefficients, by Fourier analysis
    obtain ⟨hdom, heq⟩ := SpectralFlow.mem_eigenspace.mp hp
    have hmem := Connection.mem_domain_oddSignatureOperator_flatTorus.mp hdom
    have ha : ContDiff ℝ ∞ (FlatTorus.pullback p.1) :=
      (FlatTorus.isSmoothForm_iff _).mp hdom.1.1.1
    have hb : ContDiff ℝ ∞ (FlatTorus.pullback p.2) :=
      (FlatTorus.isSmoothForm_iff _).mp hdom.1.2.1
    have hca : ∀ i : Fin 3, ContDiff ℝ 1
        (fun y => FlatTorus.pullback p.1 y ![EuclideanSpace.single i 1]) := fun i =>
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (Matrix (Fin 2) (Fin 2) ℂ)
        ![EuclideanSpace.single i 1]).contDiff.comp (ha.of_le (by simp))
    have hcb : ContDiff ℝ 1 (fun y => FlatTorus.pullback p.2 y ![EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]) :=
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (Matrix (Fin 2) (Fin 2) ℂ)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1]).contDiff.comp (hb.of_le (by simp))
    have hpa : ∀ (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        FlatTorus.pullback p.1 (x + EuclideanSpace.single j 1) ![EuclideanSpace.single i 1] =
          FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] := fun i j x =>
      congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
        ζ ![EuclideanSpace.single i 1])
        (FlatTorus.pullback_eq_of_proj_eq p.1 (FlatTorus.proj_add_single_one x j))
    have hpb : ∀ (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        FlatTorus.pullback p.2 (x + EuclideanSpace.single j 1) ![EuclideanSpace.single 0 1,
            EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] =
          FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] := fun j x =>
      congrArg (fun ζ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
        ζ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
        (FlatTorus.pullback_eq_of_proj_eq p.2 (FlatTorus.proj_add_single_one x j))
    have hsa : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)),
        FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] ∈ su2 := fun i x => by
      have := hmem.1.2 (FlatTorus.proj x) ![EuclideanSpace.single i 1]
      rw [span_lieAlgebra_specialUnitaryGroup_two] at this
      exact this
    have hsb : ∀ x : EuclideanSpace ℝ (Fin 3),
        FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
          EuclideanSpace.single 2 1] ∈ su2 := fun x => by
      have := hmem.2.2 (FlatTorus.proj x)
        ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1]
      rw [span_lieAlgebra_specialUnitaryGroup_two] at this
      exact this
    obtain ⟨w, hw1, hw2⟩ : ∃ w : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ),
        (∀ i x, FlatTorus.pullback p.1 x ![EuclideanSpace.single i 1] = chiralVector (w.1 i)) ∧
          ∀ x, FlatTorus.pullback p.2 x ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1] = chiralVector w.2 := by
      refine exists_chiralVector_of_system ht hμ hca hcb hpa hpb hsa hsb
        (fun i x => ?_) (fun x => ?_)
      · have h := IsSpectralFlow.oddSignatureOperator_flatTorus_fst (t • chiralConnection)
          ⟨p, hdom⟩ x i
        rw [hA, hA, hA] at h
        refine h.symm.trans ?_
        rw [heq]
        rfl
      · have h := IsSpectralFlow.oddSignatureOperator_flatTorus_snd (t • chiralConnection)
          ⟨p, hdom⟩ x
        simp only [hA] at h
        refine h.symm.trans ?_
        rw [heq]
        rfl
    have hpv : p = constantPair (chiralLift w) :=
      ext_pair_flatTorus
        (fun z i => (hw1 i z).trans
          (constantOneForm_apply (chiralLift w).1 (FlatTorus.proj z) i).symm)
        (fun z => (hw2 z).trans
          (constantThreeForm_apply (chiralLift w).2 (FlatTorus.proj z)).symm)
    subst hpv
    refine ⟨w, ?_, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff]
    have h3 := (hconst w).symm.trans heq
    rw [← map_smul, ← map_smul] at h3
    exact chiralLift_injective (constantPair_injective h3)
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, End.mem_eigenspace_iff] at hw
    refine SpectralFlow.mem_eigenspace.mpr ⟨hdomc w, ?_⟩
    exact (hconst w).trans (by rw [hw, map_smul, map_smul]; rfl)

/-- **The flow along the path.** Along the path `t ↦ t (E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2` on the flat
three-torus the operators have the spectral flow `-8`: of the twelve eigenvalues zero of the
operator of the trivial connection, four move up to `2` and eight move down to `-1`, and nothing
else meets the window `[-3, 3]`. -/
theorem isSpectralFlow_oddSignatureOperator_chiral :
    SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • chiralConnection)
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-8) := by
  have hgap : SpectralFlow.IsGapLevel (fun t : ℝ => (t • chiralSymbol).toPMap ⊤) 0 1 3 := by
    refine SpectralFlow.isGapLevel_smul_of_iSup_eigenspace_eq_top chiralSymbol
      (iSup_eigenspace_eq_top_of_sq chiralSymbol_chiralSymbol) continuousOn_id (by norm_num)
      fun t ht μ hμ => ?_
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hbot := eigenspace_smul_eq_bot_of_sq chiralSymbol_chiralSymbol (x := 1) (μ := μ)
    rw [one_smul] at hbot
    have hμ2 : μ = 2 ∨ μ = -1 := by
      by_contra hne
      rw [not_or] at hne
      have := hbot (by simpa using hne.1) (by simpa using hne.2)
      exact hv.2 ((Submodule.eq_bot_iff _).mp this v hv.1)
    obtain ⟨h0, h1⟩ := ht
    rcases hμ2 with rfl | rfl <;> constructor <;> intro h <;> linarith
  have key := hgap.isSpectralFlow_of_eigenspace_eq_map (constantPair ∘ₗ chiralLift)
    (by
      rw [LinearMap.coe_comp]
      exact constantPair_injective.comp chiralLift_injective)
    zero_le_one
    (fun t ht μ hμ => eigenspace_chiral_eq_map (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      (abs_le.mpr hμ))
  have h1 : SpectralFlow.eigenCount (((1 : ℝ) • chiralSymbol).toPMap ⊤) (Set.Icc 0 3) = 4 := by
    have hbot : ∀ μ ∈ Set.Icc (0 : ℝ) 3, μ ∉ Set.Icc (2 : ℝ) 2 →
        SpectralFlow.eigenspace (((1 : ℝ) • chiralSymbol).toPMap ⊤) μ = ⊥ := fun μ hμ hμ2 => by
      rw [SpectralFlow.eigenspace_toPMap]
      refine eigenspace_smul_eq_bot_of_sq chiralSymbol_chiralSymbol (fun h => hμ2 ?_)
        (fun h => ?_)
      · rw [h]
        simp
      · rw [h] at hμ
        linarith [hμ.1]
    have htwo : chiralSymbol.eigenspace 2 = LinearMap.range chiralTwo := by
      ext w
      rw [End.mem_eigenspace_iff, LinearMap.mem_range]
      exact ⟨exists_chiralTwo_eq, by
        rintro ⟨x, rfl⟩
        exact chiralSymbol_chiralTwo x⟩
    unfold SpectralFlow.eigenCount
    rw [SpectralFlow.spectralSubspace_eq_of_subset _
        (Set.Icc_subset_Icc (by norm_num) (by norm_num) : Set.Icc (2 : ℝ) 2 ⊆ Set.Icc 0 3) hbot,
      SpectralFlow.spectralSubspace_Icc_self, SpectralFlow.eigenspace_toPMap, one_smul, htwo,
      LinearMap.finrank_range_of_inj chiralTwo_injective]
    simp
  have h0 : SpectralFlow.eigenCount (((0 : ℝ) • chiralSymbol).toPMap ⊤) (Set.Icc 0 3) = 12 := by
    have htop : SpectralFlow.spectralSubspace (((0 : ℝ) • chiralSymbol).toPMap ⊤)
        (Set.Icc 0 3) = ⊤ := by
      refine eq_top_iff.mpr (le_trans ?_ (SpectralFlow.eigenspace_le_spectralSubspace _
        (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3)))
      intro w _
      rw [SpectralFlow.eigenspace_toPMap, End.mem_eigenspace_iff, zero_smul, zero_smul]
      rfl
    unfold SpectralFlow.eigenCount
    rw [htop, finrank_top, Module.finrank_prod, Module.finrank_pi_fintype]
    simp
  rw [h1, h0] at key
  exact key

/-- **No eigenvalue zero at the end.** Zero is not an eigenvalue of the operator of the
connection `(E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2` on the flat three-torus. -/
theorem eigenCount_zero_chiralConnection :
    SpectralFlow.eigenCount (oddSignatureOperator chiralConnection
      (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 0 := by
  have h := eigenspace_chiral_eq_map (t := 1) (μ := 0) (by norm_num) (by norm_num)
  rw [Connection.one_smul, SpectralFlow.eigenspace_toPMap,
    eigenspace_smul_eq_bot_of_sq chiralSymbol_chiralSymbol (by norm_num) (by norm_num),
    Submodule.map_bot] at h
  rw [eigenCount_singleton, h, finrank_bot]

/-- **The class of a connection that is not mirror symmetric.** For `SU(2)` on the flat
three-torus, the spectral flow modulo eight of the connection `(E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2`
is zero, the class of `-8`, and no other class. -/
theorem isSpectralFlow_chiralConnection_iff (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) chiralConnection i ↔ i = 0 := by
  rw [isSpectralFlow_iff_of_isSpectralFlow isSpectralFlow_oddSignatureOperator_chiral,
    eigenCount_zero_chiralConnection]
  have h8 : ((-8 : ℤ) : ZMod 8) - ((0 : ℕ) : ZMod 8) = 0 := by decide
  rw [h8]

/-- **The other orientation gives another class.** For the reversed orientation of the flat
three-torus, the spectral flow modulo eight of the connection `(E₀ dx₀ + E₁ dx₁ + E₂ dx₂) / 2`
is four, the class of `8 - 12`, and not zero: the eight eigenvalues that moved down now move
up.  So the class tells the two orientations apart, and with them the operator from its
negative. -/
theorem isSpectralFlow_chiralConnection_neg_orientation_iff (i : ZMod 8) :
    IsSpectralFlow (FlatTorus.metric 3) (-FlatTorus.orientation 3) chiralConnection i ↔
      i = 4 := by
  have h := ((isSpectralFlow_chiralConnection_iff 0).mpr rfl).neg_orientation
  rw [eigenCount_zero_chiralConnection, eigenCount_singleton, finrank_eigenspace_zero_flatTorus,
    span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2] at h
  have h4 : (-(0 : ZMod 8) - ((0 : ℕ) : ZMod 8) - ((4 * 3 : ℕ) : ZMod 8)) = 4 := by decide
  rw [h4] at h
  exact ⟨fun hi => hi.unique h, fun hi => hi ▸ h⟩

/-- **Flow, multiplicities and class without mirror symmetry.** There is an `SU(2)`-connection
`A` on the flat three-torus, with the coefficients `diag(i, -i) / 2`, `[[0, 1], [-1, 0]] / 2`
and `[[0, i], [i, 0]] / 2`, for which the operators along the path `t ↦ t • A` have the
spectral flow `-8`, zero is not an eigenvalue of the operator of `A` and has the multiplicity
twelve for that of the trivial connection, and the spectral flow modulo eight is zero, the
class of `-8`, and no other class: not four, the class of `8 - 12`, which the negatives of the
operators give. -/
theorem exists_isSpectralFlow_zero_of_count :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ (q : FlatTorus 3) (j : Fin 3), A q ![EuclideanSpace.single j 1] =
        (1 / 2 : ℝ) • (![!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0],
          !![0, Complex.I; Complex.I, 0]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) j) ∧
      SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A)
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) 0 1 (-8) ∧
      SpectralFlow.eigenCount (oddSignatureOperator A
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 0 ∧
      SpectralFlow.eigenCount (oddSignatureOperator
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
        (FlatTorus.metric 3) (FlatTorus.orientation 3)) {0} = 12 ∧
      ∀ i : ZMod 8, IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A i ↔ i = 0 := by
  refine ⟨chiralConnection, fun q j => ?_, isSpectralFlow_oddSignatureOperator_chiral,
    eigenCount_zero_chiralConnection, ?_, isSpectralFlow_chiralConnection_iff⟩
  · refine (chiralConnection_apply_single q j).trans ?_
    fin_cases j <;> ext k l <;> fin_cases k <;> fin_cases l <;>
      simp [chiralVector_apply, su2Mat]
  · rw [eigenCount_singleton, finrank_eigenspace_zero_flatTorus,
      span_lieAlgebra_specialUnitaryGroup_two, SU2Rep.finrank_su2]

end Chiral

end Gauge

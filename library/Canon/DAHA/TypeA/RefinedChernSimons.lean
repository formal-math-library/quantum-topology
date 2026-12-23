/-
The matrices S and T of refined Chern–Simons theory and the invariants of torus knots.
-/
import Canon.DAHA.TypeA.KnotOperator

/-!
# Refined Chern–Simons theory

The matrices `S` and `T` of Aganagic and Shakirov for a family of Macdonald polynomials in `N`
variables, and the invariants of torus knots that they give by cutting and gluing.

## Main definitions

* `DAHA.TypeA.refinedSMatrix`: the matrix `S`.
* `DAHA.TypeA.refinedTMatrix`: the matrix `T`.
* `DAHA.TypeA.IsRefinedKnotInvariant`: the invariant of a torus knot for `SU(N)` at a level.
* `DAHA.TypeA.IsReducedKnotInvariant`: that invariant divided by the one of the unknot.
* `DAHA.TypeA.IsRefinedInvariant`: the rational function with these quotients at all levels.
-/

noncomputable section

namespace DAHA.TypeA

variable {n : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- The value of a Laurent polynomial at the point `q^λ t^ρ` for `q = r²` and `t = v²`, where
`ρ_j = (N + 1) / 2 - j` and `q^(λ_j) = q^(μ_j) z^(-2|μ|)`. -/
def valueAtWeight (r v z : ℂˣ) (μ : YoungDiagram) : Laurent ℂ n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Exponent n)
    { toFun := fun a => ((∏ j : Fin (n + 1), (r ^ (2 * μ.rowLen j) * v ^ ((n : ℤ) - 2 * j) /
        z ^ (2 * μ.card)) ^ a.toAdd j : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }

/-- The matrix `S` of refined Chern–Simons theory with the entry `c` at the vacuum, for `q = r²` and
`t = v²`: its entry at `μ` and `ν` is `c M_μ(t^ρ) M_ν(q^λ t^ρ)`, where the `M` are Macdonald
polynomials, `λ` is the highest weight of `μ` and `ρ_j = (N + 1) / 2 - j`.  For
`z = q^(1/(2N))` this is the weight of `SU(N)`, `λ_j = μ_j - |μ| / N`, and for `z = 1` the weight
`λ = μ` of `U(N)`.  For `SU(N)` at a level, with an index raised by the metric, `S` and `T` satisfy
the relations of `SL(2, ℤ)` up to scalars, as the matrices of a theory on the torus
(`DAHA.TypeA.exists_refinedMatrix_relations`).

See more: aganagic-shakirov-knot-homology-refined p.26
See more: aganagic-shakirov-knot-homology-refined p.46
Convention: c stands for S_00, whose constant c_S p.26 leaves open. The source has the weights of SU(N); z = 1 is the form for GL_N of Gorsky and Neguț, which differs by the factor q^(|μ||ν|/N). -/
def refinedSMatrix (_hM : ∀ μ : B, IsMacdonaldSpecialization r v μ (M μ : Laurent ℂ n))
    (_hz : z = 1 ∨ z ^ (n + 1) = r) (c : ℂˣ) : Matrix B B ℂ :=
  fun μ ν => c * valueAtWeight r v z ⊥ (M μ : Laurent ℂ n) *
    valueAtWeight r v z μ (M ν : Laurent ℂ n)

open Classical in
/-- The matrix `T` of refined Chern–Simons theory with the entry `c` at the vacuum, for `q = r²` and
`t = v²`: it is diagonal with the entry `c q^((λ, λ) / 2) t^((λ, ρ))` at `μ`, where `λ` is the
highest weight of `μ` and `ρ_j = (N + 1) / 2 - j`.  For `z = q^(1/(2N))` this is the weight of
`SU(N)`, `λ_j = μ_j - |μ| / N`, and for `z = 1` the weight `λ = μ` of `U(N)`.  For `SU(N)` at a
level it satisfies, with the matrix `S`, the relations of `SL(2, ℤ)` up to scalars
(`DAHA.TypeA.exists_refinedMatrix_relations`).

See more: aganagic-shakirov-knot-homology-refined p.29
See more: aganagic-shakirov-knot-homology-refined p.46
Convention: c stands for the last two factors on p.29, which are those of the vacuum. The source has the weights of SU(N); z = 1 is the form for GL_N of Gorsky and Neguț, which differs by the factor q^(|μ|²/(2N)). -/
def refinedTMatrix (_hM : ∀ μ : B, IsMacdonaldSpecialization r v μ (M μ : Laurent ℂ n))
    (_hz : z = 1 ∨ z ^ (n + 1) = r) (c : ℂˣ) : Matrix B B ℂ :=
  Matrix.diagonal fun μ => ((c * r ^ (∑ j : Fin (n + 1), μ.1.rowLen j ^ 2) *
    v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * j) * μ.1.rowLen j) / z ^ μ.1.card ^ 2 : ℂˣ) : ℂ)

open Classical in
/-- The number `x` is the invariant `⟨0| K O K⁻¹ S |0⟩ / ⟨0| S |0⟩` of the torus knot `(m, l)` in
the three-sphere, in the colour `μ`, in the refined Chern–Simons theory of `SU(N)` at level `k`, for
`N = n + 1`.  Here `q` is a primitive root of unity of order `k + β N`, `z = q^(1/(2N))` and
`t = q^β`.  At a level every torus knot and colour has exactly one such number, whatever string `K`
is taken, by theorem `DAHA.TypeA.IsRefinedLevel.existsUnique_isRefinedKnotInvariant`; for the unknot
it is the value of the Macdonald polynomial at `t^ρ`
(`DAHA.TypeA.isRefinedKnotInvariant_unknot_iff`).  It is `z^(m l |μ|²)` times Cherednik's evaluation
of `γ(P)` in the double affine Hecke algebra, where `P` is the Macdonald polynomial of `μ` and `γ`
any word of the torus knot in `τ₊` and `τ₋` (`DAHA.TypeA.isRefinedKnotInvariant_iff`).

Convention: divided by the vacuum amplitude, which cancels on p.41. The source has q^(1/N) = exp(2πi/(N(k + βN))); z² is any primitive root of unity of that order. β is a positive integer. S and T have the entry 1 at the vacuum, as their constants cancel. A colour may have N rows: its full columns do not matter for SU(N).

The states are the diagrams with less than `N` rows and at most `k` columns, with the empty one as
`0`, and `S` acts by the matrix of the `S_ij / g_i`, where `g` is the metric.  The operator `O` of
the colour is the multiplication by its Macdonald polynomial `M_μ`, which the Verlinde formula
`∑_l S_il O_lj = M_μ(q^λ t^ρ) S_ij` describes, for the weight `λ` of `i`.  The matrix `K` is any
string of `S`, `T` and their inverses with the second column `(m, l)`, where
`S = [[0, -1], [1, 0]]` and `T = [[1, 1], [0, 1]]`.

See more: aganagic-shakirov-knot-homology-refined p.33
See more: aganagic-shakirov-knot-homology-refined p.41
See more: aganagic-shakirov-knot-homology-refined p.30
See more: aganagic-shakirov-knot-homology-refined p.29 -/
def IsRefinedKnotInvariant (n k β : ℕ) (z : ℂˣ) (μ : YoungDiagram) (m l : ℤ) (x : ℂ) : Prop :=
  IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) ∧ IsCoprime m l ∧
  μ.rowLen 0 ≤ μ.rowLen n + k ∧
  ∃ (r v : ℂˣ) (hz : z ^ (n + 1) = r) (B : Finset YoungDiagram) (M : B → symmetricLaurent ℂ n)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (P : Laurent ℂ n) (o : B)
    (S T : (Matrix B B ℂ)ˣ) (O : Matrix B B ℂ),
    IsRefinedLevel n k β r v ∧ (∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) ∧ o.1 = ⊥ ∧
    (∀ i j, S.val i j =
      refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i) ∧
    T.val = refinedTMatrix hM (Or.inr hz) 1 ∧ IsMacdonaldSpecialization r v μ P ∧
    (∀ i j, (S.val * O) i j = valueAtWeight r v z i P * S.val i j) ∧
    ∀ K : FreeGroup (Fin 2),
      (∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a) →
      x = ((FreeGroup.lift ![S, T] K).val * O * ((FreeGroup.lift ![S, T] K)⁻¹).val * S.val) o o /
        S.val o o

/-- The number `x` is the normalised invariant of the torus knot `(m, l)` in the colour `μ`, in the
refined Chern–Simons theory of `SU(N)` at level `k`, for `N = n + 1`, `z = q^(1/(2N))` and
`t = q^β`: the invariant of the knot divided by that of the unknot `(0, 1)`, which is not zero.  It
is `q^(ml|μ|²/(2N))` times the value at this level of the DAHA-Jones value of the knot
(`DAHA.TypeA.exists_isReducedKnotInvariant_iff`).

See more: aganagic-shakirov-knot-homology-refined p.41
Convention: this is the quotient of step 1 on p.41, in the framing of the torus, like the values there: that of the trefoil has the factor q^(3/N). -/
def IsReducedKnotInvariant (n k β : ℕ) (z : ℂˣ) (μ : YoungDiagram) (m l : ℤ) (x : ℂ) : Prop :=
  ∃ c c₀, IsRefinedKnotInvariant n k β z μ m l c ∧ IsRefinedKnotInvariant n k β z μ 0 1 c₀ ∧
    c₀ ≠ 0 ∧ x = c / c₀

/-- The rational function `x` of `q^(1/2)` and `t^(1/2)` is the normalised refined Chern–Simons
invariant of the torus knot `(m, l)` in the colour `μ`, for `SU(N)` with `N = n + 1`: whatever the
level `k`, the number `β` with `t = q^β` and the root `z = q^(1/(2N))`, the normalised invariant is
`q^(ml|μ|²/(2N))` times the value of `x`. For a torus knot and `N ≥ 2` there is exactly one such
`x` (`DAHA.TypeA.existsUnique_isRefinedInvariant`), its DAHA-Jones polynomial
(`DAHA.TypeA.isRefinedInvariant_iff_isJonesPolynomial`).

See more: aganagic-shakirov-knot-homology-refined p.41
Convention: p.41 finds that the quotients are a rational function of q, t and t^N. This is that function, for one N, of q^(1/2) and t^(1/2), as the framing needs. Its factor q^(ml|μ|²/(2N)), for the trefoil q^(3/N), is no rational function of these; x leaves it out. A colour has at most N rows. p.41 then writes the function with λ = t^N t^(1/2) q^(-1/2) for all N at once, which is left out here. -/
def IsRefinedInvariant (n : ℕ) (μ : YoungDiagram) (m l : ℤ)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) : Prop :=
  μ.colLen 0 ≤ n + 1 ∧ IsCoprime m l ∧ ∀ (k β : ℕ) (z : ℂˣ) (c : ℂ),
    IsReducedKnotInvariant n k β z μ m l c →
      MvPolynomial.IsRationalValue ![(z : ℂ) ^ (n + 1), ((z : ℂ) ^ (n + 1)) ^ β] x
        (c / (z ^ (m * l * μ.card ^ 2) : ℂˣ))

end DAHA.TypeA

end

import Canon.FieldTheory.Finite.PolynomialFactorization

open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F]

/-- The list `L = ((g_1, s_1), …, (g_t, s_t))` is a square-free decomposition of `f`: `f` has
positive degree, each `g_i` is monic, square-free and of positive degree, each `s_i` is positive,
the `g_i` are pairwise relatively prime, and `f = ∏ g_i ^ s_i` (so `f` is monic). Stated over any
field; the source's field is finite.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.3, unnumbered.
Catalogue: nt-def-square-free-decomposition. -/
def IsSquarefreeDecomposition (f : F[X]) (L : List (F[X] × ℕ)) : Prop :=
  0 < f.natDegree ∧
    (∀ p ∈ L, p.1.Monic ∧ 0 < p.1.natDegree ∧ Squarefree p.1 ∧ 0 < p.2) ∧
    (L.map Prod.fst).Pairwise IsCoprime ∧ (L.map fun p => p.1 ^ p.2).prod = f

/-- The list `L = ((g_1, k_1), …, (g_t, k_t))` solves the distinct-degree factorization instance
`f`: `f` is square-free of positive degree, each `g_i ≠ 1` is the product of the normalized
irreducible factors of `f` of degree `k_i`, and `f = ∏ g_i` (so `f` is monic and the `k_i` are
distinct). Stated over any field; the source's field is finite.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.4.1, unnumbered.
Catalogue: nt-def-distinct-degree-factorization. -/
def IsDistinctDegreeFactorization [DecidableEq F] (f : F[X]) (L : List (F[X] × ℕ)) : Prop :=
  Squarefree f ∧ 0 < f.natDegree ∧
    (∀ p ∈ L, p.1 ≠ 1 ∧ p.1 = ((normalizedFactors f).filter fun h => h.natDegree = p.2).prod) ∧
    (L.map Prod.fst).prod = f

end Polynomial

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `p`-th root of a polynomial all of whose exponents are divisible by `p = char F`, by
equation (20.2): `(∑ a_i X ^ (i p)) ^ (1 / p) = ∑ a_i ^ (p ^ (w - 1)) X ^ i`, where
`p ^ (w - 1) = q / p`: Mathlib's `contract p f = ∑ a_i X ^ i`, with each coefficient raised to the
power `q / p`. Defined for every `f` (coefficients at exponents prime to `p` are dropped).

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm SFD, §20.3.
Catalogue: nt-con-algorithm-sfd-square-free-decomposition. -/
noncomputable def pthRootPoly (f : F[X]) : F[X] :=
  ∑ n ∈ Finset.range ((contract (ringChar F) f).natDegree + 1),
    monomial n ((contract (ringChar F) f).coeff n ^ (Fintype.card F / ringChar F))

/-- The loop of Algorithm SFD from the state `(f, g, j, s)`, for `n` passes. A pass with `g ≠ 1`
is the inner-loop body: `f ← f / g`, `h ← gcd(f, g)`, `m ← g / h`, append `(m, j s)` if `m ≠ 1`,
`g ← h`, `j ← j + 1`. A pass with `g = 1 ≠ f` ends the inner loop and starts the next outer one:
`f ← f ^ (1/p)`, `s ← p s`, `j ← 1`, `g ← f / gcd(f, D(f))`. The loop stops once `f = g = 1`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm SFD, §20.3.
Catalogue: nt-con-algorithm-sfd-square-free-decomposition. -/
noncomputable def squarefreeDecompositionLoop :
    F[X] → F[X] → ℕ → ℕ → ℕ → List (F[X] × ℕ)
  | _, _, _, _, 0 => []
  | f, g, j, s, n + 1 =>
    if g ≠ 1 then
      let h := normalize (EuclideanDomain.gcd (f /ₘ g) g)
      (if g /ₘ h = 1 then [] else [(g /ₘ h, j * s)]) ++
        squarefreeDecompositionLoop (f /ₘ g) h (j + 1) s n
    else if f ≠ 1 then
      let r := pthRootPoly f
      squarefreeDecompositionLoop r (r /ₘ normalize (EuclideanDomain.gcd r (derivative r))) 1
        (ringChar F * s) n
    else []

/-- Algorithm SFD on a monic `f`: start with `j = s = 1`, `g = f / gcd(f, D(f))`, and run the loop
for `deg f` passes (each pass lowers `deg f`, so this is the source's output `L`).

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm SFD, §20.3.
Catalogue: nt-con-algorithm-sfd-square-free-decomposition. -/
noncomputable def squarefreeDecomposition (f : F[X]) : List (F[X] × ℕ) :=
  squarefreeDecompositionLoop f (f /ₘ normalize (EuclideanDomain.gcd f (derivative f))) 1 1
    f.natDegree

/-- The loop of Algorithm DDF from the state `(f, h, k)`, for `n` passes: while `f ≠ 1`, set
`h ← h ^ q mod f`, `k ← k + 1`, `g ← gcd(h - X, f)`; if `g ≠ 1`, append `(g, k)`, `f ← f / g` and
`h ← h mod f`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm DDF, §20.4.1.
Catalogue: nt-con-distinct-degree-factorization-algorithm. -/
noncomputable def distinctDegreeFactorizationLoop : F[X] → F[X] → ℕ → ℕ → List (F[X] × ℕ)
  | _, _, _, 0 => []
  | f, h, k, n + 1 =>
    if f = 1 then [] else
      let h' := h ^ Fintype.card F %ₘ f
      let g := normalize (EuclideanDomain.gcd (h' - X) f)
      if g = 1 then distinctDegreeFactorizationLoop f h' (k + 1) n
      else (g, k + 1) :: distinctDegreeFactorizationLoop (f /ₘ g) (h' %ₘ (f /ₘ g)) (k + 1) n

/-- Algorithm DDF on a monic square-free `f`: start with `h = X mod f`, `k = 0`, and run the loop
for `deg f` passes (the largest degree of an irreducible factor is at most `deg f`).

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm DDF, §20.4.1.
Catalogue: nt-con-distinct-degree-factorization-algorithm. -/
noncomputable def distinctDegreeFactorization (f : F[X]) : List (F[X] × ℕ) :=
  distinctDegreeFactorizationLoop f (X %ₘ f) 0 f.natDegree

/-- The loop of Algorithm IPT from `h`, for `n` rounds: set `h ← h ^ q mod f`; output `false` as
soon as `gcd(h - X, f) ≠ 1`, and `true` if all `n` rounds pass.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm IPT, §20.1.
Catalogue: nt-con-rabin-s-irreducibility-test. -/
noncomputable def rabinIrreducibilityTestLoop (f : F[X]) : F[X] → ℕ → Bool
  | _, 0 => true
  | h, n + 1 =>
    let h' := h ^ Fintype.card F %ₘ f
    if normalize (EuclideanDomain.gcd (h' - X) f) = 1 then rabinIrreducibilityTestLoop f h' n
    else false

/-- Rabin's irreducibility test (Algorithm IPT) on a monic `f` of degree `ℓ`: starting from
`h = X mod f`, run `⌊ℓ / 2⌋` rounds of the loop. Degenerate case decided here: `ℓ = 0` (outside the
source's `ℓ > 0`) outputs `false`, so that the output is `true` exactly on irreducible monic `f`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm IPT, §20.1.
Catalogue: nt-con-rabin-s-irreducibility-test. -/
noncomputable def rabinIrreducibilityTest (f : F[X]) : Bool :=
  decide (0 < f.natDegree) && rabinIrreducibilityTestLoop f (X %ₘ f) (f.natDegree / 2)

/-- The candidate of Algorithm RIP with coefficients `c`: `X ^ ℓ + ∑_{i < ℓ} c_i X ^ i`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm RIP, §20.1.
Catalogue: nt-con-algorithm-rip-random-generation-of-a-monic-irreducible-polyn. -/
noncomputable def ripCandidate (ℓ : ℕ) (c : Fin ℓ → F) : F[X] :=
  X ^ ℓ + ∑ i : Fin ℓ, C (c i) * X ^ (i : ℕ)

/-- Algorithm RIP on input `ℓ`, run on the coin sequence `ρ`, after `n` rounds: round `m` forms the
candidate with coefficients `ρ m` and tests it with Algorithm IPT; the output is the first candidate
passing the test (`some f`), or `none` if no round so far has produced one.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm RIP, §20.1.
Catalogue: nt-con-algorithm-rip-random-generation-of-a-monic-irreducible-polyn. -/
noncomputable def randomIrreduciblePolynomial (ℓ : ℕ) (ρ : ℕ → Fin ℓ → F) : ℕ → Option F[X]
  | 0 => none
  | n + 1 => (randomIrreduciblePolynomial ℓ ρ n).or
      (if rabinIrreducibilityTest (ripCandidate ℓ (ρ n)) then some (ripCandidate ℓ (ρ n)) else none)

/-- The Cantor–Zassenhaus algorithm on a monic square-free `f`, run on the coin sequence `ρ` of
Algorithm EDF for `n` rounds: Algorithm DDF splits `f` into pairs `(g, k)`, and Algorithm EDF splits
each `g` into its irreducible factors of degree `k`; the output is the union of these sets.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.4, unnumbered
(introduction).
Catalogue: nt-con-cantor-zassenhaus-algorithm. -/
noncomputable def cantorZassenhaus (f : F[X]) (ρ : ℕ → F[X] → F[X]) (n : ℕ) : Finset F[X] :=
  (distinctDegreeFactorization f).toFinset.biUnion fun p => equalDegreeFactorization p.2 p.1 ρ n

end FiniteField

import Canon.Data.ZMod.Elementary
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

namespace Polynomial

variable {F : Type*} [Field F]

/-- The set `H` solves the equal-degree factorization instance `(f, k)`: `f` has positive degree
and `H` is a set of distinct monic irreducible polynomials of degree `k` whose product is `f`. The
problem is, given `f` and `k` with such an `H` promised to exist, to compute `H`; `r = ℓ / k` is
its cardinality. Stated over any field; the source's field is finite.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.4.2, unnumbered.
Catalogue: nt-def-equal-degree-factorization. -/
def IsEqualDegreeFactorization (k : ℕ) (f : F[X]) (H : Finset F[X]) : Prop :=
  0 < f.natDegree ∧ (∀ g ∈ H, g.Monic ∧ Irreducible g ∧ g.natDegree = k) ∧ ∏ g ∈ H, g = f

end Polynomial

namespace FiniteField

variable (F : Type*) [Field F] [Fintype F]

/-- The polynomial `M_k = X ^ ((q ^ k - 1) / 2) - 1` used by equal-degree factorization when `q`
is odd: on a nonzero `α` in a degree-`k` extension it takes the value `0` or `-2` according to
whether `α` is a square. Defined for every `F`; the source uses it only for odd `q`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, equation (20.5).
Catalogue: nt-not-the-polynomial-m-k-for-odd-characteristic. -/
noncomputable def edfEulerPolynomial (k : ℕ) : F[X] :=
  X ^ ((Fintype.card F ^ k - 1) / 2) - 1

/-- The trace polynomial `M_k = ∑_{j < wk} X ^ (2 ^ j)` used by equal-degree factorization when
`q = 2 ^ w`, where `wk = log₂ (q ^ k)`: on a field `E_i` with `q ^ k` elements it is the absolute
trace `Tr_{E_i/F_2}`. Defined for every `F`; the source uses it only in characteristic `2`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.4.2, equation (20.4).
Catalogue: nt-not-trace-polynomial-m-k-for-characteristic-2-equal-degree-facto. -/
noncomputable def edfTracePolynomial (k : ℕ) : F[X] :=
  ∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F ^ k)), X ^ (2 ^ j)

variable {F} [DecidableEq F]

/-- One splitting step of Algorithm EDF on `h` at the random element `α = [g]_h`: with `M_k` the
trace polynomial in characteristic `2` and the Euler polynomial otherwise, let
`d = gcd(rep(M_k(α)), h)` (monic); return `{h}` if `d = 1` or `d = h`, and `{d, h / d}` otherwise.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm EDF
(unnumbered algorithm box).
Catalogue: nt-con-equal-degree-factorization. -/
noncomputable def edfSplit (k : ℕ) (h g : F[X]) : Finset F[X] :=
  let M := if ringChar F = 2 then edfTracePolynomial F k else edfEulerPolynomial F k
  let d := normalize (EuclideanDomain.gcd (M.comp g %ₘ h) h)
  if d = 1 ∨ d = h then {h} else {d, h /ₘ d}

/-- Algorithm EDF on input `(f, k)`, run on the coin sequence `ρ`: the set `H` after `n` rounds.
Initially `H = {f}`; a round with `|H| < r = ℓ / k` replaces each `h ∈ H` by `edfSplit k h (ρ n h)`
(`ρ n h` represents the random `α ∈ F[X]/(h)` of round `n`); once `|H| = r`, `H` is the output.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm EDF
(unnumbered algorithm box).
Catalogue: nt-con-equal-degree-factorization. -/
noncomputable def equalDegreeFactorization (k : ℕ) (f : F[X]) (ρ : ℕ → F[X] → F[X]) :
    ℕ → Finset F[X]
  | 0 => {f}
  | n + 1 =>
    let H := equalDegreeFactorization k f ρ n
    if H.card = f.natDegree / k then H else H.biUnion fun h => edfSplit k h (ρ n h)

variable (F)

/-- The Berlekamp subalgebra `B = {α ∈ E | α ^ q = α}` of `E = F[X]/(f)`: the subalgebra fixed by
the Frobenius `F`-algebra endomorphism `σ(α) = α ^ q`. Defined for every `f`; the source assumes
`f` monic square-free of positive degree, where `dim_F B` is the number of irreducible factors.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.5, unnumbered
(prose definition).
Catalogue: nt-def-berlekamp-subalgebra. -/
noncomputable def berlekampSubalgebra (f : F[X]) : Subalgebra F (AdjoinRoot f) :=
  AlgHom.equalizer (frobeniusAlgHom F (AdjoinRoot f)) (AlgHom.id F (AdjoinRoot f))

/-- The `F`-linear map `ρ = σ - id` on `E = F[X]/(f)`, `ρ(α) = α ^ q - α`, whose kernel is the
Berlekamp subalgebra.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §20.5, Stage 1,
unnumbered.
Catalogue: nt-con-the-f-linear-map-on-e. -/
noncomputable def berlekampMap (f : F[X]) : AdjoinRoot f →ₗ[F] AdjoinRoot f :=
  (frobeniusAlgHom F (AdjoinRoot f)).toLinearMap - LinearMap.id

variable {F}

/-- The `ℓ × ℓ` matrix `Q` of Algorithm B1, `ℓ = deg f`: row `i` (from `0`) is the coordinate
vector of `(ξ ^ i) ^ q = rep(X ^ (i q))` in the basis `1, ξ, …, ξ ^ (ℓ - 1)` of `E`, minus the
`i`-th unit vector; so row `i` encodes `ρ(ξ ^ i)`. Meaningful for `f` monic.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm B1
(unnumbered algorithm box).
Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
noncomputable def berlekampMatrix (f : F[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) F :=
  Matrix.of (fun i j : Fin f.natDegree => (X ^ ((i : ℕ) * Fintype.card F) %ₘ f).coeff j) - 1

/-- The output space of Algorithm B1: the image in `E` of the row null space `{v | v Q = 0}` of the
Berlekamp matrix under `v ↦ ∑ v_i ξ ^ i`. Gaussian elimination returns a basis `β_1, …, β_r` of
this space, and `r` is its dimension.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm B1
(unnumbered algorithm box).
Catalogue: nt-con-berlekamp-s-algorithm-stage-1-basis-for-the-berlekamp-subalg. -/
noncomputable def berlekampStageOne (f : F[X]) : Submodule F (AdjoinRoot f) :=
  (LinearMap.ker (berlekampMatrix f).vecMulLinear).map
    (Fintype.linearCombination F fun i : Fin f.natDegree => AdjoinRoot.root f ^ (i : ℕ))

/-- Algorithm B2 on `f` with representatives `g_1, …, g_r` of a basis of the Berlekamp subalgebra,
run on the coin sequence `c`: the set `H` after `n` rounds. Initially `H = {f}`; a round with
`|H| < r` draws `c n ∈ F ^ r`, sets `g = ∑ c_i g_i` and replaces each `h ∈ H` by `edfSplit 1 h g`
(the split by `M_1` at `[g]_h`); once `|H| = r`, `H` is the output.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, Algorithm B2
(unnumbered algorithm box).
Catalogue: nt-con-berlekamp-s-algorithm-stage-2-splitting-via-the-berlekamp-su. -/
noncomputable def berlekampSplitting (f : F[X]) {r : ℕ} (g : Fin r → F[X]) (c : ℕ → Fin r → F) :
    ℕ → Finset F[X]
  | 0 => {f}
  | n + 1 =>
    let H := berlekampSplitting f g c n
    if H.card = r then H else H.biUnion fun h => edfSplit 1 h (∑ i, c n i • g i)

end FiniteField

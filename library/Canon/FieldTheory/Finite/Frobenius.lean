import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.Trace.Defs

namespace FiniteField

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ)

/-- The subfield `F_q` of a field `K` of characteristic `p`, for `q = p ^ n` with `n ≥ 1`: the
set `{x ∈ K | x ^ q = x}` of fixed points of the `n`-th iterate of the Frobenius `x ↦ x ^ p`.
For `K = k̄` algebraically closed it is the unique subfield of `k̄` with `q` elements, as in the
source; in general it is the unique subfield with `q` elements when one exists, and smaller
otherwise (in `F_p` itself it is `F_p` for every `n`). The source's `q` is a power of `p` with
positive exponent (there is no field with one element), so `n = 0` is excluded by `[NeZero n]`.

See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, (0.1), p. 134.
Catalogue: rt-not-standing-fields-primes. -/
def fixedSubfield [NeZero n] : Subfield K :=
  (iterateFrobenius K p n).eqLocusField (RingHom.id K)

/-- Membership in `F_q ⊆ K` is the equation `x ^ q = x`.

See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, (0.1), p. 134.
Catalogue: rt-not-standing-fields-primes. -/
@[simp] theorem mem_fixedSubfield [NeZero n] {x : K} : x ∈ fixedSubfield K p n ↔ x ^ p ^ n = x :=
  Iff.rfl

end FiniteField

namespace AddChar

variable {K : Type*} (L : Type*) {R : Type*} [Field K] [Field L] [Algebra K L] [CommMonoid R]

/-- The transfer `ψ_L = ψ ∘ Tr_{L/K}` of an additive character `ψ : K → R` to a finite extension
`L` of `K` along the trace: `ψ_L(x) = ψ(Tr_{L/K}(x))`. For the source's `ψ : F_p → Q̄_ℓ^×` fixed
nontrivial and `L = F_q` this is `ψ_q`; the definition is stated for any field extension `L/K` and
any commutative monoid of values. If `L/K` is not finite, `Algebra.trace K L` is zero and `ψ_L` is
the trivial character; the source only uses finite extensions of finite fields.

See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, (0.2), p. 134.
Catalogue: rt-def-additive-character-finite-field. -/
noncomputable def compTrace (ψ : AddChar K R) : AddChar L R :=
  ψ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom

/-- The value of `ψ_L` at `x` is `ψ(Tr_{L/K}(x))`.

See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, (0.2), p. 134.
Catalogue: rt-def-additive-character-finite-field. -/
@[simp] theorem compTrace_apply (ψ : AddChar K R) (x : L) :
    ψ.compTrace L x = ψ (Algebra.trace K L x) :=
  rfl

end AddChar

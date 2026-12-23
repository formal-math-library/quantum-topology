import Canon.Algebra.Central.PositiveInvolution
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.NumberTheory.NumberField.CMField

open Module

section Cone

variable (k B : Type*) [CommRing k] [PartialOrder k] [Ring B] [Algebra k B] [StarRing B]

/-- The *positive cone* `B₊ ⊆ B_sym` of an algebra with involution `(B, *)` over an ordered ring
`k` (Kottwitz: `k = ℝ`, `B` finite-dimensional semisimple): the symmetric elements `b = b*` whose
form `(x, y)_b = Tr_{B/k}(x b y*)` is positive definite, i.e. `Tr_{B/k}(x b x*) > 0` for every
nonzero `x`. Here `b ↦ (·,·)_b` identifies `B_sym` with the symmetric forms on `B` satisfying
`(c x, y) = (x, c* y)`. Writing the form as `Tr(x* b y)` (`B` as a right module) or `Tr(b y x*)`
gives the same set (substitute `x ↦ x*`; cyclicity of the trace). For a `k`-linear involution,
`1 ∈ B₊` iff `*` is positive (`IsPositiveInvolution k B`); without `k`-linearity `B₊` can contain
`1` for a non-positive `*` (`ℂ` as a `ℂ`-algebra with complex conjugation). For `B = ℂ` with
complex conjugation over `ℝ` it is the set of positive reals. If `B` is not free of finite rank
over `k` the trace is `0` and `B₊ = ∅` unless `B = 0`; the zero algebra has `B₊ = {0}` (every
condition is vacuous).

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §2, unnumbered
(Definition).
Catalogue: nt-def-positive-elements-b-of-b-sym. -/
def positiveSelfAdjoint : Set B :=
  {b | b ∈ selfAdjoint B ∧
    ∀ x : B, x ≠ 0 → 0 < LinearMap.trace k B (LinearMap.mulLeft k (x * b * star x))}

end Cone

section Kind

variable (k B : Type*) [CommRing k] [Ring B] [Algebra k B] [StarRing B]

/-- An involution `*` (`star`) of a `k`-algebra `B` (Kottwitz: a simple `ℚ`-algebra, `*` positive)
is *of the first kind* if it fixes every element of the centre `F` of `B`, i.e. `F = F₀`, the
fixed field of `*` on `F`. This implies `k`-linearity (the scalars are central). The definition is
stated for any algebra; Kottwitz's dichotomy first/second kind is exhaustive for simple `B`
(centre a field). The zero algebra is of the first kind.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §5, prose.
Catalogue: nt-def-involution-of-the-first-resp-second-kind. -/
def IsInvolutionOfFirstKind : Prop :=
  ∀ z ∈ Subalgebra.center k B, star z = z

/-- A `k`-linear involution `*` (`star`, fixing the scalars `algebraMap k B c`) of a `k`-algebra `B`
is *of the second kind* if it is nontrivial on the centre `F` of `B`, i.e. `F ≠ F₀`. For `B` simple
over `ℚ` with `*` positive, `F₀` is totally real and `F` is a totally complex quadratic extension
of `F₀` (a CM field); that is a consequence, not part of the definition. `k`-linearity is
required: complex conjugation on `ℂ` is of the second kind over `ℝ` but is not an involution of
the `ℂ`-algebra `ℂ`. For simple `B` this is type (A) of `IsOfAlbertType`. The zero algebra is not
of the second kind.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §5, prose.
Catalogue: nt-def-involution-of-the-first-resp-second-kind. -/
def IsInvolutionOfSecondKind : Prop :=
  (∀ c : k, star (algebraMap k B c) = algebraMap k B c) ∧
    ∃ z ∈ Subalgebra.center k B, star z ≠ z

end Kind

namespace NumberField

universe u

/-- A *CM-algebra* is a commutative ring `F` isomorphic to a finite product `∏ᵢ Kᵢ` of CM fields:
number fields `Kᵢ` each a CM field (Mathlib's `NumberField.IsCMField`, quadratic over the maximal
real subfield). A ring isomorphism of `ℚ`-algebras is automatically `ℚ`-linear, so no
`ℚ`-algebra structure is fixed. The index set is a finite type; the empty product is allowed, so
the zero ring is a CM-algebra (the literal reading of ⸢a finite product⸣; Kottwitz's `F` in §13
is nonzero in every use). A single CM field is a CM-algebra; `ℚ` and, more generally, totally
real fields are not.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §13, prose,
unnumbered.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 14.9.
See more: Milne, Introduction to Shimura varieties, Definition 14.9.
Catalogue: nt-def-cm-algebra. -/
def IsCMAlgebra (F : Type u) [CommRing F] : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (K : ι → Type u) (_ : ∀ i, Field (K i))
    (_ : ∀ i, NumberField (K i)), (∀ i, IsCMField (K i)) ∧ Nonempty (F ≃+* ∀ i, K i)

/-- The involution `*` (`star`) of a commutative ring `F` is the *canonical involution* of a
CM-algebra: on each factor of `F ⊗_ℚ ℝ ≅ ℂ × ⋯ × ℂ` it induces complex conjugation, i.e.
`φ (x*) = conj (φ x)` for every ring homomorphism `φ : F → ℂ` (the factors of `F ⊗ ℝ` are indexed
by the complex embeddings of `F` up to conjugation). For a CM-algebra the complex embeddings
separate points, so this determines `*`; on a CM field it is `IsCMField.complexConj`. Existence,
uniqueness and positivity of this involution for a CM-algebra are statements, not built in. On a
ring with no complex embedding the condition is vacuous.

See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §13, prose,
unnumbered.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, Definition 14.9.
See more: Milne, Introduction to Shimura varieties, Definition 14.9.
Catalogue: nt-def-cm-algebra. -/
def IsCMInvolution (F : Type*) [CommRing F] [StarRing F] : Prop :=
  ∀ (φ : F →+* ℂ) (x : F), φ (star x) = star (φ x)

end NumberField

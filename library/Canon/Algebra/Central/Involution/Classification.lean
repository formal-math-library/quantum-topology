import Canon.Algebra.Central.PositiveInvolution.Cone

open Module

universe u

/-- An *involution* of a `k`-algebra `B`: a `k`-linear map `b ↦ b*` of `B` to itself that
reverses products, `(ab)* = b* a*`, and is involutive, `b** = b` (hence bijective, with inverse
itself). The source's `k` is a field of characteristic zero; here `k` is any commutative
semiring, since neither the definition nor its consequences `1* = 1`, `c* = c` (`c ∈ k`) need
more. The identity is an involution of every commutative algebra and the transpose is one of
`M_n(k)`. Complex conjugation is an involution of the `ℝ`-algebra `ℂ` but not of the `ℂ`-algebra
`ℂ` (it is not `ℂ`-linear). The zero algebra has exactly one involution.

See more: Milne, Introduction to Shimura varieties, p. 79, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-involution-of-an-algebra. -/
structure AlgInvo (k B : Type*) [CommSemiring k] [Semiring B] [Algebra k B]
    extends B →ₗ[k] B where
  /-- The involution reverses products: `(a b)* = b* a*`. -/
  map_mul_rev' : ∀ a b, toFun (a * b) = toFun b * toFun a
  /-- The involution is involutive: `b** = b`. -/
  involutive' : ∀ b, toFun (toFun b) = b

namespace AlgInvo

variable {k B : Type*}

/-- An involution of a `k`-algebra is applied as its underlying `k`-linear map.

See more: Milne, Introduction to Shimura varieties, p. 79, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-involution-of-an-algebra. -/
instance [CommSemiring k] [Semiring B] [Algebra k B] : CoeFun (AlgInvo k B) fun _ => B → B :=
  ⟨fun σ => σ.toLinearMap⟩

/-- The involution `σ` as a `StarRing` structure on `B` (`star = σ`), the form in which the
library states properties of an algebra with involution. It is a term, not an instance: use it
with `letI`. Its `star` fixes the scalars, `star (algebraMap k B c) = algebraMap k B c`, which is
the `k`-linearity condition of `IsOfAlbertType` and `IsInvolutionOfSecondKind`.

See more: Milne, Introduction to Shimura varieties, p. 79, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-involution-of-an-algebra. -/
@[instance_reducible]
def toStarRing [CommSemiring k] [Semiring B] [Algebra k B] (σ : AlgInvo k B) : StarRing B where
  star := σ
  star_involutive := σ.involutive'
  star_mul := σ.map_mul_rev'
  star_add := σ.map_add'

variable [CommRing k] [Ring B] [Algebra k B]

/-- An involution `σ` of a `k`-algebra `B` is *of the first kind* if it fixes every element of
the centre of `B` (`IsInvolutionOfFirstKind` for `star = σ`). The zero algebra's involution is of
the first kind; the transpose of `M_n(k)` is of the first kind.

See more: Milne, Introduction to Shimura varieties, p. 79, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-involution-of-an-algebra. -/
def IsFirstKind (σ : AlgInvo k B) : Prop :=
  letI := σ.toStarRing
  IsInvolutionOfFirstKind k B

/-- An involution `σ` of a `k`-algebra `B` is *of the second kind* if it moves some element of
the centre of `B` (`IsInvolutionOfSecondKind` for `star = σ`; its `k`-linearity clause holds for
every `AlgInvo`). So it is of the second kind exactly when it is not of the first kind. Complex
conjugation, as an involution of the `ℝ`-algebra `ℂ`, is of the second kind.

See more: Milne, Introduction to Shimura varieties, p. 79, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 323, prose.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §1, unnumbered.
Catalogue: nt-def-involution-of-an-algebra. -/
def IsSecondKind (σ : AlgInvo k B) : Prop :=
  letI := σ.toStarRing
  IsInvolutionOfSecondKind k B

end AlgInvo

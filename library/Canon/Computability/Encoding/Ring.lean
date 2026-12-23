import Canon.Computability.Encoding.LinearAlgebra
import Canon.RingTheory.SimpleModule.FiniteDimensionalAlgebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.LocalRing.Defs

namespace Computability

/-- A *code of a ring with finitely generated additive group* (Lenstra §2.7): the sequence
`d = (d_1, …, d_t)` of nonnegative integers giving the additive group `⊕_i ℤ/d_iℤ` (`d_i = 0` is
a factor `ℤ`), and the multiplication map `A ⊗ A → A`, given by the integer sequence `mul i j`
denoting the product `e_i e_j` of the `i`-th and `j`-th standard generators.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.7, unnumbered.
Catalogue: nt-con-encoding-of-a-ring. -/
structure RingCode where
  /-- The orders `d_i` of the cyclic factors of the additive group (`0` for `ℤ`). -/
  d : List ℕ
  /-- `mul i j` is an integer sequence whose image in `⊕ ℤ/d_lℤ` is `e_i e_j`. -/
  mul : Fin d.length → Fin d.length → Fin d.length → ℤ

/-- The ring `A` is *presented* by the ring code `c`: some additive isomorphism
`φ : A ≃ ⊕_i ℤ/d_iℤ` carries the product of the preimages of the `i`-th and `j`-th standard
generators to the element denoted by `c.mul i j`. Since the generators generate `A` additively,
this determines the multiplication of `A`, so `c` determines `A` up to isomorphism.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.7, unnumbered.
Catalogue: nt-con-encoding-of-a-ring. -/
def RingCode.Presents (c : RingCode) (A : Type*) [Ring A] : Prop :=
  ∃ φ : A ≃+ ZModPi c.d, ∀ i j,
    φ (φ.symm (Pi.single i 1) * φ.symm (Pi.single j 1)) = ZModPi.ofInts c.d (c.mul i j)

/-- A *code of an algebra with a finite basis* over `k` (Lenstra §2.7, the case of an additive
group that is a finite-dimensional `ℚ`-vector space, `k = ℚ`; and §2.8, `k = 𝔽_p`): the dimension
`n` and the structure constants `table i j l = a_{ij}^l`, with `e_i e_j = ∑_l a_{ij}^l e_l`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.7, unnumbered.
Catalogue: nt-con-encoding-of-a-ring. -/
structure AlgebraCode (k : Type*) where
  /-- The dimension `n`. -/
  n : ℕ
  /-- The structure constants: `table i j l` is the `l`-th coordinate of `e_i e_j`. -/
  table : Fin n → Fin n → Fin n → k

/-- The `k`-algebra `A` is *presented* by the code `c`: some basis `(e_i)_{i < n}` of `A` over `k`
has the structure constants `c.table` (Canon's `Module.Basis.structureConstants`).

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.7, unnumbered.
Catalogue: nt-con-encoding-of-a-ring. -/
def AlgebraCode.Presents {k : Type*} [CommSemiring k] (c : AlgebraCode k) (A : Type*)
    [Semiring A] [Algebra k A] : Prop :=
  ∃ b : Module.Basis (Fin c.n) k A, ∀ i j l, b.structureConstants i j l = c.table i j l

/-- A *code of a finite field* (Lenstra §2.8): a number `p` and an algebra code over `𝔽_p`,
i.e. the degree `n` and `n³` elements `a_{ijk}` of `𝔽_p`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.8, unnumbered.
Catalogue: nt-con-encoding-of-a-finite-field. -/
structure FiniteFieldCode where
  /-- The characteristic `p`. -/
  p : ℕ
  /-- The degree `n` and the structure constants `a_{ijk} ∈ 𝔽_p`. -/
  toAlgebraCode : AlgebraCode (ZMod p)

/-- The field `F` (an `𝔽_p`-algebra) is *presented* by the finite field code `c`: there is a
basis `e_1, …, e_n` of `F` over `𝔽_p` with `e_i e_j = ∑_k a_{ijk} e_k` for all `i, j`. Such an
`F` has `p^n` elements, `p` is prime and `n ≥ 1`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.8, unnumbered.
Catalogue: nt-con-encoding-of-a-finite-field. -/
def FiniteFieldCode.Presents (c : FiniteFieldCode) (F : Type*) [Field F]
    [Algebra (ZMod c.p) F] : Prop :=
  c.toAlgebraCode.Presents F

end Computability

namespace Module.Basis

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A basis `b` of `L` over `K`, indexed by the automorphism group `Aut_K(L)`, is a *normal
basis* if it is the orbit of the element `b 1` under the automorphisms: `b σ = σ (b 1)` for every
`σ`. Then `{σ α : σ ∈ Gal(L/K)}` with `α = b 1` is a basis of `L` over `K`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.8, unnumbered.
Catalogue: nt-def-normal-basis. -/
def IsNormal (b : Basis (L ≃ₐ[K] L) K L) : Prop :=
  ∀ σ, b σ = σ (b 1)

end Module.Basis

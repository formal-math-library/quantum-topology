import Canon.Computability.Encoding.Ring
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

namespace Computability

/-- A *code of a number field* (Lenstra §2.9): the degree `n` and a system of `n³` rational
numbers `a_{ijk}` describing the multiplication `K ⊗_ℚ K → K` on a `ℚ`-basis of `K`, i.e. the
general ring code of §2.7 in the case of a finite-dimensional `ℚ`-vector space.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.9, unnumbered.
Catalogue: nt-con-encoding-of-a-number-field. -/
abbrev NumberFieldCode : Type := AlgebraCode ℚ

/-- The number field `K` is *presented* by the code `c`: some `ℚ`-basis `e_1, …, e_n` of `K` has
`e_i e_j = ∑_k a_{ijk} e_k` for all `i, j`. The code then determines `K` up to isomorphism, and
`n = [K : ℚ]`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.9, unnumbered.
Catalogue: nt-con-encoding-of-a-number-field. -/
def NumberFieldCode.Presents (c : NumberFieldCode) (K : Type*) [Field K] [NumberField K] :
    Prop :=
  AlgebraCode.Presents c K

/-- A *ring code of an order* (Lenstra §2.10, first encoding): the rank `n` and a system of `n³`
integers `a_{ijk}` describing the multiplication of the order `A` on a `ℤ`-basis of `A`. The
same data encode the number field `A ⊗_ℤ ℚ`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.10, unnumbered.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
abbrev OrderCode : Type := AlgebraCode ℤ

/-- The subring `A` of the number field `K` is *presented* by the ring code `c`: `A` has a
`ℤ`-basis `ω_1, …, ω_n` with `ω_i ω_j = ∑_k a_{ijk} ω_k`, and `n = [K : ℚ]`, so that
`A ⊗_ℤ ℚ = K` and `A` is an order of `K`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.10, unnumbered.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
def OrderCode.Presents (c : OrderCode) {K : Type*} [Field K] [NumberField K] (A : Subring K) :
    Prop :=
  c.n = Module.finrank ℚ K ∧ AlgebraCode.Presents c A

/-- A *generators code of an order* (Lenstra §2.10, second encoding): a code of the number
field `K`, a finite sequence of elements of `K`, each given by its coordinates on the basis of
the code, and whether they generate the order as a ring (`asRing = true`) or as an abelian
group (`asRing = false`).

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.10, unnumbered.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
structure OrderGeneratorsCode where
  /-- The code of the number field `K`. -/
  field : NumberFieldCode
  /-- The generators, by their coordinates on the basis of `field`. -/
  gens : List (Fin field.n → ℚ)
  /-- `true`: the generators generate the order as a ring; `false`: as an abelian group. -/
  asRing : Bool

/-- The subring `A` of the number field `K` is *presented* by the generators code `c`: `A` is an
order of `K`, and for some `ℚ`-basis of `K` with the structure constants of `c.field`, the
elements of `K` with the coordinates `c.gens` generate `A` as a ring (if `c.asRing`) or as an
abelian group (otherwise).

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.10, unnumbered.
Catalogue: nt-con-encoding-of-an-order-in-a-number-field. -/
def OrderGeneratorsCode.Presents (c : OrderGeneratorsCode) {K : Type*} [Field K] [NumberField K]
    (A : Subring K) : Prop :=
  A.IsOrder ∧ ∃ b : Module.Basis (Fin c.field.n) ℚ K,
    (∀ i j l, b.structureConstants i j l = c.field.table i j l) ∧
      if c.asRing then Subring.closure (b.equivFun.symm '' {v | v ∈ c.gens}) = A
      else AddSubgroup.closure (b.equivFun.symm '' {v | v ∈ c.gens}) = A.toAddSubgroup

end Computability

namespace Subring.IsOrder

variable {K : Type*} [Field K] [NumberField K] {A : Subring K}

/-- The *discriminant* `Δ_A` of an order `A` of the number field `K`: the determinant of the
matrix `(Tr_{K/ℚ}(ω_i ω_j))_{i,j}` for a `ℤ`-basis `ω_1, …, ω_n` of `A`. Here the basis is
`Module.finBasis ℤ A`, and the value is `Algebra.discr ℚ` of its image in `K`. It is a nonzero
integer, and for `A = 𝒪_K` it is the discriminant `NumberField.discr K` of `K`.

See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.10, unnumbered.
Catalogue: nt-def-discriminant-2. -/
noncomputable def discr (h : A.IsOrder) : ℚ :=
  haveI := h.finite
  Algebra.discr ℚ fun i => (Module.finBasis ℤ A i : K)

end Subring.IsOrder

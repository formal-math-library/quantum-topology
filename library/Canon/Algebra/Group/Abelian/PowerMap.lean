import Canon.NumberTheory.LegendreSymbol.Elementary
import Mathlib.Data.Int.ModEq

namespace Subgroup

variable {G : Type*} [CommGroup G]

/-- The subgroup `K` of an abelian group is the internal direct product of the subgroups `H₁` and
`H₂`: `H₁ ∩ H₂ = {1}` and `K = H₁H₂` is their product (the subgroup they generate).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.4, unnumbered
(prose after Theorem 6.25).
Catalogue: nt-def-internal-direct-product. -/
@[to_additive AddSubgroup.IsInternalDirectSum /-- The subgroup `K` of an additive abelian group is
the internal direct sum (Shoup's internal direct product) of the subgroups `H₁` and `H₂`:
`H₁ ∩ H₂ = {0}` and `K = H₁ + H₂` is their sum.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §6.4, unnumbered
(prose after Theorem 6.25).
Catalogue: nt-def-internal-direct-product. -/]
def IsInternalDirectProduct (H₁ H₂ K : Subgroup G) : Prop :=
  H₁ ⊓ H₂ = ⊥ ∧ H₁ ⊔ H₂ = K

end Subgroup

namespace ZMod

/-- The integer `b` is a square root of the integer `a` modulo `n`: `a` is a quadratic residue
modulo `n` (prime to `n` and a square modulo `n`) and `a ≡ b² (mod n)`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §2.8, unnumbered
(prose, same sentence as the definition of quadratic residue).
Catalogue: nt-def-square-root-modulo-n. -/
def IsSquareRoot (n : ℕ) (a b : ℤ) : Prop :=
  IsQuadraticResidue n a ∧ a ≡ b ^ 2 [ZMOD n]

end ZMod

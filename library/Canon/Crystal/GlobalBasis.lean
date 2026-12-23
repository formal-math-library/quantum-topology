/-
Global bases of the negative part of a quantum group and of its integrable highest weight modules.
-/
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.QuantumGroup.IntegrableForm
import Canon.Crystal.Infinity
import Canon.Crystal.HighestWeight

/-!
# Global bases

Let `f = QuantumGroup.LusztigAlgebraB C` be the negative part of the quantum group of a Cartan
datum over `ℚ(q)` and let `V(lam) = QuantumGroup.IntegrableModule W lam hlam` be the integrable
highest weight module of a dominant weight `lam` of a weight lattice `W`.  Kashiwara's lower
global basis consists of the elements of the integral form over `ℚ[q, q⁻¹]` that lie in the
crystal lattice `L`, are fixed by the bar involution and whose class in `L / q L` belongs to the
crystal.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.globalBasis C`: the lower global basis `{G(b) : b ∈ B(∞)}` of `f`.
* `QuantumGroup.IntegrableModule.globalBasis W lam hlam`: the lower global basis of `V(lam)`.
* `QuantumGroup.IntegrableModule.canonicalBasis W lam hlam`: Lusztig's canonical basis of
  `V(lam)`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Kashiwara's lower global basis of the negative part of the quantum group: the set of the
elements `G` that lie in the `ℚ[q, q⁻¹]`-form `U_A⁻` and in the crystal lattice `L(∞)`, are fixed
by the bar involution, and whose class in `L(∞) / q L(∞)` belongs to the crystal `B(∞)`.  For
`b` in `B(∞)`, the member with class `b` is written `G(b)`.

The set with Lusztig's integral form `A_f` over `ℤ[q, q⁻¹]` in the place of `U_A⁻` is
`QuantumGroup.LusztigAlgebraB.integralGlobalBasis C`.

See more: standard textbooks
Convention: the members are asked to lie in Kashiwara's form over `ℚ[q, q⁻¹]`, not in Lusztig's form `A_f` over `ℤ[q, q⁻¹]`; that they lie in `A_f` is a theorem and not a part of the definition. The global basis is given as a set; existence and uniqueness of `G(b)` for each `b` are part of Kashiwara's theorem. -/
def globalBasis : Set (LusztigAlgebraB C) :=
  {G | G ∈ rationalForm C ∧ G ∈ crystalLattice C ∧ bar C G = G ∧
    ∃ x : crystalLattice C,
      (x : LusztigAlgebraB C) = G ∧ Submodule.Quotient.mk x ∈ crystal C}

end LusztigAlgebraB

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- Kashiwara's lower global basis of the integrable highest weight module `V(lam)`: the set of
the vectors `G` that lie in the `ℚ[q, q⁻¹]`-form `U_A⁻ • u_lam` and in the crystal lattice
`L(lam)`, are fixed by the bar involution of `V(lam)`, and whose class in `L(lam) / q L(lam)`
belongs to the crystal `B(lam)`.  For `b` in `B(lam)`, the member with class `b` is written
`G(b)`.

See more: standard textbooks
Convention: the global basis is given as a set; existence and uniqueness of `G(b)` for each `b` are part of Kashiwara's theorem. -/
def globalBasis : Set (IntegrableModule W lam hlam) :=
  {G | G ∈ rationalForm W lam hlam ∧ G ∈ crystalLattice W lam hlam ∧ bar W lam hlam G = G ∧
    ∃ x : crystalLattice W lam hlam,
      (x : IntegrableModule W lam hlam) = G ∧ Submodule.Quotient.mk x ∈ crystal W lam hlam}

/-- Lusztig's canonical basis of the integrable highest weight module `V(lam)`: the set of the
nonzero vectors `b • u_lam` with `b` in Lusztig's canonical basis of the negative part.

See more: standard textbooks -/
def canonicalBasis : Set (IntegrableModule W lam hlam) :=
  {x | x ≠ 0 ∧ ∃ b ∈ LusztigAlgebraB.canonicalBasis C, x = b • vector W lam hlam}

end IntegrableModule

end QuantumGroup

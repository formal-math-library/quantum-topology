/-
The classes of the monomials of `O_q(SL₂)` in the crystal of the upper crystal lattice.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Lattice
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.MonomialIndex

/-!
# The monomials of `O_q(SL₂)` and the crystal basis of the upper crystal lattice

The linear forms of the monomials `c ^ i a ^ m b ^ j` and `c ^ i d ^ (m + 1) b ^ j` lie in the upper
crystal lattice `L`, and in `L / q L` each of them has the same class as the rescaled matrix
coefficient `x ↦ (x q ^ (k (n - k)) F^(k) u_n)_p` of a simple module `V(n)` that belongs to it.

## Main results

* `IsPairing.monomial_mem_weylLattice`: the monomials lie in `L`.
* `IsPairing.monomial_sub_mem`: their classes in `L / q L`.
-/

open scoped TensorProduct Pointwise

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo OqSL2

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {Ψ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ →ₗ[RatFunc ℚ]
    Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}

/-- The linear forms of the monomials lie in the upper crystal lattice `L`. -/
theorem IsPairing.monomial_mem_weylLattice (h : IsPairing D ρ Ψ)
    (s : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : Ψ (monomial _ _ s) ∈ weylLattice := by
  rcases s with p | p
  · exact (h.monomial_a_mem_weylLattice _ _ _).1
  · exact (h.monomial_d_mem_weylLattice _ _ _).1

/-- The linear form of a monomial has the same class in `L / q L` as the corresponding rescaled
matrix coefficient. -/
theorem IsPairing.monomial_sub_mem (h : IsPairing D ρ Ψ) (s : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    Ψ (monomial _ _ s) - (RatFunc.X : RatFunc ℚ) ^
        (((weylIndex s).2.2 : ℕ) * ((weylIndex s).1 - ((weylIndex s).2.2 : ℕ))) •
          weylCoeff (weylIndex s) ∈ (RatFunc.X : RatFunc ℚ) • weylLattice := by
  rcases s with ⟨i, m, j⟩ | ⟨i, m, j⟩
  · have h1 := (h.monomial_a_mem_weylLattice i m j).2
    have h2 : j * (i + m) = j * (i + m + j - j) := by rw [Nat.add_sub_cancel]
    rw [h2] at h1
    exact h1
  · have h1 := (h.monomial_d_mem_weylLattice i (m + 1) j).2
    have h2 : i * (j + (m + 1)) = (m + j + 1) * (i + m + j + 1 - (m + j + 1)) := by
      rw [show i + m + j + 1 - (m + j + 1) = i by omega, show j + (m + 1) = m + j + 1 by omega,
        mul_comm]
    have h3 : (⟨j + (m + 1) + i, ⟨m + 1 + i, by omega⟩, ⟨j + (m + 1), by omega⟩⟩ : WeylIndex) =
        weylIndex (Sum.inr (i, m, j)) :=
      weylIndex_ext (by simp only [weylIndex]; omega) (by simp only [weylIndex]; omega)
        (by simp only [weylIndex]; omega)
    rw [h2, h3] at h1
    exact h1

end ComparisonTheorems.KashiwaraBasis

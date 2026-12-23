import Canon.Crystal.Lattice
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Evaluation

/-!
# Rational functions without a pole at zero

The ring `A₀` of the crystal lattices is the local ring `QuantumGroup.regularAt` of the quantum
groups at the point `0`.
-/

namespace Crystal

/-- The ring of the crystal lattices is the ring of the rational functions over `ℚ` that are regular
at `0`. -/
theorem mem_regularAtZero_iff_mem_regularAt {x : RatFunc ℚ} :
    x ∈ regularAtZero ↔ x ∈ QuantumGroup.regularAt ℚ 0 := by
  change x.denom.eval 0 ≠ 0 ↔ Polynomial.eval₂ (RingHom.id ℚ) 0 x.denom ≠ 0
  rw [Polynomial.eval₂_id]

end Crystal

/-
The invariant form of a Cartan datum of rank one on the weight lattice.
-/
import Canon.Lemmas.QuantumGroup.RankOneVectorRep

/-!
# The invariant form of a Cartan datum of rank one

The Cartan datum of rank one is of finite type, and its invariant form is integral on the weight
lattice if the symmetrizer is even.
-/

namespace ComplementaryLemmas.BiWeight

open QuantumGroup.CartanDatum

/-- The Cartan datum of rank one is of finite type. -/
theorem isFiniteType_rankOneFin (n : ℕ) : (rankOneFin n).IsFiniteType := fun β hβ => by
  have h : β 0 ≠ 0 := fun h0 => hβ (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
  have h1 : (rankOneFin n).rootNorm β = 2 * (n + 1) * β 0 ^ 2 := by
    simp [rootNorm, form, toWeight, simpleRoot, rankOneFin]
    ring
  rw [h1]
  positivity

/-- The form is integral on the weight lattice if the symmetrizer is even. -/
theorem index_dvd_rankOneFin {n : ℕ} (h : Even (n + 1)) (x y : Fin 1 → ℤ) :
    (rankOneFin n).index ∣ (rankOneFin n).scaledWeightForm x y := by
  rw [index_rankOneFin, scaledWeightForm_rankOneFin]
  exact (by exact_mod_cast h.two_dvd : (2 : ℤ) ∣ n + 1).mul_right _

end ComplementaryLemmas.BiWeight

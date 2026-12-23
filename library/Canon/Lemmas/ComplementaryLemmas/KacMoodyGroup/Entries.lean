import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Examples
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Operators

/-!
# Weights and matrix entries of integrable lattices

Every weight occurs in an integrable lattice, and each Chevalley generator has a matrix entry `±1`.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X)

/-- Every weight occurs in an integrable lattice. -/
theorem exists_weight_eq (x : X) : ∃ p : Vectors D, weight p = (x, 0) := by
  obtain ⟨M, b, -, -, h, h', -⟩ := exists_integrableLattice D x
  exact ⟨⟨M, b⟩, Prod.ext h h'⟩

/-- Each Chevalley generator has a matrix entry `±1`. -/
theorem exists_isUnit_entry (s : ℤˣ) (i : I) :
    ∃ p q : Vectors D, IsUnit ((chevalley D ℤ s i).op 1 (single p 1) q) := by
  obtain ⟨M, b, down, up, -, -, h⟩ := exists_integrableLattice D 0
  have h1 (b' : M.basis) : (chevalley D ℤ s i).op 1 (single ⟨M, b⟩ 1) ⟨M, b'⟩ =
      M.divPow s i 1 (single b 1) b' :=
    (sigmaEnd_apply (fun M : IntegrableLattice D ↦ baseChange ℤ (M.divPow s i 1)) M b b').trans
      (by rw [baseChange_int])
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨⟨M, b⟩, ⟨M, up i⟩, (h1 _).symm ▸ (h i).2.1⟩
  · exact ⟨⟨M, b⟩, ⟨M, down i⟩, (h1 _).symm ▸ (h i).1⟩

end ComplementaryLemmas.KacMoodyGroup

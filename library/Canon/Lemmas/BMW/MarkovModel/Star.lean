import Canon.Lemmas.BMW.MarkovModel.Murphy

/-!
# The adjoint in a `*`-model of the Birman–Murakami–Wenzl tower

In a `*`-model the levels are closed under adjoints and the Jucys–Murphy elements are unitary.
-/

namespace BMW

namespace StarMarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
  (M : StarMarkovModel r q B)

/-- The levels are closed under adjoints. -/
theorem star_mem_level {n : ℕ} {a : B} (ha : a ∈ M.level n) : star a ∈ M.level n := by
  refine M.level_induction (p := fun a => star a ∈ M.level n) ?_ ?_ ?_ ?_ ?_ ha
  · intro c
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    exact Subalgebra.smul_mem _ (one_mem _) _
  · exact fun i hi => by rw [M.star_G]; exact M.G_inv_mem hi
  · exact fun i hi => by rw [M.star_E]; exact M.E_mem hi
  · exact fun a b ha hb => by rw [star_add]; exact add_mem ha hb
  · exact fun a b ha hb => by rw [star_mul]; exact mul_mem hb ha

/-- The Jucys–Murphy elements are unitary. -/
theorem star_L (k : ℕ) : star (M.L k : B) = (((M.L k)⁻¹ : Bˣ) : B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [MarkovModel.L_succ, mul_inv_rev, Units.val_mul, star_mul, ih, M.star_G]

end StarMarkovModel

end BMW

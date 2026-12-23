import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Data.Matrix.Basis

/-!
# The tensor Casimir of `gl_N`

The element `∑ e_ij ⊗ e_ji` of `U(gl_N) ⊗ U(gl_N)` commutes with the image of the comultiplication, so
it acts on a tensor product of two modules by a `gl_N`-linear map.
-/

open TensorProduct UniversalEnvelopingAlgebra

namespace ComplementaryLemmas.TensorCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

/-- The element `∑ e_ij ⊗ e_ji` commutes with every comultiplied element. -/
theorem commute_comul (N : ℕ) (u : UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)) :
    Commute (∑ i : Fin N, ∑ j : Fin N,
      ι K (Matrix.single i j (1 : K)) ⊗ₜ[K] ι K (Matrix.single j i (1 : K)))
      (Bialgebra.comulAlgHom K _ u) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom K _ t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes _ _).symm
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add_right hb
  | ι x =>
    rw [show Bialgebra.comulAlgHom K _ (mkAlgHom K _ (TensorAlgebra.ι K x)) =
      ι K x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] ι K x from lift_ι_apply K _ x, Matrix.matrix_eq_sum_single x]
    simp only [map_sum, sum_tmul, tmul_sum, ← Finset.sum_add_distrib]
    refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
    rw [← mul_one (x a b), ← smul_eq_mul, ← Matrix.smul_single, map_smul, ← smul_tmul', tmul_smul,
      ← smul_add]
    refine Commute.smul_right (sub_eq_zero.1 ?_) _
    have hs : ∀ i j k l : Fin N, Matrix.single i j (1 : K) * Matrix.single k l 1 =
        if j = k then Matrix.single i l 1 else 0 := fun i j k l => by
      split_ifs with h
      · rw [h, Matrix.single_mul_single_same, mul_one]
      · exact Matrix.single_mul_single_of_ne (h := h) ..
    have hl : ∀ x y : Matrix (Fin N) (Fin N) K,
        ι K x * ι K y - ι K y * ι K x = ι K (x * y - y * x) :=
      fun x y => (LieHom.map_lie (ι K) x y).symm
    have key : ∀ p q s : UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K),
        p ⊗ₜ[K] q * (s ⊗ₜ[K] 1 + 1 ⊗ₜ[K] s) - (s ⊗ₜ[K] 1 + 1 ⊗ₜ[K] s) * p ⊗ₜ[K] q =
          (p * s - s * p) ⊗ₜ[K] q + p ⊗ₜ[K] (q * s - s * q) := fun p q s => by
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        sub_tmul, tmul_sub]
      abel
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, key, hl, hs]
    simp only [map_sub, sub_tmul, tmul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      apply_ite (ι K), map_zero, ite_tmul, tmul_ite, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel

end ComplementaryLemmas.TensorCasimir

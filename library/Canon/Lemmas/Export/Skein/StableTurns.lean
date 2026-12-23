/-
Generators of the Temperley–Lieb algebras as shifted turnbacks, and the scalars of Wenzl's
recursion as quantum integers.
-/
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.WRT.ChebyshevQInt

/-!
# Shifted turnbacks and Wenzl's scalars

A turnback on two strands moved right by `a` strands is the generator at the place `a`, and the
quotient of two consecutive Chebyshev values at the loop value `-[2]` is minus a quotient of
quantum integers.

## Main results

* `Export.id_tensor_cupCap`: strands on the left shift the place of a generator.
* `Export.eval_S_div_eq_neg_qInt_div`: the scalar of Wenzl's recursion.
-/

open TemperleyLiebB Sum

namespace Export

/-- Strands added on the left shift the place of a generator. -/
theorem id_tensor_cupCap (a : ℕ) {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    (Diagram.id a).tensor (Diagram.cupCap i h) =
      Diagram.cupCap (a + i) (show a + i + 1 < a + n by omega) := by
  refine Subtype.ext (funext fun w => ?_)
  obtain ⟨w, rfl⟩ := (tensorEquiv a a n n).surjective w
  show tensorPartner (idPartner a) (cupCapPartner i h) _ = cupCapPartner (a + i) _ _
  rw [tensorPartner_apply]
  rcases w with (j | j) | (j | j)
  · have h1 : ((Fin.castAdd n j : Fin (a + n)) : ℕ) ≠ a + i := by
      simp only [Fin.val_castAdd]; omega
    have h2 : ((Fin.castAdd n j : Fin (a + n)) : ℕ) ≠ a + i + 1 := by
      simp only [Fin.val_castAdd]; omega
    simp only [Sum.map_inl, tensorEquiv_inl_inl, cupCapPartner, if_neg h1, if_neg h2]
    rfl
  · have h1 : ((Fin.castAdd n j : Fin (a + n)) : ℕ) ≠ a + i := by
      simp only [Fin.val_castAdd]; omega
    have h2 : ((Fin.castAdd n j : Fin (a + n)) : ℕ) ≠ a + i + 1 := by
      simp only [Fin.val_castAdd]; omega
    simp only [Sum.map_inl, tensorEquiv_inl_inr, cupCapPartner, if_neg h1, if_neg h2]
    rfl
  · simp only [Sum.map_inr, tensorEquiv_inr_inl, cupCapPartner, Fin.val_natAdd, add_assoc,
      add_right_inj]
    split_ifs <;> simp only [tensorEquiv_inr_inl, tensorEquiv_inr_inr] <;> simp
  · simp only [Sum.map_inr, tensorEquiv_inr_inr, cupCapPartner, Fin.val_natAdd, add_assoc,
      add_right_inj]
    split_ifs <;> simp only [tensorEquiv_inr_inl, tensorEquiv_inr_inr] <;> simp

/-- A Chebyshev value at the loop value `-[2]` times the inverse of the next one is minus the
quotient of the corresponding quantum integers. -/
theorem eval_S_div_eq_neg_qInt_div {R : Type*} [CommRing R] (q : Rˣ) {δ : R}
    (hδ : δ = -QuantumGroup.qInt q 2) (n : ℕ) :
    (Polynomial.Chebyshev.S R n).eval δ *
        Ring.inverse ((Polynomial.Chebyshev.S R (n + 1)).eval δ) =
      -(QuantumGroup.qInt q (n + 1 : ℕ) * Ring.inverse (QuantumGroup.qInt q (n + 2 : ℕ))) := by
  have hδ' : δ = -(q : R) - ((q⁻¹ : Rˣ) : R) := by
    rw [hδ, QuantumGroup.qInt_two]; ring
  have h1 := WRT.eval_S_neg_qInt_two q n
  have h2 := WRT.eval_S_neg_qInt_two q (n + 1)
  rw [← hδ'] at h1 h2
  push_cast at h2 ⊢
  have hs : Ring.inverse ((-1 : R) ^ (n + 1)) = (-1) ^ (n + 1) := by
    have : ((-1 : R) ^ (n + 1)) = (((-1 : Rˣ) ^ (n + 1) : Rˣ) : R) := by simp
    rw [this, Ring.inverse_unit, ← inv_pow, inv_neg, inv_one]
  rw [h1, h2, Ring.mul_inverse_rev, hs, show ((n : ℤ) + 1 + 1) = (n : ℤ) + 2 by ring]
  have h3 : ((-1 : R) ^ n) * (-1) ^ (n + 1) = -1 := by
    rw [← pow_add, Odd.neg_one_pow ⟨n, by ring⟩]
  linear_combination (QuantumGroup.qInt q ((n : ℤ) + 1) *
    Ring.inverse (QuantumGroup.qInt q ((n : ℤ) + 2))) * h3

end Export

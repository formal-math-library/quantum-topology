import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# The node of a dominant root

For a root `β` of a Cartan datum whose weight is dominant, the Cartan integers between `-β` and the
simple roots are not positive, and they are symmetrized by half the square lengths.
-/

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {β : I → ℤ}

/-- Half the square length of a root is a positive integer. -/
theorem halfNorm_pos (hβ : β ∈ C.roots) : 0 < (C.rootNorm β / 2).toNat := by
  obtain ⟨a, ha⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  have := C.d_pos a
  omega

/-- `(β, β) / 2 * ⟨α_i, β^∨⟩ = d_i * ⟨β, α_i^∨⟩` for a root `β`. -/
theorem halfNorm_mul_corootPairing (hβ : β ∈ C.roots) (i : I) :
    ((C.rootNorm β / 2).toNat : ℤ) * -C.corootPairing β (C.simpleRoot i) =
      C.d i * -C.toWeight β i := by
  classical
  have h := C.corootPairing_mul_rootNorm hβ (C.simpleRoot i)
  obtain ⟨a, ha⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  have hd : ((C.rootNorm β / 2).toNat : ℤ) = C.d a := by omega
  rw [← C.toWeight_single, C.form_toWeight_comm, C.form_single_left, C.toWeight_single, ha] at h
  rw [hd]
  linarith

/-- `⟨α_i, β^∨⟩` is not negative for a root `β` with a dominant weight. -/
theorem corootPairing_simpleRoot_nonneg (hβ : β ∈ C.roots) {i : I} (h : 0 ≤ C.toWeight β i) :
    0 ≤ C.corootPairing β (C.simpleRoot i) := by
  have h0 : (0 : ℤ) < (C.rootNorm β / 2).toNat := by exact_mod_cast halfNorm_pos C hβ
  have h1 := halfNorm_mul_corootPairing C hβ i
  have h2 : (0 : ℤ) ≤ C.d i * C.toWeight β i := mul_nonneg (Int.natCast_nonneg _) h
  exact nonneg_of_mul_nonneg_right (by linarith) h0

end ComparisonTheorems.DrinfeldJimbo

import Canon.Lemmas.BMW.MarkovModel.Level
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The expectations onto the levels of a model

For every `n` there is a linear map `BMW.MarkovModel.cond M n` into the level of `n` strands with
`tr (c * cond n a) = x tr (c * a)` for all `c` in that level, since the trace is nondegenerate
there. It is linear over the level on both sides; it takes the values `x`, `r`, `r⁻¹`, `1` at
`1`, `g`, `g⁻¹`, `e` of the next index; `e a e = cond a * e`; and it does not see the conjugation
by the next crossing.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B)

/-- The pairing `(a, c) ↦ tr (c * a)` on a level. -/
noncomputable def pairing (n : ℕ) : M.level n →ₗ[ℂ] Module.Dual ℂ (M.level n) :=
  LinearMap.mk₂ ℂ (fun a c : M.level n => M.tr ((c : B) * a))
    (fun a a' c => by simp [mul_add]) (fun s a c => by simp)
    (fun a c c' => by simp [add_mul]) (fun s a c => by simp)

/-- The trace pairing of each level is perfect. -/
theorem pairing_bijective (n : ℕ) : Function.Bijective (M.pairing n) := by
  have : FiniteDimensional ℂ (M.level n) := M.finite n
  have hinj : Function.Injective (M.pairing n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    exact Subtype.ext (M.nondegenerate n a a.2 fun b hb => LinearMap.congr_fun ha ⟨b, hb⟩)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- The functional `c ↦ x tr (c * a)` on a level, linear in `a`. -/
noncomputable def scaledPairing (n : ℕ) : B →ₗ[ℂ] Module.Dual ℂ (M.level n) :=
  LinearMap.mk₂ ℂ (fun (a : B) (c : M.level n) => loop r q * M.tr ((c : B) * a))
    (fun a a' c => by simp [mul_add]) (fun s a c => by simp [mul_left_comm])
    (fun a c c' => by simp [add_mul, mul_add]) (fun s a c => by simp [mul_left_comm])

/-- The expectation onto the level of `n` strands, scaled by the loop value: the element `b` of
that level with `tr (c * b) = x tr (c * a)` for all `c` in it. -/
noncomputable def cond (n : ℕ) : B →ₗ[ℂ] B :=
  (M.level n).val.toLinearMap ∘ₗ
    (LinearEquiv.ofBijective (M.pairing n) (M.pairing_bijective n)).symm.toLinearMap ∘ₗ
      M.scaledPairing n

/-- The expectation takes its values in the level. -/
theorem cond_mem (n : ℕ) (a : B) : M.cond n a ∈ M.level n :=
  SetLike.coe_mem _

/-- The defining property of the expectation. -/
theorem tr_mul_cond {n : ℕ} (a : B) {c : B} (hc : c ∈ M.level n) :
    M.tr (c * M.cond n a) = loop r q * M.tr (c * a) := by
  have h := LinearEquiv.apply_symm_apply
    (LinearEquiv.ofBijective (M.pairing n) (M.pairing_bijective n)) (M.scaledPairing n a)
  exact LinearMap.congr_fun h ⟨c, hc⟩

/-- Two elements of a level with the same pairings are equal. -/
theorem eq_of_forall_tr_eq {n : ℕ} {a b : B} (ha : a ∈ M.level n) (hb : b ∈ M.level n)
    (h : ∀ c ∈ M.level n, M.tr (c * a) = M.tr (c * b)) : a = b :=
  sub_eq_zero.mp (M.nondegenerate n _ (sub_mem ha hb) fun c hc => by
    rw [mul_sub, map_sub, h c hc, sub_self])

/-- The expectation is determined by its pairings. -/
theorem cond_eq {n : ℕ} {a b : B} (hb : b ∈ M.level n)
    (h : ∀ c ∈ M.level n, M.tr (c * b) = loop r q * M.tr (c * a)) : M.cond n a = b :=
  M.eq_of_forall_tr_eq (M.cond_mem n a) hb fun c hc => by rw [M.tr_mul_cond a hc, h c hc]

/-- The expectation is linear over the level on the left. -/
theorem cond_mul_left {n : ℕ} {d : B} (hd : d ∈ M.level n) (a : B) :
    M.cond n (d * a) = d * M.cond n a :=
  M.cond_eq (mul_mem hd (M.cond_mem n a)) fun c hc => by
    rw [← mul_assoc, M.tr_mul_cond a (mul_mem hc hd), mul_assoc]

/-- The expectation is linear over the level on the right. -/
theorem cond_mul_right {n : ℕ} {d : B} (hd : d ∈ M.level n) (a : B) :
    M.cond n (a * d) = M.cond n a * d :=
  M.cond_eq (mul_mem (M.cond_mem n a) hd) fun c hc => by
    rw [← mul_assoc, M.tr_mul_comm, ← mul_assoc, M.tr_mul_cond a (mul_mem hd hc),
      ← mul_assoc, M.tr_mul_comm (c * a) d, mul_assoc d c a]

/-- On the level itself the expectation is the multiplication by the loop value. -/
theorem cond_of_mem {n : ℕ} {a : B} (ha : a ∈ M.level n) : M.cond n a = loop r q • a :=
  M.cond_eq (Subalgebra.smul_mem _ ha _) fun c _ => by
    rw [mul_smul_comm, map_smul, smul_eq_mul]

/-- The value at `1`. -/
theorem cond_one (n : ℕ) : M.cond n 1 = loop r q • 1 :=
  M.cond_of_mem (one_mem _)

/-- The value at the next crossing. -/
theorem cond_G (hx : loop r q ≠ 0) (n : ℕ) : M.cond (n + 1) (M.G n) = (r : ℂ) • 1 :=
  M.cond_eq (Subalgebra.smul_mem _ (one_mem _) _) fun c hc => by
    rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul, M.tr_mul_G n c hc, ← mul_assoc,
      mul_div_cancel₀ _ hx]

/-- The value at the next cup over a cap. -/
theorem cond_E (hx : loop r q ≠ 0) (n : ℕ) : M.cond (n + 1) (M.E n) = 1 :=
  M.cond_eq (one_mem _) fun c hc => by
    rw [mul_one, M.tr_mul_E n c hc, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

/-- The sandwich with the next cup over a cap. -/
theorem E_mul_mul_E (hx : loop r q ≠ 0) {n : ℕ} {a : B} (ha : a ∈ M.level (n + 1)) :
    M.E n * a * M.E n = M.cond n a * M.E n := by
  obtain _ | k := n
  · obtain ⟨c, rfl⟩ := M.exists_eq_smul_one le_rfl ha
    rw [map_smul, cond_one, mul_smul_comm, smul_mul_assoc, mul_one, M.E_mul_E, smul_mul_assoc,
      smul_mul_assoc, one_mul]
  · have key : ∀ (c : ℂ) (χ : B), M.E (k + 1) * χ * M.E (k + 1) = c • M.E (k + 1) →
        M.cond (k + 1) χ = c • 1 → ∀ u ∈ M.level (k + 1), ∀ v ∈ M.level (k + 1),
        M.E (k + 1) * (u * χ * v) * M.E (k + 1) =
          M.cond (k + 1) (u * χ * v) * M.E (k + 1) := by
      intro c χ h1 h2 u hu v hv
      rw [M.cond_mul_right hv, M.cond_mul_left hu, h2, mul_smul_comm, mul_one, smul_mul_assoc,
        smul_mul_assoc, mul_assoc u v, (M.commute_E_of_mem le_rfl hv).eq, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← (M.commute_E_of_mem le_rfl hu).eq, mul_assoc _ v,
        (M.commute_E_of_mem le_rfl hv).eq, mul_assoc u, mul_assoc u, ← mul_assoc _ _ v, h1]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    refine M.level_induction_last
      (p := fun a => M.E (k + 1) * a * M.E (k + 1) = M.cond (k + 1) a * M.E (k + 1))
      ?_ ?_ ?_ ?_ ?_ ha
    · intro u hu v hv
      simpa using key (loop r q) 1 (by rw [mul_one, M.E_mul_E]) (M.cond_one _) u hu v hv
    · exact key (r : ℂ) (M.G k) (M.E_succ_mul_G_mul_E k) (M.cond_G hx k)
    · exact key 1 (M.E k) (by rw [one_smul]; exact M.E_succ_mul_E_mul k)
        (by rw [one_smul]; exact M.cond_E hx k)
    · intro a b ha hb
      rw [mul_add, add_mul, ha, hb, map_add, add_mul]
    · intro c a ha
      rw [mul_smul_comm, smul_mul_assoc, ha, map_smul, smul_mul_assoc]

/-- The next cup over a cap cancels on the right of a level. -/
theorem eq_of_mul_E_eq (hx : loop r q ≠ 0) {n : ℕ} {a b : B} (ha : a ∈ M.level (n + 1))
    (hb : b ∈ M.level (n + 1)) (h : a * M.E n = b * M.E n) : a = b :=
  M.eq_of_forall_tr_eq ha hb fun c hc => by
    have h' := congrArg (fun t => M.tr (c * t)) h
    simp only [← mul_assoc] at h'
    rw [M.tr_mul_E n _ (mul_mem hc ha), M.tr_mul_E n _ (mul_mem hc hb)] at h'
    exact mul_left_cancel₀ (inv_ne_zero hx) h'

/-- The expectation does not see the conjugation by the next crossing. -/
theorem cond_conj (hx : loop r q ≠ 0) {k : ℕ} {a : B} (ha : a ∈ M.level (k + 1)) :
    M.cond (k + 1) ((M.G k : B) * a * (((M.G k)⁻¹ : Bˣ) : B)) = M.cond k a := by
  have hY : (M.G k : B) * a * (((M.G k)⁻¹ : Bˣ) : B) ∈ M.level (k + 1 + 1) :=
    mul_mem (mul_mem (M.G_mem (by omega)) (M.mem_level_of_le (by omega) ha))
      (M.G_inv_mem (by omega))
  refine M.eq_of_mul_E_eq (n := k + 1) hx (M.mem_level_of_le (by omega) (M.cond_mem _ _))
    (M.mem_level_of_le (by omega) (M.cond_mem _ _)) ?_
  have h1 : M.E (k + 1) * (M.G k : B) =
      M.E (k + 1) * M.E k * (((M.G (k + 1))⁻¹ : Bˣ) : B) := by
    rw [← M.E_succ_mul_G_mul_G, Units.mul_inv_cancel_right]
  have h2 : (((M.G k)⁻¹ : Bˣ) : B) * M.E (k + 1) =
      (M.G (k + 1) : B) * M.E k * M.E (k + 1) := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, M.G_mul_G_succ_mul_E,
      M.E_succ_mul_E_mul]
  calc M.cond (k + 1) ((M.G k : B) * a * (((M.G k)⁻¹ : Bˣ) : B)) * M.E (k + 1)
      = M.E (k + 1) * ((M.G k : B) * a * (((M.G k)⁻¹ : Bˣ) : B)) * M.E (k + 1) :=
        (M.E_mul_mul_E hx hY).symm
    _ = M.E (k + 1) * (M.G k : B) * a * ((((M.G k)⁻¹ : Bˣ) : B) * M.E (k + 1)) := by
        simp only [mul_assoc]
    _ = M.E (k + 1) * M.E k * ((((M.G (k + 1))⁻¹ : Bˣ) : B) * a) *
          ((M.G (k + 1) : B) * M.E k * M.E (k + 1)) := by
        rw [h1, h2]; simp only [mul_assoc]
    _ = M.E (k + 1) * M.E k * (a * (((M.G (k + 1))⁻¹ : Bˣ) : B)) *
          ((M.G (k + 1) : B) * M.E k * M.E (k + 1)) := by
        rw [(M.commute_G_inv_of_mem le_rfl ha).eq]
    _ = M.E (k + 1) * (M.E k * a * M.E k) * M.E (k + 1) := by
        simp only [← mul_assoc]
        rw [Units.inv_mul_cancel_right]
    _ = M.E (k + 1) * M.cond k a * M.E k * M.E (k + 1) := by
        rw [M.E_mul_mul_E hx ha]; simp only [mul_assoc]
    _ = M.cond k a * (M.E (k + 1) * M.E k * M.E (k + 1)) := by
        rw [← (M.commute_E_of_mem (by omega) (M.cond_mem k a)).eq]; simp only [mul_assoc]
    _ = M.cond k a * M.E (k + 1) := by rw [M.E_succ_mul_E_mul]

end MarkovModel

end BMW

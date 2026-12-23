/-
The group fixing the class of `a 0` as the tail times the group of the pushes.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Pushes
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits

/-!
# The group fixing the class of `a 0`

The twists and exchanges behind the first handle normalise the group of the pushes along it, so
the group they generate with `alpha 0` and the pushes is the product of the two.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.tail_mem_normalizer_pushGroup`
* `FiniteTypeFoundations.JohnsonKernel.exists_eq_tail_mul`: the product.
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)

variable {m n : ℕ}

/-- Every exchange, twist and join behind the first handle normalises the group of the pushes. -/
theorem succ_mem_normalizer :
    (∀ i : Fin (n + 1), alpha i.succ ∈
        Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) ∧
      beta i.succ ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2)))) ∧
    ∀ k : Fin n, gamma k.succ ∈
        Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) ∧
      exchange k.succ ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  set H := Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2)))
  have hE : ∀ k : Fin n, exchange k.succ ∈ H := fun k =>
    exchange_mem_normalizer k.succ (by simp)
  refine ⟨fun i => ?_, fun k => ⟨?_, hE k⟩⟩
  · induction i using Fin.induction with
    | zero => exact ⟨alpha_one_mem_normalizer, beta_one_mem_normalizer⟩
    | succ i ih =>
      have h2 : (i : ℕ) + 1 + 2 ≤ n + 2 := by omega
      have ha := congrArg (window h2) exchange_mul_alpha_beta.2.1
      have hb := congrArg (window h2) exchange_mul_alpha_beta.2.2.2
      rw [map_mul, map_mul, window_exchange, (window_alpha_beta h2 1).1,
        (window_alpha_beta h2 0).1] at ha
      rw [map_mul, map_mul, window_exchange, (window_alpha_beta h2 1).2,
        (window_alpha_beta h2 0).2] at hb
      have e0 : placeHandle h2 0 = i.castSucc.succ := Fin.ext (by simp)
      have e1 : placeHandle h2 1 = i.succ.succ := Fin.ext (by simp)
      rw [e0, e1] at ha hb
      exact ⟨eq_inv_mul_of_mul_eq ha ▸ mul_mem (inv_mem (hE i)) (mul_mem ih.1 (hE i)),
        eq_inv_mul_of_mul_eq hb ▸ mul_mem (inv_mem (hE i)) (mul_mem ih.2 (hE i))⟩
  · cases n with
    | zero => exact k.elim0
    | succ n => ?_
    induction k using Fin.induction with
    | zero => exact gamma_one_mem_normalizer (n := n + 1) (by omega)
    | succ k ih =>
      have h3 : (k : ℕ) + 1 + 3 ≤ n + 3 := by omega
      have h := congrArg (window h3) exchange_conj_gamma
      simp only [map_mul, map_inv, window_exchange, window_gamma] at h
      have e0 : (⟨(k : ℕ) + 1 + ((0 : Fin 2) : ℕ), by simp⟩ : Fin (n + 2)) =
          k.castSucc.succ := Fin.ext (by simp)
      have e1 : (⟨(k : ℕ) + 1 + ((1 : Fin 2) : ℕ), by simp⟩ : Fin (n + 2)) =
          k.succ.succ := Fin.ext (by simp)
      rw [e0, e1] at h
      rw [← h]
      exact mul_mem (mul_mem (mul_mem (hE _) (hE _)) ih) (inv_mem (mul_mem (hE _) (hE _)))

/-- A subgroup with every twist and exchange holds the group of the twists. -/
theorem twistGroup_le : ∀ (m : ℕ) (K : Subgroup (wordStabilizer (m + 1))),
    (∀ i, alpha i ∈ K ∧ beta i ∈ K) → (∀ k : Fin m, gamma k ∈ K ∧ exchange k ∈ K) →
    twistGroup (m + 1) ≤ K
  | 0, K, hA, _ => (Subgroup.closure_le _).2 (by
      rintro _ (rfl | rfl)
      exacts [(hA 0).1, (hA 0).2])
  | m + 1, K, hA, hG => by
    refine sup_le (Subgroup.map_le_iff_le_comap.2 (twistGroup_le m _ (fun i => ?_) fun k => ?_))
      ((Subgroup.closure_le _).2 ?_)
    · simp only [Subgroup.mem_comap, (tail_alpha_beta i).1, (tail_alpha_beta i).2]
      exact hA _
    · have hγ : tail (m + 1) (gamma k) = gamma k.succ := by
        rw [tail_eq_window, window_gamma]
        exact congrArg _ (Fin.ext (by simp [Nat.add_comm]))
      have hE : tail (m + 1) (exchange k) = exchange k.succ := by
        rw [tail_eq_window, window_exchange]
        exact congrArg _ (Fin.ext (by simp [Nat.add_comm]))
      simp only [Subgroup.mem_comap, hγ, hE]
      exact hG _
    · rintro _ (rfl | rfl | rfl | rfl)
      exacts [(hA 0).1, (hA 0).2, (hG 0).1, (hG 0).2]

/-- **The twists behind the first handle normalise the group of the pushes.** -/
theorem tail_mem_normalizer_pushGroup {φ : wordStabilizer (n + 1)} (hφ : φ ∈ twistGroup (n + 1)) :
    tail (n + 1) φ ∈ Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2))) := by
  refine twistGroup_le n ((Subgroup.normalizer (pushGroup n : Set (wordStabilizer (n + 2)))).comap
    (tail (n + 1))) (fun i => ?_) (fun k => ?_) hφ
  · simp only [Subgroup.mem_comap, (tail_alpha_beta i).1, (tail_alpha_beta i).2]
    exact (succ_mem_normalizer (n := n)).1 i
  · have hγ : tail (n + 1) (gamma k) = gamma k.succ := by
      rw [tail_eq_window, window_gamma]
      exact congrArg _ (Fin.ext (by simp [Nat.add_comm]))
    have hE : tail (n + 1) (exchange k) = exchange k.succ := by
      rw [tail_eq_window, window_exchange]
      exact congrArg _ (Fin.ext (by simp [Nat.add_comm]))
    simp only [Subgroup.mem_comap, hγ, hE]
    exact (succ_mem_normalizer (n := n)).2 k

/-- **The group fixing the class of `a 0` is the tail times the pushes.** -/
theorem exists_eq_tail_mul {θ : wordStabilizer (n + 2)} (hθ : θ ∈ fixingGroup n) :
    ∃ φ ∈ twistGroup (n + 1), ∃ u ∈ pushGroup n, θ = tail (n + 1) φ * u := by
  have hle : fixingGroup n ≤ (twistGroup (n + 1)).map (tail (n + 1)) ⊔ pushGroup n := by
    refine sup_le le_sup_left (((Subgroup.closure_le _).2 ?_).trans le_sup_right)
    obtain ⟨hx, hm⟩ := alpha_push_mem_pushGroup (n := n)
    rintro _ (rfl | rfl | rfl)
    exacts [hx, (hm 0 n.zero_le).1, (hm 0 n.zero_le).2]
  have h := hle hθ
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ (by
    rintro _ ⟨φ, hφ, rfl⟩
    exact tail_mem_normalizer_pushGroup hφ)] at h
  obtain ⟨_, ⟨φ, hφ, rfl⟩, u, hu, rfl⟩ := h
  exact ⟨φ, hφ, u, hu, rfl⟩

end FiniteTypeFoundations.JohnsonKernel

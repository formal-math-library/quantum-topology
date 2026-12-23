/-
Kashiwara's operators on the modules of a quantum group where a quantum factorial vanishes.
-/
import Canon.Crystal.KashiwaraModule
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Kashiwara's operators where a quantum factorial vanishes

Let `V` be a module over the quantum group `U_q(𝔤) = QuantumGroup.Uq k q R` and `q_i = q ^ d i`.
If a quantum factorial `[m]_(q_i)!` vanishes, then `q_i` is a root of unity
(`exists_pow_eq_one_of_qFactorial_eq_zero`) and the divided power `F_i^(m)` of the definition of
Kashiwara's operators is zero (`Uq.dividedF_eq_zero_of_qFactorial_eq_zero`).  The eigenvalues
`q_i ^ l` are then periodic in `l`, so all the spaces of heads of `i`-strings coincide, and the
string sum kills one of its summands: it is bijective only for the zero module.  Hence all the
shifts along the `i`-strings, in particular `ẽ_i` and `f̃_i`, are zero
(`Uq.stringShift_eq_zero_of_qFactorial_eq_zero`).
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- If a quantum factorial `[m]_v!` vanishes in a field, then `v` is a root of unity. -/
theorem exists_pow_eq_one_of_qFactorial_eq_zero (v : kˣ) {m : ℕ} (h : qFactorial v m = 0) :
    ∃ N : ℕ, 0 < N ∧ (v : k) ^ N = 1 := by
  rw [qFactorial, Finset.prod_eq_zero_iff] at h
  obtain ⟨j, -, hj⟩ := h
  have h1 := sub_inv_mul_qInt v ((j : ℤ) + 1)
  rw [hj, mul_zero] at h1
  have h2 : v ^ ((j : ℤ) + 1) = v ^ (-((j : ℤ) + 1)) := Units.ext (sub_eq_zero.mp h1.symm)
  have h3 : v ^ ((j : ℤ) + 1) * v ^ ((j : ℤ) + 1) = 1 := by
    nth_rewrite 2 [h2]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have h4 : v ^ (2 * (j + 1)) = 1 := by
    rw [← zpow_natCast, ← h3, ← zpow_add]
    congr 1
    push_cast
    ring
  exact ⟨2 * (j + 1), by positivity, by rw [← Units.val_pow_eq_pow_val, h4, Units.val_one]⟩

namespace Uq

/-- The divided power `F_i^(m)` of the definition of Kashiwara's operators is zero when the
quantum factorial `[m]_(q_i)!` vanishes. -/
theorem dividedF_eq_zero_of_qFactorial_eq_zero (i : I) {m : ℕ}
    (h : qFactorial (q ^ C.d i) m = 0) : dividedF q R V i m = 0 := by
  simp [dividedF, h]

/-- Where a quantum factorial `[m]_(q_i)!` vanishes, the shifts along the `i`-strings of every
module are zero: the string decomposition is then bijective only for the zero module. -/
theorem stringShift_eq_zero_of_qFactorial_eq_zero (i : I) {m : ℕ}
    (h : qFactorial (q ^ C.d i) m = 0) (d : ℤ) : stringShift q R V i d = 0 := by
  classical
  unfold stringShift
  split_ifs with hb
  swap
  · rfl
  obtain ⟨N, hN, hqN⟩ := exists_pow_eq_one_of_qFactorial_eq_zero (q ^ C.d i) h
  have hm : stringHead q R V i m = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h0 : stringSum q R V i 0
        (DirectSum.lof k ℕ (fun m => stringHead q R V i m) m ⟨u, hu⟩) = 0 := by
      rw [stringSum, DirectSum.toModule_lof, add_zero, LinearMap.comp_apply,
        dividedF_eq_zero_of_qFactorial_eq_zero i h, LinearMap.zero_apply]
    have h1 := DirectSum.of_injective (β := fun m => stringHead q R V i m) m
      ((hb.1 (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact congrArg Subtype.val h1
  have hall : ∀ n, stringHead q R V i n = ⊥ := by
    intro n
    rw [eq_bot_iff, ← hm]
    unfold stringHead
    refine iSup₂_le fun l _ => ?_
    have hl : ((q ^ C.d i : kˣ) : k) ^ l = ((q ^ C.d i : kˣ) : k) ^ (l + N * m) := by
      rw [pow_add, pow_mul, hqN, one_pow, mul_one]
    rw [hl]
    exact le_iSup₂_of_le (l + N * m) (le_add_left (Nat.le_mul_of_pos_left m hN)) le_rfl
  ext x
  obtain ⟨y, rfl⟩ := hb.2 x
  have hy : y = 0 := by
    refine DFinsupp.ext fun n => ?_
    have h3 : ((y n : stringHead q R V i n) : V) ∈ (⊥ : Submodule k V) := hall n ▸ (y n).2
    exact Subtype.ext ((Submodule.mem_bot k).mp h3)
  simp [hy]

end Uq

end QuantumGroup

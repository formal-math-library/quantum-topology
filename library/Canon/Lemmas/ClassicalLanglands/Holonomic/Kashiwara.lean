import Canon.Lemmas.ClassicalLanglands.Holonomic.Operations

/-!
# Weyl modules supported on a coordinate hyperplane

A module on which the coordinate `x_t` acts locally nilpotently is freely generated in `∂_t` by
the kernel of `x_t` (Kashiwara's theorem for a coordinate hyperplane), and it is holonomic as soon
as that kernel is holonomic in the remaining coordinates.
-/

noncomputable section

variable {k : Type*} [Field k] {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]

namespace WeylAction

variable (W : WeylAction k (n + 1) M) (t : Fin (n + 1))

/-- An element killed by a power of `x_t` is a combination of derivatives of elements killed
by `x_t`. -/
theorem exists_sum_D_pow_of_X_pow_eq_zero [CharZero k] : ∀ (p : ℕ) {m : M},
    (W.X t ^ p) m = 0 → ∃ (q : ℕ) (a : ℕ → M), (∀ i, W.X t (a i) = 0) ∧
      m = ∑ i ∈ Finset.range q, (W.D t ^ i) (a i) := by
  intro p
  induction p with
  | zero => intro m h; exact ⟨0, 0, fun _ => map_zero _, by simpa using h⟩
  | succ p ih =>
    intro m h
    rw [pow_succ, Module.End.mul_apply] at h
    obtain ⟨q, a, ha, hm⟩ := ih h
    let b : ℕ → M := fun i => -(((i + 1 : ℕ) : k)⁻¹ • a i)
    have hb : ∀ i, W.X t (b i) = 0 := fun i => by simp [b, ha]
    let r : M := ∑ i ∈ Finset.range q, (W.D t ^ (i + 1)) (b i)
    have hr : W.X t r = W.X t m := by
      simp only [r, map_sum, hm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [W.X_D_pow_of_X_eq_zero t (hb i)]
      simp only [b, map_neg, map_smul, smul_neg, neg_neg, smul_smul]
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 i.succ_ne_zero), one_smul]
    refine ⟨q + 1, fun | 0 => m - r | i + 1 => b i, fun i => ?_, ?_⟩
    · cases i with
      | zero => rw [map_sub, hr, sub_self]
      | succ i => exact hb i
    · rw [Finset.sum_range_succ', pow_zero, Module.End.one_apply]
      exact (add_sub_cancel r m).symm

/-- The elements killed by `x_t` generate a module supported on the hyperplane, uniquely. -/
theorem exists_unique_sum_D_pow [CharZero k] (hM : ∀ m, ∃ p, (W.X t ^ p) m = 0) (m : M) :
    ∃ (q : ℕ) (a : ℕ → M), (∀ i, W.X t (a i) = 0) ∧
      m = ∑ i ∈ Finset.range (q + 1), (W.D t ^ i) (a i) ∧
      ∀ a' : ℕ → M, (∀ i, W.X t (a' i) = 0) →
        m = ∑ i ∈ Finset.range (q + 1), (W.D t ^ i) (a' i) → ∀ i ≤ q, a' i = a i := by
  obtain ⟨p, hp⟩ := hM m
  obtain ⟨q, a, ha, hm⟩ := W.exists_sum_D_pow_of_X_pow_eq_zero t p hp
  have hlast : ∑ i ∈ Finset.range (q + 1), (W.D t ^ i) (if i < q then a i else 0) = m := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl q), map_zero, add_zero, hm]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
  refine ⟨q, fun i => if i < q then a i else 0, fun i => ?_, hlast.symm, fun a' ha' h' i hi => ?_⟩
  · dsimp only; split_ifs
    exacts [ha i, map_zero _]
  · refine sub_eq_zero.1 (W.eq_zero_of_sum_D_pow t q
      (fun j => a' j - if j < q then a j else 0) (fun j => ?_) ?_ i hi)
    · rw [map_sub, ha', zero_sub, neg_eq_zero]
      split_ifs
      exacts [ha j, map_zero _]
    · simp only [map_sub, Finset.sum_sub_distrib, ← h', hlast, sub_self]

/-- A module supported on the hyperplane `x_t = 0` is holonomic if the kernel of `x_t` is
holonomic in the other coordinates. -/
theorem IsHolonomic.of_ker_X [CharZero k] {W : WeylAction k (n + 1) M} (t : Fin (n + 1))
    (hM : ∀ m, ∃ p, (W.X t ^ p) m = 0)
    (h : ((W.forget t).restrict _ (W.isInvariant_forget_ker t)).IsHolonomic) :
    W.IsHolonomic := by
  classical
  obtain ⟨F, c, hF, hc⟩ := h
  let G : ℕ → Submodule k M := fun j =>
    (Finset.range (j + 1)).sup fun i =>
      ((F j).map (LinearMap.ker (W.X t)).subtype).map (W.D t ^ i)
  have hG : ∀ {j i : ℕ} (a : LinearMap.ker (W.X t)), i ≤ j → a ∈ F j →
      (W.D t ^ i) (a : M) ∈ G j := fun {j i} a hi ha =>
    SetLike.le_def.1 (Finset.le_sup
      (f := fun i => ((F j).map (LinearMap.ker (W.X t)).subtype).map (W.D t ^ i))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) ⟨a, ⟨a, ha, rfl⟩, rfl⟩
  have hle : ∀ {j : ℕ} {S : Submodule k M}, (∀ i ≤ j, ∀ a : LinearMap.ker (W.X t), a ∈ F j →
      (W.D t ^ i) (a : M) ∈ S) → G j ≤ S := fun {j S} h =>
    Finset.sup_le fun i hi => by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact h i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) a ha
  have hcomm : ∀ (l : Fin n) (i : ℕ),
      Commute (W.X (t.succAbove l)) (W.D t ^ i) ∧ Commute (W.D (t.succAbove l)) (W.D t ^ i) :=
    fun l i => ⟨Commute.pow_right (sub_eq_zero.1 ((W.commutator t _).trans
      (if_neg (Fin.succAbove_ne t l).symm))).symm i, (W.commute_D _ t).pow_right i⟩
  have hstep : ∀ (l : Fin (n + 1)) (j : ℕ), G j ≤ (G (j + 1)).comap (W.X l) ⊓
      (G (j + 1)).comap (W.D l) := by
    refine fun l j => hle fun i hi a ha => ⟨?_, ?_⟩ <;>
      simp only [SetLike.mem_coe, Submodule.mem_comap] <;>
      rcases Fin.eq_self_or_eq_succAbove t l with hl | ⟨l, rfl⟩
    · rw [hl]
      cases i with
      | zero =>
        rw [pow_zero, Module.End.one_apply, LinearMap.mem_ker.1 a.2]
        exact zero_mem _
      | succ i =>
        rw [W.X_D_pow_of_X_eq_zero t a.2]
        exact neg_mem (Submodule.smul_mem _ _ (hG a (by omega) (hF.mono j.le_succ ha)))
    · rw [← Module.End.mul_apply, (hcomm l i).1.eq, Module.End.mul_apply]
      exact hG ⟨_, (W.isInvariant_forget_ker t).X_mem l a a.2⟩ (by omega) (hF.X_mem l j a ha)
    · rw [hl, ← Module.End.mul_apply, ← pow_succ']
      exact hG a (by omega) (hF.mono j.le_succ ha)
    · rw [← Module.End.mul_apply, (hcomm l i).2.eq, Module.End.mul_apply]
      exact hG ⟨_, (W.isInvariant_forget_ker t).D_mem l a a.2⟩ (by omega) (hF.D_mem l j a ha)
  refine ⟨G, c, ⟨monotone_nat_of_le_succ fun j => hle fun i hi a ha =>
    hG a (by omega) (hF.mono j.le_succ ha), fun j => ?_, fun l j m hm => (hstep l j hm).1,
    fun l j m hm => (hstep l j hm).2, fun m => ?_⟩, fun j => ?_⟩
  · have := hF.finite j
    exact Module.Finite.iff_fg.2 (Submodule.fg_finset_sup _ _ fun i _ =>
      ((Module.Finite.iff_fg.1 inferInstance).map _).map _)
  · obtain ⟨p, hp⟩ := hM m
    obtain ⟨q, a, ha, rfl⟩ := W.exists_sum_D_pow_of_X_pow_eq_zero t p hp
    choose J hJ using fun i => hF.exhaustive ⟨a i, ha i⟩
    refine ⟨q + (Finset.range q).sup J, Submodule.sum_mem _ fun i hi => ?_⟩
    exact hG ⟨a i, ha i⟩ (by rw [Finset.mem_range] at hi; omega)
      (hF.mono ((Finset.le_sup hi).trans le_add_self) (hJ i))
  · have := hF.finite j
    let Φ : (Fin (j + 1) → F j) →ₗ[k] M :=
      ∑ i : Fin (j + 1), (((W.D t ^ (i : ℕ)).comp (LinearMap.ker (W.X t)).subtype).comp
        (F j).subtype).comp (LinearMap.proj i)
    have hΦ : G j ≤ LinearMap.range Φ := hle fun i hi a ha =>
      ⟨Pi.single ⟨i, Nat.lt_succ_of_le hi⟩ ⟨a, ha⟩, by
        simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1)) (fun b _ hb => ?_)
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
        · rfl
        · simp [Pi.single_eq_of_ne hb]⟩
    refine ((Submodule.finrank_mono hΦ).trans Φ.finrank_range_le).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, pow_succ (j + 1) n]
    exact (Nat.mul_le_mul_left _ (hc j)).trans (le_of_eq (by ring))

end WeylAction

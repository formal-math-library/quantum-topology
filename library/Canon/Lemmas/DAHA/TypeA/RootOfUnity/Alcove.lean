/-
The sets of residues of the partitions of the closed alcove.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Eigenvectors
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Gaussian

/-!
# Partitions of the closed alcove

The point of a partition with `μ_1 - μ_N + β N ≤ M` is admissible in a suitable cyclic order, and
the factor of the Gaussian at a natural number is a closed power of the square root of `q`.

## Main results

* `DAHA.TypeA.exists_perm_isAdmissiblePoint_partitionPoint`: the order.
* `DAHA.TypeA.eq_of_image_partitionPoint_eq`: the set of residues determines the partition.
* `DAHA.TypeA.gaussianFactor_natCast`: the factor.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n M β : ℕ}

/-- Integers with steps of at least `β` that wrap by more than `β` are an admissible point. -/
theorem isAdmissiblePoint_intCast_of_steps [NeZero M] {z : Fin (n + 1) → ℤ}
    (hstep : ∀ i : Fin n, z i.castSucc + β ≤ z i.succ) (htop : z (Fin.last n) + β < z 0 + M) :
    IsAdmissiblePoint β fun j => (z j : ZMod M) := by
  have hmono : Monotone fun j : Fin (n + 1) => z j - (β : ℤ) * (j : ℕ) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    have := hstep i
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, mul_add, mul_one]
    omega
  intro a b hab
  have h1 := hmono hab.le
  have h2 := hmono (Fin.zero_le a)
  have h3 := hmono (Fin.le_last b)
  have hab' : (β : ℤ) * ((a : ℕ) + 1) ≤ (β : ℤ) * (b : ℕ) := by
    refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg β)
    exact_mod_cast Nat.succ_le_of_lt hab
  have ha0 : 0 ≤ (β : ℤ) * (a : ℕ) := by positivity
  have hbn : (β : ℤ) * (b : ℕ) ≤ (β : ℤ) * (n : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast b.is_le) (Int.natCast_nonneg β)
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, Fin.val_last, sub_zero] at h1 h2 h3
  obtain ⟨d, hd⟩ : ∃ d : ℕ, z b - z a = d := ⟨(z b - z a).toNat, by
    rw [Int.toNat_of_nonneg]; linarith⟩
  have hdM : d + β < M := by zify; linarith
  have hcast : ((z b : ZMod M) - (z a : ZMod M)) = (d : ZMod M) := by
    rw [← Int.cast_sub, hd, Int.cast_natCast]
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  exact ⟨by zify; linarith, hdM⟩

/-- **The point of a partition of the closed alcove is admissible in some order.** -/
theorem exists_perm_isAdmissiblePoint_partitionPoint [NeZero M] (hM : β * (n + 1) < M)
    {μ : YoungDiagram} (hgap : μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), IsAdmissiblePoint β (partitionPoint n M β μ ∘ σ) := by
  have hanti : ∀ i j : ℕ, i ≤ j → μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti
  set z : ℕ → ℤ := fun j => (β : ℤ) * j - μ.rowLen j with hz
  have hstep : ∀ i, z i + β ≤ z (i + 1) := fun i => by
    have := hanti i (i + 1) (by omega)
    simp only [hz, Nat.cast_succ, mul_add, mul_one]
    omega
  rcases lt_or_eq_of_le hgap with hlt | heq
  · refine ⟨1, isAdmissiblePoint_intCast_of_steps (z := fun j => z j) (fun i => hstep i) ?_⟩
    simp only [hz, Fin.val_last, Fin.val_zero, Nat.cast_zero, mul_zero]
    zify at hlt
    linarith
  · obtain ⟨i, hin, hi⟩ : ∃ i < n, z i + β < z (i + 1) := by
      by_contra hall
      push Not at hall
      have hzero : ∀ j ≤ n, z j = z 0 + (β : ℤ) * j := fun j hj => by
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hall j (by omega)
          have h2 := hstep j
          have h3 := ih (by omega)
          push_cast [mul_add]
          omega
      have h := hzero n le_rfl
      simp only [hz, Nat.cast_zero, mul_zero] at h
      have h0 : (μ.rowLen n : ℤ) = μ.rowLen 0 := by linarith
      norm_cast at h0
      omega
    set w : Fin (n + 1) → ℤ := fun j =>
      z (((j : ℕ) + (i + 1)) % (n + 1)) + (if (j : ℕ) + (i + 1) ≤ n then 0 else (M : ℤ)) with hw
    refine ⟨Equiv.addRight (⟨i + 1, by omega⟩ : Fin (n + 1)), ?_⟩
    have hp : partitionPoint n M β μ ∘ Equiv.addRight (⟨i + 1, by omega⟩ : Fin (n + 1)) =
        fun j => (w j : ZMod M) := funext fun j => by
      have hv : ((j + (⟨i + 1, by omega⟩ : Fin (n + 1)) : Fin (n + 1)) : ℕ) =
          ((j : ℕ) + (i + 1)) % (n + 1) := by
        rw [Fin.val_add]
      simp only [Function.comp_apply, Equiv.coe_addRight, partitionPoint, hv, hw, Int.cast_add]
      split_ifs <;> simp [hz]
    rw [hp]
    refine isAdmissiblePoint_intCast_of_steps (fun j => ?_) ?_
    · simp only [hw, Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy ((j : ℕ) + (i + 1)) n with h | h | h
      · rw [if_pos h.le, if_pos (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), show (j : ℕ) + 1 + (i + 1) = (j : ℕ) + (i + 1) + 1 by omega]
        have := hstep ((j : ℕ) + (i + 1))
        omega
      · rw [if_pos h.le, if_neg (by omega), Nat.mod_eq_of_lt (by omega),
          show (j : ℕ) + 1 + (i + 1) = n + 1 by omega, Nat.mod_self, h]
        have he : z 0 + M = z n + β := by
          simp only [hz, Nat.cast_zero, mul_zero]
          zify at heq
          linarith
        omega
      · have := j.2
        rw [if_neg (by omega), if_neg (by omega), Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (show n + 1 ≤ (j : ℕ) + 1 + (i + 1) by omega),
          Nat.mod_eq_of_lt (by omega),
          show (j : ℕ) + 1 + (i + 1) - (n + 1) = (j : ℕ) + (i + 1) - (n + 1) + 1 by omega]
        have := hstep ((j : ℕ) + (i + 1) - (n + 1))
        omega
    · simp only [hw, Fin.val_last, Fin.val_zero, zero_add]
      rw [if_neg (by omega), if_pos (show i + 1 ≤ n by omega),
        Nat.mod_eq_sub_mod (show n + 1 ≤ n + (i + 1) by omega),
        show n + (i + 1) - (n + 1) = i by omega, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- **A partition below `M - β (N - 1)` is determined by its set of residues**: two partitions with
at most `N = n + 1` parts, all shorter than that, have different sets. -/
theorem eq_of_image_partitionPoint_eq (hβ : 0 < β) {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (hν : ν.colLen 0 ≤ n + 1) (hμM : μ.rowLen 0 + β * n < M)
    (hνM : ν.rowLen 0 + β * n < M)
    (h : univ.image (partitionPoint n M β μ) = univ.image (partitionPoint n M β ν)) : μ = ν := by
  have : NeZero M := ⟨by omega⟩
  set e : YoungDiagram → Fin (n + 1) → ℕ := fun μ j => μ.rowLen j + β * (n - j) with he
  have hanti : ∀ μ, StrictAnti (e μ) := fun μ a b hab => by
    have h1 := μ.rowLen_anti a b hab.le
    have h2 : β * (n - b) < β * (n - a) := Nat.mul_lt_mul_of_pos_left (by omega) hβ
    simp only [he]
    omega
  have hlt : ∀ μ : YoungDiagram, μ.rowLen 0 + β * n < M → ∀ j, e μ j < M := fun μ hM j => by
    have h1 := μ.rowLen_anti 0 j (Nat.zero_le _)
    have h2 : β * (n - j) ≤ β * n := Nat.mul_le_mul_left β (Nat.sub_le n j)
    simp only [he]
    omega
  have hcast : ∀ (μ : YoungDiagram) j, partitionPoint n M β μ j = ((β * n : ℕ) : ZMod M) - e μ j :=
    fun μ j => by
      simp only [partitionPoint, he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub j.is_le]
      push_cast
      ring
  have hsub : ∀ μ ν : YoungDiagram, μ.rowLen 0 + β * n < M → ν.rowLen 0 + β * n < M →
      univ.image (partitionPoint n M β μ) = univ.image (partitionPoint n M β ν) →
      Set.range (e μ) ⊆ Set.range (e ν) := by
    rintro μ ν hμ hν h _ ⟨i, rfl⟩
    obtain ⟨j, -, hj⟩ := mem_image.1 (h ▸ mem_image_of_mem (partitionPoint n M β μ) (mem_univ i))
    rw [hcast, hcast, sub_right_inj] at hj
    refine ⟨j, ?_⟩
    have := congrArg ZMod.val hj
    rwa [ZMod.val_natCast_of_lt (hlt ν hν j), ZMod.val_natCast_of_lt (hlt μ hμ i)] at this
  have heq : e μ = e ν := ((hanti μ).range_inj (hanti ν)).1
    ((hsub μ ν hμM hνM h).antisymm (hsub ν μ hνM hμM h.symm))
  refine YoungDiagram.ext_rowLen fun j => ?_
  by_cases hj : j < n + 1
  · exact Nat.add_right_cancel (congrFun heq ⟨j, hj⟩)
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hμ.trans (not_lt.1 hj)),
      YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hν.trans (not_lt.1 hj))]

variable {K : Type*} [Field K]

/-- The factor of the Gaussian at a natural number, for `q = r²` and `A = r^(1 - β n)`. -/
theorem gaussianFactor_natCast [NeZero M] {r : Kˣ} (hq : (r ^ 2) ^ M = 1)
    (hA : (r ^ (1 - (β : ℤ) * n)) ^ M * (r ^ 2) ^ M.choose 2 = 1) (a : ℕ) :
    gaussianFactor (r ^ 2) (r ^ (1 - (β : ℤ) * n)) (a : ZMod M) =
      r ^ ((a : ℤ) ^ 2 - (β : ℤ) * n * a) := by
  induction a with
  | zero => simp [gaussianFactor]
  | succ a ih =>
    rw [gaussianFactor_eq hA]
    simp only [Nat.cast_succ, add_sub_cancel_right, ih]
    rw [show ((r ^ 2) ^ ((a : ZMod M)).val) = r ^ (2 * (a : ℤ)) by
        rw [show (a : ZMod M) = ((a : ℤ) : ZMod M) from (Int.cast_natCast a).symm,
          pow_val_eq_zpow hq, zpow_mul]
        norm_num,
      ← zpow_add, ← zpow_add]
    congr 1
    ring

end DAHA.TypeA

end

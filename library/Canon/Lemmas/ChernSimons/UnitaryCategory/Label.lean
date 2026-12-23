/-
The weights of SU(N) at level k, and the simple current that permutes them.
-/
import Canon.ChernSimons.UnitaryPlumbing

/-!
# Weights of `SU(N)` and `U(N)` at level `k`

The simple objects of `SU(N)` at level `k` are labelled by partitions with smallest part `0` and
largest part at most `k`.  Together with a charge `j / 2` of `U(1)` such a partition gives a point of
`ℝ^N`, the weight of `U(N)` shifted by `ρ`.  The simple current of `SU(N)` moves the smallest
coordinate of the point up by `k + N`, to the last place.

* `ChernSimons.SpecialUnitaryLabel`, `ChernSimons.SpecialUnitaryLabel.shifted`: the partitions, and the
  points of sum zero.
* `ChernSimons.SpecialUnitaryLabel.next`: the simple current on partitions.
* `ChernSimons.unitaryPoint`: the point of a partition and a charge.

This file contains lemmas and auxiliary definitions only.
-/

open Finset
open scoped Real

namespace ChernSimons

variable {N k : ℕ}

/-- The labels of `SU(N)` at level `k`: partitions with smallest part `0` and largest part at most
`k`, in increasing order. -/
def SpecialUnitaryLabel (N k : ℕ) : Type :=
  {lam : Fin N → ℕ // Monotone lam ∧ (∀ i : Fin N, (i : ℕ) = 0 → lam i = 0) ∧ ∀ i, lam i ≤ k}

namespace SpecialUnitaryLabel

/-- The weight `λ + ρ` projected to the hyperplane of sum zero. -/
noncomputable def shifted (lam : SpecialUnitaryLabel N k) (i : Fin N) : ℝ :=
  lam.1 i + weylVector N i - (∑ j, (lam.1 j : ℝ)) / N

/-- The empty partition. -/
instance : Zero (SpecialUnitaryLabel N k) :=
  ⟨⟨0, fun _ _ _ => le_rfl, fun _ _ => rfl, fun _ => Nat.zero_le _⟩⟩

/-- The parts of a partition, followed by `k`. -/
def ext (lam : SpecialUnitaryLabel N k) (i : ℕ) : ℕ :=
  if h : i < N then lam.1 ⟨i, h⟩ else k

theorem monotone_ext (lam : SpecialUnitaryLabel N k) : Monotone lam.ext := by
  intro i j hij
  unfold ext
  split_ifs with hi hj hj
  · exact lam.2.1 hij
  · exact lam.2.2.2 _
  · omega
  · exact le_rfl

theorem ext_le (lam : SpecialUnitaryLabel N k) (i : ℕ) : lam.ext i ≤ k := by
  unfold ext
  split_ifs
  exacts [lam.2.2.2 _, le_rfl]

theorem ext_zero (hN : 0 < N) (lam : SpecialUnitaryLabel N k) : lam.ext 0 = 0 := by
  rw [ext, dif_pos hN]
  exact lam.2.2.1 _ rfl

theorem ext_self (lam : SpecialUnitaryLabel N k) : lam.ext N = k :=
  dif_neg (lt_irrefl N)

/-- The simple current: the smallest part is taken away and `k` is added at the end, up to a
translation. -/
def next (lam : SpecialUnitaryLabel N k) : SpecialUnitaryLabel N k :=
  ⟨fun i => lam.ext (i + 1) - lam.ext 1,
    fun i j hij => Nat.sub_le_sub_right (lam.monotone_ext (Nat.add_le_add_right hij 1)) _,
    fun i hi => by
      change lam.ext (i + 1) - lam.ext 1 = 0
      rw [hi, Nat.sub_self],
    fun i => (Nat.sub_le _ _).trans (lam.ext_le _)⟩

end SpecialUnitaryLabel

/-- The weight of `U(N)` shifted by `ρ` that has the `SU(N)` part `lam` and the sum `j / 2`. -/
noncomputable def unitaryPoint (lam : SpecialUnitaryLabel N k) (j : ℤ) (i : Fin N) : ℝ :=
  lam.shifted i + j / (2 * N)

/-- The first coordinate moves up by `l`, to the last place. -/
def rotateUp (l : ℕ) (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h : (i : ℕ) + 1 < N then a ⟨i + 1, h⟩ else a ⟨0, i.pos⟩ + l

theorem sum_weylVector_eq_zero (N : ℕ) : ∑ i, weylVector N i = 0 := by
  unfold weylVector
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) N, sub_eq_zero]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two N)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · push_cast [Nat.cast_pred hN] at h ⊢
    linarith

theorem SpecialUnitaryLabel.sum_shifted (hN : 0 < N) (lam : SpecialUnitaryLabel N k) :
    ∑ i, lam.shifted i = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold shifted
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_weylVector_eq_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem sum_unitaryPoint (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    ∑ i, unitaryPoint lam j i = j / 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold unitaryPoint
  rw [Finset.sum_add_distrib, lam.sum_shifted hN, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem SpecialUnitaryLabel.cast_next (lam : SpecialUnitaryLabel N k) (i : Fin N) :
    (lam.next.1 i : ℝ) = lam.ext (i + 1) - lam.ext 1 :=
  Nat.cast_sub (lam.monotone_ext (Nat.le_add_left 1 _))

theorem SpecialUnitaryLabel.sum_next (hN : 0 < N) (lam : SpecialUnitaryLabel N k) :
    ∑ i, (lam.next.1 i : ℝ) = ∑ i, (lam.1 i : ℝ) + k - N * lam.ext 1 := by
  have h1 : ∑ i, (lam.1 i : ℝ) = ∑ i ∈ range N, (lam.ext i : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (lam.ext i : ℝ)) N]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ext, dif_pos i.2]
  have h2 : ∑ i : Fin N, (lam.ext (i + 1) : ℝ) = ∑ i ∈ range N, (lam.ext (i + 1) : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (lam.ext (i + 1) : ℝ)) N
  have h3 := Finset.sum_range_succ' (fun i => (lam.ext i : ℝ)) N
  rw [Finset.sum_range_succ, lam.ext_self, lam.ext_zero hN, Nat.cast_zero, add_zero] at h3
  simp only [lam.cast_next]
  rw [Finset.sum_sub_distrib, h2, ← h3, ← h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The simple current on points: the first coordinate moves up by `k + N`, to the last place. -/
theorem unitaryPoint_next (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    unitaryPoint lam.next (j + 2 * ((k + N : ℕ) : ℤ)) =
      rotateUp (k + N) (unitaryPoint lam j) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  funext i
  unfold rotateUp unitaryPoint SpecialUnitaryLabel.shifted
  rw [lam.sum_next hN, lam.cast_next]
  split_ifs with h
  · have h1 : (lam.1 ⟨i + 1, h⟩ : ℝ) = lam.ext (i + 1) := by
      rw [SpecialUnitaryLabel.ext, dif_pos h]
    rw [h1]
    unfold weylVector
    push_cast
    field_simp
    ring
  · have hi : (i : ℕ) + 1 = N := by omega
    have h1 : (lam.1 ⟨0, hN⟩ : ℝ) = 0 := by rw [lam.2.2.1 ⟨0, hN⟩ rfl, Nat.cast_zero]
    have h2 : ((i : ℕ) : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast hi)
    rw [h1, hi, lam.ext_self]
    unfold weylVector
    rw [h2]
    push_cast
    field_simp
    ring

theorem unitaryPoint_sub (hN : 0 < N) (lam : SpecialUnitaryLabel N k) (j : ℤ) (i : Fin N) :
    unitaryPoint lam j i = unitaryPoint lam j ⟨0, hN⟩ + ((lam.1 i + i : ℕ) : ℝ) := by
  have h1 : (lam.1 ⟨0, hN⟩ : ℝ) = 0 := by rw [lam.2.2.1 ⟨0, hN⟩ rfl, Nat.cast_zero]
  unfold unitaryPoint SpecialUnitaryLabel.shifted weylVector
  rw [h1]
  push_cast
  ring

theorem strictMono_unitaryPoint (lam : SpecialUnitaryLabel N k) (j : ℤ) :
    StrictMono (unitaryPoint lam j) := by
  intro i i' h
  rw [unitaryPoint_sub i.pos lam j i, unitaryPoint_sub i.pos lam j i']
  have h1 := lam.2.1 h.le
  have h2 : lam.1 i + i < lam.1 i' + i' := by omega
  have h3 : ((lam.1 i + i : ℕ) : ℝ) < ((lam.1 i' + i' : ℕ) : ℝ) := Nat.cast_lt.2 h2
  linarith

theorem unitaryPoint_sub_lt (lam : SpecialUnitaryLabel N k) (j : ℤ) (i i' : Fin N) :
    unitaryPoint lam j i' - unitaryPoint lam j i < ((k + N : ℕ) : ℝ) := by
  rw [unitaryPoint_sub i.pos lam j i, unitaryPoint_sub i.pos lam j i']
  have h1 := lam.2.2.2 i'
  have h2 : lam.1 i' + i' < k + N := by omega
  have h3 : ((lam.1 i' + i' : ℕ) : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_lt.2 h2
  have h4 : (0 : ℝ) ≤ ((lam.1 i + i : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- The points of the partitions and charges are the increasing tuples of width less than `k + N`
whose coordinates differ by integers and whose sum is half an integer. -/
theorem exists_unitaryPoint_eq (hN : 0 < N) {a : Fin N → ℝ} (ha : StrictMono a)
    (hl : ∀ i i', a i' - a i < ((k + N : ℕ) : ℝ)) (hz : ∀ i, ∃ n : ℤ, a i = a ⟨0, hN⟩ + n) {j : ℤ}
    (hj : ∑ i, a i = j / 2) : ∃ lam : SpecialUnitaryLabel N k, unitaryPoint lam j = a := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  choose n hn using hz
  have hmono : StrictMono n := fun i i' h => by
    have h1 := ha h
    rw [hn i, hn i'] at h1
    exact_mod_cast (add_lt_add_iff_left _).1 h1
  have h0 : n 0 = 0 := by
    have h1 := hn 0
    have h2 : (n 0 : ℝ) = 0 := by
      change a 0 = a 0 + _ at h1
      linarith
    exact_mod_cast h2
  have hmono' : Monotone fun i : Fin (M + 1) => n i - i := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    have := hmono i.castSucc_lt_succ
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    omega
  have hpos (i : Fin (M + 1)) : 0 ≤ n i - i := by
    have h1 := hmono' (Fin.zero_le i)
    simp only [h0, Fin.val_zero, Nat.cast_zero, sub_zero] at h1
    exact h1
  have hcast (i : Fin (M + 1)) : (((n i - i).toNat : ℕ) : ℤ) = n i - i := Int.toNat_of_nonneg (hpos i)
  have hle (i : Fin (M + 1)) : n i - i ≤ k := by
    have h1 := hmono' (Fin.le_last i)
    have h2 := hl 0 (Fin.last M)
    have h3 := hn (Fin.last M)
    have h4 : (n (Fin.last M) : ℝ) < ((k + (M + 1) : ℕ) : ℝ) := by
      change _ = a 0 + _ at h3
      linarith
    have h5 : n (Fin.last M) < k + (M + 1) := by exact_mod_cast h4
    simp only [Fin.val_last] at h1
    omega
  let lam : SpecialUnitaryLabel (M + 1) k :=
    ⟨fun i => (n i - i).toNat, fun i i' h => Int.toNat_le_toNat (hmono' h), fun i hi => by
      have : i = 0 := Fin.ext hi
      subst this
      simp [h0], fun i => Int.toNat_le.2 (hle i)⟩
  refine ⟨lam, ?_⟩
  have h1 (i : Fin (M + 1)) : unitaryPoint lam j i = a i + (unitaryPoint lam j 0 - a 0) := by
    have h2 : ((lam.1 i + i : ℕ) : ℤ) = n i := by
      rw [Nat.cast_add]
      exact (congrArg (· + (i : ℤ)) (hcast i)).trans (sub_add_cancel _ _)
    have h3 : ((lam.1 i + i : ℕ) : ℝ) = n i := by rw [← h2, Int.cast_natCast]
    rw [unitaryPoint_sub hN lam j i, h3, hn i]
    change unitaryPoint lam j 0 + _ = a 0 + _ + _
    ring
  have h2 := sum_unitaryPoint hN lam j
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, hj, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_eq_left, mul_eq_zero] at h2
  have h3 := h2.resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))
  funext i
  rw [h1 i, h3, add_zero]

theorem unitaryPoint_injective (hN : 0 < N) {lam lam' : SpecialUnitaryLabel N k} {j j' : ℤ}
    (h : unitaryPoint lam j = unitaryPoint lam' j') : lam = lam' ∧ j = j' := by
  refine ⟨Subtype.ext (funext fun i => ?_), ?_⟩
  · have h1 := unitaryPoint_sub hN lam j i
    have h2 := unitaryPoint_sub hN lam' j' i
    rw [h, h2, add_right_inj, Nat.cast_inj] at h1
    omega
  · have h1 := sum_unitaryPoint hN lam j
    rw [h, sum_unitaryPoint hN lam' j'] at h1
    have h2 : (j' : ℝ) = j := by linarith
    exact_mod_cast h2.symm

end ChernSimons

/-
The partitions of SU(N) at a level with a given set of residues and a given number of boxes.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Window

/-!
# Partitions by residues and boxes

A spread tuple is an increasing tuple of `N = n + 1` integers with steps of at least `β`, also
from the last entry to the first plus `M`.  Its last entry less `M` can be put in front: this keeps
the residues modulo `M` and lowers the sum by `M`.  So for `M = k + β N` the residues of a partition
and a number of boxes modulo `N M` belong to one partition with fewer than `N` rows and at most `k`
columns and one number of full columns modulo `M`.

## Main results

* `DAHA.TypeA.exists_label_of_residues`: the partition exists.
* `DAHA.TypeA.label_eq_of_residues`: there is only one.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n k β M : ℕ}

/-- An increasing tuple with steps of at least `β`, also from the last entry to the first plus
`M`. -/
def IsSpread (M β : ℕ) (z : Fin (n + 1) → ℤ) : Prop :=
  (∀ j : Fin n, z j.castSucc + β ≤ z j.succ) ∧ z (Fin.last n) + β ≤ z 0 + M

namespace IsSpread

variable {y z : Fin (n + 1) → ℤ}

/-- A spread tuple increases. -/
theorem strictMono (h : IsSpread M β z) (hβ : 0 < β) : StrictMono z :=
  Fin.strictMono_iff_lt_succ.2 fun j => by have := h.1 j; omega

/-- The entries of a spread tuple differ by less than `M`. -/
theorem lt_add (h : IsSpread M β z) (hβ : 0 < β) (a b : Fin (n + 1)) : z b < z a + M := by
  have h1 := (h.strictMono hβ).monotone (Fin.le_last b)
  have h2 := (h.strictMono hβ).monotone (Fin.zero_le a)
  have := h.2
  omega

/-- **A spread tuple is determined by its residues and its sum.** -/
theorem eq_of_image_eq (hy : IsSpread M β y) (hz : IsSpread M β z) (hβ : 0 < β)
    (h : (univ.image fun j => (y j : ZMod M)) = univ.image fun j => (z j : ZMod M))
    (hsum : ∑ j, y j = ∑ j, z j) : y = z := by
  have hex : ∀ j, ∃ l, ∃ m : ℤ, y j = z l + M * m := fun j => by
    obtain ⟨l, -, hl⟩ := mem_image.1 (h ▸ mem_image_of_mem _ (mem_univ j))
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hl
    exact ⟨l, m, by linarith⟩
  choose σ m hm using hex
  have hσ : Function.Injective σ := fun a b hab => by
    have ha := hm a
    have hb := hm b
    rw [← hab] at hb
    have h1 := hy.lt_add hβ a b
    have h2 := hy.lt_add hβ b a
    have hMpos : (0 : ℤ) < M := by linarith
    have : m a = m b := by nlinarith
    exact (hy.strictMono hβ).injective (by rw [ha, hb, this])
  have hbij := Finite.injective_iff_bijective.1 hσ
  have hmle : ∀ a b, ¬(0 < m a ∧ m b < 0) := fun a b ⟨ha, hb⟩ => by
    have h1 := hy.lt_add hβ b a
    have h2 := hz.lt_add hβ (σ a) (σ b)
    rw [hm a, hm b] at h1
    have hMpos : (0 : ℤ) < M := by linarith [hy.lt_add hβ a a]
    nlinarith
  have hm0 : ∀ j, m j = 0 := by
    have hs : ∑ j, m j = 0 := by
      have h1 : ∑ j, y j = ∑ j, z j + M * ∑ j, m j := by
        rw [mul_sum, ← Equiv.sum_comp (Equiv.ofBijective σ hbij) z, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => hm j
      have hMpos : (0 : ℤ) < M := by linarith [hy.lt_add hβ 0 0]
      exact (mul_eq_zero.1 (by linarith : (M : ℤ) * ∑ j, m j = 0)).resolve_left hMpos.ne'
    by_contra hne
    obtain ⟨a, -, ha⟩ := exists_pos_of_sum_zero_of_exists_nonzero m hs (by simpa using hne)
    obtain ⟨b, -, hb⟩ := exists_pos_of_sum_zero_of_exists_nonzero (fun j => -m j)
      (by simpa using hs) (by simpa using hne)
    exact hmle a b ⟨ha, by linarith⟩
  have hyz : y = z ∘ σ := funext fun j => by simp [hm j, hm0 j]
  refine (hy.strictMono hβ).range_inj (hz.strictMono hβ) |>.1 ?_
  rw [hyz, hbij.2.range_comp]

/-- A spread tuple can be shifted. -/
theorem add_const (h : IsSpread M β z) (c : ℤ) : IsSpread M β fun j => z j + c :=
  ⟨fun j => by linarith [h.1 j], by linarith [h.2]⟩

/-- **The last entry less `M` put in front.** -/
theorem exists_rotate (h : IsSpread M β z) (hM : β ≤ M) : ∃ y : Fin (n + 1) → ℤ, IsSpread M β y ∧
    (univ.image fun j => (y j : ZMod M)) = (univ.image fun j => (z j : ZMod M)) ∧
      ∑ j, y j = ∑ j, z j - M := by
  refine ⟨Fin.cons (z (Fin.last n) - M) fun j : Fin n => z j.castSucc, ⟨fun j => ?_, ?_⟩, ?_, ?_⟩
  · rw [Fin.cons_succ]
    obtain _ | n := n
    · exact j.elim0
    induction j using Fin.cases with
    | zero =>
      have := h.2
      simp only [Fin.castSucc_zero, Fin.cons_zero]
      omega
    | succ j =>
      rw [Fin.castSucc_succ, Fin.cons_succ]
      exact h.1 j.castSucc
  · rw [Fin.cons_zero, sub_add_cancel]
    obtain _ | n := n
    · simp
      omega
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact h.1 (Fin.last n)
  · ext x
    simp only [mem_image, mem_univ, true_and]
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ' (P := fun j => (z j : ZMod M) = x), or_comm]
    simp
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- The last entry less `M` put in front several times. -/
theorem exists_iterate (h : IsSpread M β z) (hM : β ≤ M) (t : ℕ) :
    ∃ y : Fin (n + 1) → ℤ, IsSpread M β y ∧
      (univ.image fun j => (y j : ZMod M)) = (univ.image fun j => (z j : ZMod M)) ∧
        ∑ j, y j = ∑ j, z j - t * M := by
  induction t with
  | zero => exact ⟨z, h, rfl, by simp⟩
  | succ t ih =>
    obtain ⟨y, hy, hi, hs⟩ := ih
    obtain ⟨x, hx, hi', hs'⟩ := hy.exists_rotate hM
    exact ⟨x, hx, hi'.trans hi, by rw [hs', hs]; push_cast; ring⟩

/-- The numbers `β j - μ_j - s` of a partition with `μ_1 - μ_N ≤ k` are a spread tuple. -/
theorem of_rowLen {μ : YoungDiagram} (h : μ.rowLen 0 ≤ μ.rowLen n + k) (s : ℤ) :
    IsSpread (k + β * (n + 1)) β fun j : Fin (n + 1) => (β * j - μ.rowLen j - s : ℤ) := by
  refine ⟨fun j => ?_, ?_⟩
  · have := μ.rowLen_anti j (j + 1) (Nat.le_succ _)
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast
    linarith [(Nat.cast_le (α := ℤ)).2 this]
  · have := (Nat.cast_le (α := ℤ)).2 h
    push_cast at this
    simp only [Fin.val_last, Fin.val_zero]
    push_cast
    linarith

end IsSpread

/-- The sum of the numbers `β j - μ_j - s`. -/
theorem sum_rowLen {μ : YoungDiagram} (h : μ.colLen 0 ≤ n + 1) (s : ℤ) :
    ∑ j : Fin (n + 1), (β * j - μ.rowLen j - s : ℤ) =
      β * ∑ j : Fin (n + 1), (j : ℤ) - (μ.card + s * (n + 1)) := by
  rw [YoungDiagram.card_eq_sum h, ← Fin.sum_univ_eq_sum_range]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
  push_cast
  simp
  ring

/-- A partition with fewer than `N` rows and at most `k` columns, with `s` full columns added, is
determined by its residues modulo `M = k + β N` and its number of boxes modulo `N M`. -/
theorem label_eq_of_residues (hβ : 0 < β) {i i' : YoungDiagram} (hi : i.colLen 0 ≤ n)
    (hik : i.rowLen 0 ≤ k) (hi' : i'.colLen 0 ≤ n) (hik' : i'.rowLen 0 ≤ k) {s s' : ℕ}
    (hs : s < k + β * (n + 1)) (hs' : s' < k + β * (n + 1))
    (h : (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j - s) =
      univ.image fun j => partitionPoint n (k + β * (n + 1)) β i' j - s')
    (hc : ((i.card + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))) =
      ((i'.card + s' * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1))))) : i = i' ∧ s = s' := by
  set M := k + β * (n + 1) with hM
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (i'.card + s' * (n + 1) : ℤ) - (i.card + s * (n + 1)) =
      (n + 1) * M * w := by
    obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((i.card + s * (n + 1) : ℕ) : ℤ)
      ((i'.card + s' * (n + 1) : ℕ) : ℤ) _).1 (by exact_mod_cast hc)
    exact ⟨w, by push_cast at hw ⊢; linarith⟩
  have hn : i.rowLen n = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_zero_le hi
  have hn' : i'.rowLen n = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_zero_le hi'
  have heq := (IsSpread.of_rowLen (β := β) (hik.trans (Nat.le_add_left k (i.rowLen n)))
    s).eq_of_image_eq ((IsSpread.of_rowLen (hik'.trans (Nat.le_add_left k (i'.rowLen n)))
      s').add_const (M * w)) hβ (by simpa [partitionPoint, ← hM] using h) (by
        rw [sum_add_distrib, sum_rowLen (hi.trans n.le_succ), sum_rowLen (hi'.trans n.le_succ)]
        simp
        linarith)
  have hlast := congrFun heq (Fin.last n)
  simp only [Fin.val_last, hn, hn', Nat.cast_zero] at hlast
  have hw0 : w = 0 := by
    have h1 : (s : ℤ) < M := mod_cast hs
    have h2 : (s' : ℤ) < M := mod_cast hs'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  subst hw0
  have hss : s = s' := by omega
  subst hss
  refine ⟨YoungDiagram.ext_rowLen fun j => ?_, rfl⟩
  rcases lt_or_ge j (n + 1) with hj | hj
  · have := congrFun heq ⟨j, hj⟩
    simp only at this
    omega
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by omega),
      YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by omega)]

/-- **The partition with given residues and a given number of boxes**: the residues modulo
`M = k + β N` of a partition `μ` with at most `N` rows and `μ_1 - μ_N ≤ k` are those of a partition
with fewer than `N` rows, at most `k` columns and `s` full columns added, whose number of boxes
modulo `N M` can be any `c` that is that of `μ` modulo `M`. -/
theorem exists_label_of_residues (hβ : 0 < β) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {c : ℤ}
    (hc : (c : ZMod (k + β * (n + 1))) = μ.card) :
    ∃ i : YoungDiagram, i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k ∧ ∃ s < k + β * (n + 1),
      (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j - s) =
        univ.image (partitionPoint n (k + β * (n + 1)) β μ) ∧
      ((i.card + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))) = c := by
  set M := k + β * (n + 1) with hM
  have hMpos : (0 : ℤ) < M := by
    have : 0 < M := by rw [hM]; positivity
    exact_mod_cast this
  obtain ⟨u, hu⟩ : ∃ u : ℤ, c - μ.card = M * u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (μ.card : ℤ) c M).1 (by rw [hc]; simp)
  obtain ⟨y, hy, himg, hsum⟩ := (IsSpread.of_rowLen (β := β) hgap 0).exists_iterate
    (hM ▸ by nlinarith) (u % (n + 1)).toNat
  rw [sum_rowLen hμ, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))] at hsum
  obtain ⟨i, hi⟩ : ∃ i : YoungDiagram, i.colLen 0 ≤ n ∧ ∀ j : Fin (n + 1),
      (i.rowLen j : ℤ) = y (Fin.last n) - y j - β * (n - j) := by
    set f : Fin (n + 1) → ℤ := fun j => y (Fin.last n) - y j - β * (n - j) with hf
    have hanti : Antitone f := Fin.antitone_iff_succ_le.2 fun j => by
      have := hy.1 j
      simp only [hf, Fin.val_succ, Fin.val_castSucc]
      push_cast
      linarith
    have hlast : f (Fin.last n) = 0 := by simp [hf]
    have hanti' : Antitone fun j : ℕ => (f ⟨min j n, by omega⟩).toNat := fun a b hab =>
      Int.toNat_le_toNat (hanti (Fin.mk_le_mk.2 (min_le_min_right n hab)))
    refine ⟨YoungDiagram.ofRows (n + 1) _ hanti', colLen_le_of_rowLen_eq_zero ?_, fun j => ?_⟩
    · rw [YoungDiagram.rowLen_ofRows, if_pos n.lt_succ_self]
      simp only [min_self]
      exact congrArg Int.toNat hlast
    · rw [YoungDiagram.rowLen_ofRows, if_pos j.2]
      simp only [min_eq_left j.is_le, Fin.eta]
      exact Int.toNat_of_nonneg (hlast.symm.le.trans (hanti (Fin.le_last j)))
  obtain ⟨hin, hrow⟩ := hi
  set r : ℤ := β * n - y (Fin.last n) with hr
  have hr0 := Int.emod_nonneg r hMpos.ne'
  have hyj : ∀ j : Fin (n + 1), y j = β * j - i.rowLen j - r := fun j => by
    rw [hrow, hr]
    ring
  refine ⟨i, hin, ?_, (r % M).toNat, ?_, ?_, ?_⟩
  · have h0 := hrow 0
    have h2 := hy.2
    rw [Fin.val_zero] at h0
    push_cast at h0 h2
    have : (i.rowLen 0 : ℤ) ≤ k := by linarith
    exact_mod_cast this
  · have := Int.emod_lt_of_pos r hMpos
    omega
  · have h : ∀ ν : YoungDiagram, univ.image (partitionPoint n M β ν) =
        univ.image fun j : Fin (n + 1) => ((β * j - ν.rowLen j - 0 : ℤ) : ZMod M) := fun ν =>
      image_congr fun j _ => by simp [partitionPoint]
    rw [h, ← himg]
    refine image_congr fun j _ => ?_
    have hs : (((r % M).toNat : ℕ) : ZMod M) = (r : ZMod M) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hr0, ZMod.intCast_mod]
    simp only [hs, hyj j, partitionPoint]
    push_cast
    ring
  · have h1 : (i.card + r * (n + 1) : ℤ) = μ.card + u % (n + 1) * M := by
      have h := sum_rowLen (β := β) (hin.trans n.le_succ) r
      rw [← sum_congr rfl fun j _ => hyj j, hsum] at h
      linarith
    have h2 := Int.emod_add_mul_ediv r M
    have h3 := Int.emod_add_mul_ediv u (n + 1)
    rw [← Int.cast_natCast]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨u / (n + 1) + r / M, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg hr0]
    linear_combination hu - h1 - (n + 1) * h2 - M * h3

end DAHA.TypeA

end

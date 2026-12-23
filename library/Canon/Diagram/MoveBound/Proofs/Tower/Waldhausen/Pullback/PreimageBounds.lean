/-
The numerals of a pulled cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.PreimageSurface
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Drop
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.LakePoints

/-!
# The numerals of a pulled cut

The bounds on the compressed preimage of a surface, on the dropping of its closed components, on
its straight points and on the list of its cut are towers of the size of the piece.

## Main results

* `LowDimensionalTopology.Tower.trackingBound_le`: the compression is a tower above its numerals.
* `LowDimensionalTopology.Tower.pulledNumeral_le`: the numeral of a pulled cut.

This file contains auxiliary lemmas only.
-/

open Diagram NormalSurfaces.Knottedness

namespace LowDimensionalTopology.Tower

/-- A sum of two numbers below a tower lies below the next one. -/
theorem iteratedExp_sum_le {j X a b : ℕ} (hX : 0 < X) (ha : a ≤ iteratedExp j X)
    (hb : b ≤ iteratedExp j X) : a + b ≤ iteratedExp (j + 1) X :=
  (Nat.add_le_add ha hb).trans ((two_mul _).symm.le.trans (two_mul_iteratedExp_le j hX))

/-- Small numerals lie below a tower of height two. -/
private theorem small_le_iteratedExp {j X a : ℕ} (hX : 10 ≤ X) (ha : a ≤ 2000) (hj : 2 ≤ j) :
    a ≤ iteratedExp j X := by
  have h₁ : (2 : ℕ) ^ 10 ≤ iteratedExp 1 X := by
    rw [iteratedExp_succ, iteratedExp_zero]
    exact Nat.pow_le_pow_right (by norm_num) hX
  have h₂ := two_mul_iteratedExp_le 1 (show 0 < X by omega)
  refine le_trans ?_ (iteratedExp_le_iteratedExp hj le_rfl)
  norm_num at h₁ h₂ ⊢
  omega

section Numerals

variable {X j : ℕ} (hX : 10 ≤ X) (hj : 2 ≤ j) {m L A : ℕ} (hm : m ≤ iteratedExp j X)
  (hL : L ≤ iteratedExp j X)
include hX hj hm hL

/-- The bound on the tracking is a tower. -/
theorem trackingBound_le {T k : ℕ} (hT : T ≤ iteratedExp j X) (hk : k ≤ iteratedExp j X) :
    trackingBound m T k L ≤ iteratedExp (j + 40) X := by
  have h₀ : 0 < X := by omega
  have up : ∀ {a i : ℕ} l, a ≤ iteratedExp i X → i ≤ l → a ≤ iteratedExp l X := fun l h hil =>
    h.trans (iteratedExp_le_iteratedExp hil le_rfl)
  have num : ∀ (a : ℕ) {i : ℕ}, a ≤ 2000 → j ≤ i → a ≤ iteratedExp i X := fun a {i} ha hi =>
    small_le_iteratedExp hX ha (hj.trans hi)
  have hpp : preimagePoints m L ≤ iteratedExp (j + 4) X :=
    up _ (iteratedExp_mul_le h₀ (up (j + 1) hm (by omega))
      (iteratedExp_sum_le h₀ hL (num 1 (by norm_num) le_rfl))) (by omega)
  have h2pp : 2 * preimagePoints m L ≤ iteratedExp (j + 6) X :=
    iteratedExp_mul_le h₀ (num 2 (by norm_num) (by omega)) hpp
  set p := preimagePoints m L
  have hbase : (4 * T * (m + 3) + 3) * (p + 2) ≤ iteratedExp (j + 8) X :=
    iteratedExp_mul_le h₀ (up (j + 6) (iteratedExp_sum_le h₀ (iteratedExp_mul_le h₀
      (iteratedExp_mul_le h₀ (num 4 (by norm_num) le_rfl) hT)
      (up _ (iteratedExp_sum_le h₀ hm (num 3 (by norm_num) le_rfl)) (by omega)))
      (num 3 (by norm_num) (by omega))) (by omega))
      (up (j + 6) (iteratedExp_sum_le h₀ hpp (num 2 (by norm_num) (by omega))) (by omega))
  have hexp : (2 * k + 3) ^ (2 * p) ≤ iteratedExp (j + 9) X :=
    iteratedExp_pow_le h₀ (up (j + 6) (iteratedExp_sum_le h₀
      (iteratedExp_mul_le h₀ (num 2 (by norm_num) le_rfl) hk) (num 3 (by norm_num) (by omega)))
      (by omega)) h2pp
  have hW : compressionBound m T k (2 * p) p ≤ iteratedExp (j + 12) X := by
    unfold compressionBound
    exact iteratedExp_pow_le h₀ (up _ hbase (by omega)) hexp
  unfold trackingBound
  simp only
  set W := compressionBound m T k (2 * p) p
  have b₁ : 64 * (W + m + 1) ≤ iteratedExp (j + 16) X :=
    iteratedExp_mul_le h₀ (num 64 (by norm_num) (by omega)) (iteratedExp_sum_le h₀
      (iteratedExp_sum_le h₀ hW (up _ hm (by omega))) (num 1 (by norm_num) (by omega)))
  have b₂ : (2 * m + 7) * (W + 5) ≤ iteratedExp (j + 15) X :=
    iteratedExp_mul_le h₀ (up (j + 13) (iteratedExp_sum_le h₀
      (iteratedExp_mul_le h₀ (num 2 (by norm_num) le_rfl) hm) (num 7 (by norm_num) (by omega)))
      (by omega)) (iteratedExp_sum_le h₀ hW (num 5 (by norm_num) (by omega)))
  have b₃ : (2 * p + 1) * ((2 * m + 7) * (W + 5)) ≤ iteratedExp (j + 17) X :=
    iteratedExp_mul_le h₀ (up (j + 15) (iteratedExp_sum_le h₀ h2pp
      (num 1 (by norm_num) (by omega))) (by omega)) b₂
  exact up _ (iteratedExp_pow_le h₀ (up (j + 17) b₁ (by omega)) b₃) (by omega)

variable {Φ : ℕ → ℕ} (hΦ : ∀ {a i : ℕ}, a ≤ iteratedExp i X → Φ a ≤ iteratedExp (i + 4) X)
include hΦ

/-- The bound on the split map of the preimage is a tower. -/
theorem preimageBound_le (hA : A ≤ iteratedExp j X) :
    preimageBound Φ m L A ≤ iteratedExp (j + 20) X := by
  have h₀ : 0 < X := by omega
  have up : ∀ {a i : ℕ} l, a ≤ iteratedExp i X → i ≤ l → a ≤ iteratedExp l X := fun l h hil =>
    h.trans (iteratedExp_le_iteratedExp hil le_rfl)
  have num : ∀ (a : ℕ) {i : ℕ}, a ≤ 2000 → j ≤ i → a ≤ iteratedExp i X := fun a {i} ha hi =>
    small_le_iteratedExp hX ha (hj.trans hi)
  unfold preimageBound
  have hq : (m + 2) * A ≤ iteratedExp (j + 3) X :=
    iteratedExp_mul_le h₀ (iteratedExp_sum_le h₀ hm (num 2 (by norm_num) le_rfl))
      (up _ hA (by omega))
  set q := (m + 2) * A
  have b₁ : Φ q + 5 * q + 6 ≤ iteratedExp (j + 9) X :=
    iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ (hΦ hq)
      (up (j + 7) (iteratedExp_mul_le h₀ (num 5 (by norm_num) (by omega)) hq) (by omega)))
      (num 6 (by norm_num) (by omega))
  have b₂ : 2 * (m * (L + 1)) ≤ iteratedExp (j + 5) X :=
    iteratedExp_mul_le h₀ (num 2 (by norm_num) (by omega)) (iteratedExp_mul_le h₀
      (up (j + 1) hm (by omega)) (iteratedExp_sum_le h₀ hL (num 1 (by norm_num) le_rfl)))
  have b₃ : 12 * q ≤ iteratedExp (j + 5) X :=
    iteratedExp_mul_le h₀ (num 12 (by norm_num) (by omega)) hq
  have b₄ : 30 * (L + 2) ≤ iteratedExp (j + 3) X :=
    iteratedExp_mul_le h₀ (num 30 (by norm_num) (by omega))
      (iteratedExp_sum_le h₀ hL (num 2 (by norm_num) le_rfl))
  exact up _ (iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀
    (iteratedExp_mul_le h₀ (up (j + 9) hq (by omega)) b₁) (up (j + 11) b₂ (by omega)))
    (up (j + 12) b₃ (by omega))) (up (j + 13) b₄ (by omega))) (by omega)

omit hL in
/-- The bound on a straightened split map is a tower. -/
theorem straightBound_le : straightBound Φ m ≤ iteratedExp (j + 20) X := by
  have h₀ : 0 < X := by omega
  have up : ∀ {a i : ℕ} l, a ≤ iteratedExp i X → i ≤ l → a ≤ iteratedExp l X := fun l h hil =>
    h.trans (iteratedExp_le_iteratedExp hil le_rfl)
  have num : ∀ (a : ℕ) {i : ℕ}, a ≤ 2000 → j ≤ i → a ≤ iteratedExp i X := fun a {i} ha hi =>
    small_le_iteratedExp hX ha (hj.trans hi)
  have hN : 8 * m + 16 ≤ iteratedExp (j + 3) X :=
    iteratedExp_sum_le h₀ (iteratedExp_mul_le h₀ (num 8 (by norm_num) le_rfl) hm)
      (num 16 (by norm_num) (by omega))
  unfold straightBound
  set N := 8 * m + 16
  have b₁ : Φ N + 5 * N + 8 ≤ iteratedExp (j + 9) X :=
    iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ (hΦ hN)
      (up (j + 7) (iteratedExp_mul_le h₀ (num 5 (by norm_num) (by omega)) hN) (by omega)))
      (num 8 (by norm_num) (by omega))
  exact up _ (iteratedExp_mul_le h₀ (num 20 (by norm_num) (by omega))
    (iteratedExp_mul_le h₀ (up (j + 9) hN (by omega)) b₁)) (by omega)

omit hL in
/-- The bounds in powers and values of the bound on fillings are towers. -/
theorem powBound_le {p q : ℕ} (hp : p ≤ 2000) (hq : q ≤ 2000) :
    m ^ p * (Φ (m ^ q) + 1) ≤ iteratedExp (j + 10) X := by
  have h₀ : 0 < X := by omega
  exact iteratedExp_mul_le h₀ ((iteratedExp_pow_le h₀ hm
      (small_le_iteratedExp hX hp hj)).trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
    (iteratedExp_sum_le h₀
      (hΦ (iteratedExp_pow_le h₀ hm (small_le_iteratedExp hX hq hj)))
      (small_le_iteratedExp hX (by norm_num) (by omega)))

end Numerals

/-- **The numerals of a pulled cut.** -/
theorem pulledNumeral_le {s n dl m c₁ c₂ : ℕ} {Φ : ℕ → ℕ}
    (hΦ : ∀ n, Φ n ≤ iteratedExp 3 (s + n + 10)) (hn : n ≤ s) (hdl : dl ≤ s) (hm : m ≤ 12 * s)
    {A T W B₀ B₁ B₂ : ℕ} (hA : A = 4 * (s + 2 * (s + 1) + 1))
    (hT : T = iteratedExp 9 (n + dl + 2 * preimagePoints m s + 10))
    (hW : W = trackingBound m T 2000 s)
    (hB₀ : B₀ = 6 * (3 * preimageBound Φ m s A + 3) * (W + 2) + (W + 1) * A + s * (W + 1) + 6)
    (hB₁ : B₁ = PatternedComplex.Pattern.dropBound Φ (c₁ + m + s + A + B₀ + 8))
    (hB₂ : B₂ = straightBound Φ B₁)
    (h₁ : c₁ ≤ W) (h₂ : c₂ ≤ c₁) :
    let E := c₂ + m + n + dl + c₂ + s + A + B₂ + 24
    E ^ 16 * (Φ (E ^ 16) + 1) ≤ iteratedExp 512 (s + 10) := by
  intro E
  set X := s + 10 with hX
  have h₀ : 0 < X := by omega
  have hX' : 10 ≤ X := by omega
  have up : ∀ {a i : ℕ} l, a ≤ iteratedExp i X → i ≤ l → a ≤ iteratedExp l X := fun l h hil =>
    h.trans (iteratedExp_le_iteratedExp hil le_rfl)
  have lin : ∀ {a : ℕ}, a ≤ 16 * X → a ≤ iteratedExp 4 X := fun ha => by
    have := two_mul_iteratedExp_le 0 h₀
    have := two_mul_iteratedExp_le 1 h₀
    have := two_mul_iteratedExp_le 2 h₀
    have := two_mul_iteratedExp_le 3 h₀
    simp only [iteratedExp_zero, Nat.reduceAdd] at *
    omega
  have hphi : ∀ {a i : ℕ}, a ≤ iteratedExp i X → Φ a ≤ iteratedExp (i + 4) X := fun {a i} ha => by
    refine (hΦ a).trans ((iteratedExp_mono_right 3 (?_ : _ ≤ iteratedExp (i + 1) X)).trans ?_)
    · have := iteratedExp_sum_le h₀ (self_le_iteratedExp i X) ha
      omega
    · rw [← iteratedExp_add]
      exact iteratedExp_le_iteratedExp (by omega) le_rfl
  have hpp : preimagePoints m s ≤ iteratedExp 6 X :=
    iteratedExp_mul_le h₀ (lin (by omega)) (lin (by omega))
  have hm' : m ≤ iteratedExp 4 X := lin (by omega)
  have hs : s ≤ iteratedExp 4 X := lin (by omega)
  have hA' : A ≤ iteratedExp 4 X := lin (by omega)
  have hT' : T ≤ iteratedExp 20 X := by
    have b : n + dl + 2 * preimagePoints m s + 10 ≤ iteratedExp 10 X :=
      iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ (up 8 (lin (a := n + dl) (by omega)) (by omega))
        (iteratedExp_mul_le h₀ (small_le_iteratedExp hX' (by norm_num) (by norm_num)) hpp))
        (small_le_iteratedExp hX' (by norm_num) (by norm_num))
    rw [hT]
    refine (iteratedExp_mono_right 9 b).trans ?_
    rw [← iteratedExp_add]
    exact iteratedExp_le_iteratedExp (by omega) le_rfl
  have hW' : W ≤ iteratedExp 60 X := by
    rw [hW]
    exact trackingBound_le hX' (by norm_num : 2 ≤ 20) (up _ hm' (by norm_num))
      (up _ hs (by norm_num)) hT' (small_le_iteratedExp hX' le_rfl (by norm_num))
  have hP : preimageBound Φ m s A ≤ iteratedExp 24 X :=
    preimageBound_le hX' (by norm_num : 2 ≤ 4) hm' hs (@hphi) hA'
  have num : ∀ (a : ℕ) {i : ℕ}, a ≤ 2000 → 4 ≤ i → a ≤ iteratedExp i X := fun a {i} ha hi =>
    small_le_iteratedExp hX' ha (by omega)
  have hB₀' : B₀ ≤ iteratedExp 70 X := by
    rw [hB₀]
    have b₀ : 6 * (3 * preimageBound Φ m s A + 3) ≤ iteratedExp 29 X :=
      iteratedExp_mul_le h₀ (num 6 (by norm_num) (by norm_num)) (iteratedExp_sum_le h₀
        (iteratedExp_mul_le h₀ (num 3 (by norm_num) (by norm_num)) hP)
        (num 3 (by norm_num) (by norm_num)))
    have hW₁ := iteratedExp_sum_le h₀ hW' (num 1 (by norm_num) (by norm_num))
    have b₁ := iteratedExp_mul_le h₀ (up 61 b₀ (by norm_num))
      (iteratedExp_sum_le h₀ hW' (num 2 (by norm_num) (by norm_num)))
    have b₂ := iteratedExp_mul_le h₀ hW₁ (up 61 hA' (by norm_num))
    have b₃ := iteratedExp_mul_le h₀ (up 61 hs (by norm_num)) hW₁
    exact up 70 (iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ b₁ b₂)
      (up 64 b₃ (by norm_num))) (num 6 (by norm_num) (by norm_num))) (by norm_num)
  have hE₁ : c₁ + m + s + A + B₀ + 8 ≤ iteratedExp 75 X := by
    have b := iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ (h₁.trans hW')
      (up 60 (iteratedExp_sum_le h₀ (lin (a := m + s) (by omega)) hA') (by norm_num)))
      (num 8 (by norm_num) (by norm_num))
    have := iteratedExp_sum_le h₀ (up 70 b (by norm_num)) hB₀'
    have := up 75 this (by norm_num)
    omega
  have hB₁' : B₁ ≤ iteratedExp 85 X := by
    rw [hB₁]
    exact powBound_le hX' (by norm_num : 2 ≤ 75) hE₁ (@hphi) (p := 8) (q := 4) (by norm_num)
      (by norm_num)
  have hB₂' : B₂ ≤ iteratedExp 115 X := by
    rw [hB₂]
    exact up _ (straightBound_le hX' (by norm_num : 2 ≤ 85) hB₁' (@hphi)) (by norm_num)
  have hE : c₂ + m + n + dl + c₂ + s + A + B₂ + 24 ≤ iteratedExp 120 X := by
    have hc := (h₂.trans h₁).trans hW'
    have b₁ := iteratedExp_sum_le h₀ (iteratedExp_sum_le h₀ hc hc)
      (up 61 (lin (a := m + n + dl + s) (by omega)) (by norm_num))
    have b₂ := iteratedExp_sum_le h₀ (up 115 (iteratedExp_sum_le h₀ b₁ (up 62 hA' (by norm_num)))
      (by norm_num)) hB₂'
    have b₃ := iteratedExp_sum_le h₀ b₂ (num 24 (by norm_num) (by norm_num))
    have := up 120 b₃ (by norm_num)
    omega
  exact up 512 (powBound_le hX' (by norm_num : 2 ≤ 120) hE (@hphi) (p := 16) (q := 16)
    (by norm_num) (by norm_num)) (by norm_num)

end LowDimensionalTopology.Tower

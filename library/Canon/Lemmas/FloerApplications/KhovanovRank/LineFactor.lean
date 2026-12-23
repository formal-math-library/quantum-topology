/-
The factor of a domain of a toroidal grid on one vertical line with transport.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.LineTransport
import Canon.Lemmas.Grid.Juxt
import Mathlib.Tactic.IntervalCases

/-!
# The factor of a domain on a vertical line

Let the vertical line `c` of a grid carry a transport.  A 2-chain has on this line the factor
made of the weights of the steps covered on both sides and the path of its jump
(`Grid.LineTransport.factor`).  For two rectangles that can be juxtaposed the factors multiply to
that of the domain (`Grid.LineTransport.factor_juxt`), and the thin annuli have the weight of a
step or the two full turns.

## Main results

* `Grid.colJump_chain_shift`: a rectangle moves a point by its jump.
* `Grid.LineTransport.factor_juxt`, `Grid.LineTransport.factor_hAnnulus`,
  `Grid.LineTransport.factor_vAnnulus_self`.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- Visits of translated places. -/
theorem visits_map_add (p : Fin n) (s : Finset ℤ) (k : ℤ) (j : Fin n) :
    visits p (s.map (addRightEmbedding k)) j = visits (shift k p) s j := by
  rw [visits, visits, filter_map, card_map]
  congr 1
  refine filter_congr fun i _ => ?_
  simp [Function.comp, shift_shift, add_comm]

/-- The signed visits of the straight path from the place `a` to the place `b`. -/
def crossings (p : Fin n) (a b : ℤ) (j : Fin n) : ℤ :=
  (visits p (Ico a b) j : ℤ) - visits p (Ico b a) j

/-- Signed visits of a translated path. -/
theorem crossings_add (p : Fin n) (a b k : ℤ) (j : Fin n) :
    crossings p (a + k) (b + k) j = crossings (shift k p) a b j := by
  simp only [crossings, ← visits_map_add, map_add_right_Ico]

/-- The number of steps from `b` up to `t`. -/
def arcLength (b t : Fin n) : ℕ :=
  if b ≤ t then t.val - b.val else t.val + n - b.val

/-- The arc from `b` to `t` ends at `t`. -/
theorem shift_arcLength (b t : Fin n) : shift (arcLength b t : ℤ) b = t := by
  have hb := b.isLt
  have ht := t.isLt
  have h : arcLength b t < n := by
    unfold arcLength
    split_ifs with h' <;> simp only [Fin.le_def] at h' <;> omega
  apply Fin.ext
  rw [val_shift_of_lt b h]
  unfold arcLength at h ⊢
  split_ifs with h' h'' <;> simp only [Fin.le_def] at * <;> omega

/-- An arc has fewer than `n` steps. -/
theorem arcLength_lt (b t : Fin n) : arcLength b t < n := by
  have hb := b.isLt
  have ht := t.isLt
  unfold arcLength
  split_ifs with h' <;> simp only [Fin.le_def] at h' <;> omega

/-- The indicator of an arc counts the visits of its steps. -/
theorem arcInd_eq_visits (b t j : Fin n) :
    arcInd b t j = visits b (Ico (0 : ℤ) (arcLength b t)) j := by
  have hb := b.isLt
  have ht := t.isLt
  have hj := j.isLt
  have hlen := arcLength_lt b t
  have hle := visits_le_one b (a := 0) (s := Ico (0 : ℤ) (arcLength b t))
    (Ico_subset_Ico le_rfl (by omega)) j
  have hmem : InArc b t j ↔ ∃ i : ℕ, i < arcLength b t ∧ shift (i : ℤ) b = j := by
    constructor
    · intro h
      refine ⟨arcLength b j, ?_, shift_arcLength b j⟩
      simp only [InArc, arcLength, Fin.le_def, Fin.lt_def] at h ⊢
      split_ifs <;> omega
    · rintro ⟨i, hi, rfl⟩
      have hv := val_shift_of_lt b (show i < n by omega)
      simp only [InArc, arcLength, Fin.le_def, Fin.lt_def] at hi ⊢
      split_ifs at hi hv <;> omega
  unfold arcInd
  split_ifs with h
  · obtain ⟨i, hi, hij⟩ := hmem.1 h
    have : 0 < visits b (Ico (0 : ℤ) (arcLength b t)) j :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hij⟩⟩
    omega
  · have : visits b (Ico (0 : ℤ) (arcLength b t)) j = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun i hi he => h (hmem.2
        ⟨i.toNat, by rw [mem_Ico] at hi; omega,
          by rwa [Int.toNat_of_nonneg (mem_Ico.1 hi).1]⟩))
    omega

/-- A rectangle meets a line in a straight path from the point of its initial state. -/
theorem EmptyRectB.exists_crossings (r : EmptyRectB n) (c : Fin n) :
    ∃ k : ℤ, -(n : ℤ) ≤ k ∧ k ≤ n ∧ r.tgt c = shift k (r.src c) ∧ ∀ j,
      r.rect.chain (c, j) - r.rect.chain ((finRotate n).symm c, j) =
        crossings (r.src c) 0 k j := by
  set l := r.rect.left
  set q := r.rect.right
  set b := r.rect.bottom
  set t := r.rect.top
  have hlt := arcLength_lt b t
  have hne : l ≠ q := r.rect.left_ne_right
  have hD : ∀ j, r.rect.chain (c, j) - r.rect.chain ((finRotate n).symm c, j) =
      ((if c = l then 1 else 0) - (if c = q then 1 else 0)) * arcInd b t j := fun j => by
    have hch : ∀ i, r.rect.chain (i, j) = arcInd l q i * arcInd b t j := fun i => by
      simp only [RectB.chain, arcInd, l, q, b, t]
      split_ifs <;> simp_all
    rw [hch, hch, ← sub_mul, arcInd_sub_symm]
  by_cases hl : c = l
  · refine ⟨arcLength b t, by omega, by omega, ?_, fun j => ?_⟩
    · rw [hl, r.src_left, r.tgt_left, shift_arcLength]
    · rw [hD, if_pos hl, if_neg (fun e => hne (hl.symm.trans e)), sub_zero, one_mul,
        arcInd_eq_visits, hl, r.src_left, crossings,
        show Ico ((arcLength b t : ℕ) : ℤ) 0 = ∅ from Ico_eq_empty (by omega)]
      simp [visits, b]
  by_cases hq : c = q
  · have hbase : shift (-(arcLength b t : ℤ)) t = b := by
      have h := congrArg (shift (-(arcLength b t : ℤ))) (shift_arcLength b t)
      rw [shift_shift, add_neg_cancel, shift_zero] at h
      exact h.symm
    refine ⟨-(arcLength b t : ℤ), by omega, by omega, ?_, fun j => ?_⟩
    · rw [hq, r.src_right, r.tgt_right, hbase]
    · have h := crossings_add t 0 (arcLength b t : ℤ) (-(arcLength b t : ℤ)) j
      rw [hbase, zero_add, add_neg_cancel] at h
      rw [hD, if_neg hl, if_pos hq, zero_sub, neg_one_mul, arcInd_eq_visits, hq, r.src_right]
      simp only [crossings] at h ⊢
      rw [show Ico ((arcLength b t : ℕ) : ℤ) 0 = ∅ from Ico_eq_empty (by omega),
        show visits b ∅ j = 0 from card_eq_zero.2 (filter_empty _)] at h
      change -(_ : ℤ) = (visits t _ j : ℤ) - visits t _ j
      omega
  · refine ⟨0, by omega, by omega, ?_, fun j => ?_⟩
    · rw [shift_zero, r.agree c hl hq]
    · rw [hD, if_neg hl, if_neg hq]
      simp [crossings]

/-- A rectangle moves the point on a line by its jump, which bounds its path. -/
theorem EmptyRectB.colJump_chain_spec (r : EmptyRectB n) (c : Fin n) :
    -(n : ℤ) ≤ colJump r.rect.chain c ∧ colJump r.rect.chain c ≤ n ∧
      r.tgt c = shift (colJump r.rect.chain c) (r.src c) ∧ ∀ j,
      r.rect.chain (c, j) - r.rect.chain ((finRotate n).symm c, j) =
        crossings (r.src c) 0 (colJump r.rect.chain c) j := by
  obtain ⟨k, hk, hk', ht, hD⟩ := r.exists_crossings c
  have e : colJump r.rect.chain c = k := by
    simp only [colJump, hD, crossings, sum_sub_distrib, ← Nat.cast_sum, sum_visits, Int.card_Ico]
    omega
  rw [e]
  exact ⟨hk, hk', ht, hD⟩

/-- A rectangle moves the point on a line by its jump. -/
theorem colJump_chain_shift (r : EmptyRectB n) (c : Fin n) :
    r.tgt c = shift (colJump r.rect.chain c) (r.src c) :=
  (r.colJump_chain_spec c).2.2.1

namespace LineTransport

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (L : LineTransport n R A)

/-- The factor of a 2-chain on the line `c`: the weights of the steps covered on both sides, and
the path of its jump from the position `p`. -/
def factor (C : Fin n × Fin n → ℤ) (p c : Fin n) : A :=
  (∏ j, L.weight j ^ (min (C (c, j)) (C ((finRotate n).symm c, j))).toNat) •
    L.path p 0 (colJump C c)

/-- **Factors multiply to that of the domain.** -/
theorem factor_juxt {r₁ r₂ : EmptyRectB n} (h : r₂.src = r₁.tgt) (c : Fin n) :
    L.factor r₁.rect.chain (r₁.src c) c * L.factor r₂.rect.chain (r₂.src c) c =
      L.factor (juxt r₁ r₂) (r₁.src c) c := by
  obtain ⟨hk₁, hk₁', ht₁, hD₁⟩ := r₁.colJump_chain_spec c
  obtain ⟨hk₂, hk₂', -, hD₂⟩ := r₂.colJump_chain_spec c
  set k₁ := colJump r₁.rect.chain c
  set k₂ := colJump r₂.rect.chain c
  set p := r₁.src c
  have hp : r₂.src c = shift k₁ p := by rw [h, ht₁]
  rw [hp] at hD₂
  simp only [← crossings_add p 0 k₂ k₁, zero_add] at hD₂
  rw [factor, factor, factor, hp, smul_mul_smul_comm, ← L.path_add p 0 k₂ k₁, zero_add,
    path_mul_path, smul_smul, juxt, colJump_add, add_comm k₂ k₁, prod_comp_shift,
    ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  have e₁ := hD₁ j
  have e₂ := hD₂ j
  rw [add_comm k₂ k₁] at e₂
  simp only [crossings] at e₁ e₂
  simp only [Pi.add_apply]
  have hb : ∀ (r : EmptyRectB n) (q : Fin n × Fin n),
      r.rect.chain q = 0 ∨ r.rect.chain q = 1 := fun r q => by
    unfold RectB.chain
    split_ifs <;> simp
  have b₁ := hb r₁ (c, j)
  have b₁' := hb r₁ ((finRotate n).symm c, j)
  have b₂ := hb r₂ (c, j)
  have b₂' := hb r₂ ((finRotate n).symm c, j)
  have hempty : ∀ a b : ℤ, b ≤ a → visits p (Ico a b) j = 0 := fun a b hab => by
    rw [Ico_eq_empty (by omega)]
    exact card_eq_zero.2 (filter_empty _)
  rcases le_or_gt 0 k₁ with hs₁ | hs₁ <;> rcases le_or_gt 0 k₂ with hs₂ | hs₂
  · rw [hempty k₁ 0 hs₁] at e₁
    rw [hempty (k₁ + k₂) k₁ (by omega)] at e₂
    have : cancelled 0 k₁ (k₁ + k₂) = ∅ := by
      rw [cancelled, Ico_eq_empty (by omega), Ico_eq_empty (by omega), empty_union]
    rw [this, show visits p ∅ j = 0 from card_eq_zero.2 (filter_empty _)]
    omega
  · rw [hempty k₁ 0 hs₁] at e₁
    rw [hempty k₁ (k₁ + k₂) (by omega)] at e₂
    have hs : Ico 0 k₁ ⊆ Ico (min 0 (k₁ + k₂)) (min 0 (k₁ + k₂) + n) :=
      Ico_subset_Ico (by omega) (by omega)
    have ht : Ico (k₁ + k₂) k₁ ⊆ Ico (min 0 (k₁ + k₂)) (min 0 (k₁ + k₂) + n) :=
      Ico_subset_Ico (by omega) (by omega)
    have : cancelled 0 k₁ (k₁ + k₂) = Ico 0 k₁ ∩ Ico (k₁ + k₂) k₁ := by
      ext i
      simp only [cancelled, mem_union, mem_inter, mem_Ico]
      omega
    rw [this, visits_inter p hs ht]
    have l₁ := visits_le_one p hs j
    have l₂ := visits_le_one p ht j
    interval_cases h₁ : visits p (Ico 0 k₁) j <;>
      interval_cases h₂ : visits p (Ico (k₁ + k₂) k₁) j <;> omega
  · rw [hempty 0 k₁ hs₁.le] at e₁
    rw [hempty (k₁ + k₂) k₁ (by omega)] at e₂
    have hs : Ico k₁ 0 ⊆ Ico k₁ (k₁ + n) := Ico_subset_Ico le_rfl (by omega)
    have ht : Ico k₁ (k₁ + k₂) ⊆ Ico k₁ (k₁ + n) := Ico_subset_Ico le_rfl (by omega)
    have : cancelled 0 k₁ (k₁ + k₂) = Ico k₁ 0 ∩ Ico k₁ (k₁ + k₂) := by
      ext i
      simp only [cancelled, mem_union, mem_inter, mem_Ico]
      omega
    rw [this, visits_inter p hs ht]
    have l₁ := visits_le_one p hs j
    have l₂ := visits_le_one p ht j
    interval_cases h₁ : visits p (Ico k₁ 0) j <;>
      interval_cases h₂ : visits p (Ico k₁ (k₁ + k₂)) j <;> omega
  · rw [hempty 0 k₁ hs₁.le] at e₁
    rw [hempty k₁ (k₁ + k₂) (by omega)] at e₂
    have : cancelled 0 k₁ (k₁ + k₂) = ∅ := by
      rw [cancelled, Ico_eq_empty (by omega), Ico_eq_empty (by omega), empty_union]
    rw [this, show visits p ∅ j = 0 from card_eq_zero.2 (filter_empty _)]
    omega

/-- The factor of a row is the weight of its step. -/
theorem factor_hAnnulus (hn : 2 ≤ n) (i p c : Fin n) :
    L.factor (hAnnulus i (finRotate n i)) p c = L.weight i • 1 := by
  rw [factor, colJump_hAnnulus, path_self, prod_eq_single i (fun j _ hj => by
    rw [hAnnulus_finRotate_apply hn, hAnnulus_finRotate_apply hn, if_neg hj, min_self,
      Int.toNat_zero, pow_zero]) fun h => absurd (mem_univ i) h]
  rw [hAnnulus_finRotate_apply hn, hAnnulus_finRotate_apply hn, if_pos rfl, min_self,
    Int.toNat_one, pow_one]

/-- No step of a column is covered on both sides. -/
theorem prod_weight_vAnnulus (hn : 2 ≤ n) (i c : Fin n) :
    ∏ j, L.weight j ^ (min (vAnnulus i (finRotate n i) (c, j))
      (vAnnulus i (finRotate n i) ((finRotate n).symm c, j))).toNat = 1 := by
  refine prod_eq_one fun j _ => ?_
  rw [vAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hn]
  by_cases hc : c = i
  · subst hc
    have : (finRotate n).symm c ≠ c := fun e =>
      finRotate_ne_self hn (a := c) (by conv_lhs => rw [← e]; rw [Equiv.apply_symm_apply])
    rw [if_pos rfl, if_neg this]
    simp
  · rw [if_neg hc]
    split_ifs <;> simp

/-- The jump of a column. -/
theorem colJump_vAnnulus_finRotate (hn : 2 ≤ n) (i c : Fin n) :
    colJump (vAnnulus i (finRotate n i)) c =
      (if c = i then (n : ℤ) else 0) - (if c = finRotate n i then (n : ℤ) else 0) := by
  simp only [colJump, vAnnulus_finRotate_apply hn, Equiv.symm_apply_eq, sum_sub_distrib]
  split_ifs <;> simp_all

/-- The factor of a column on its left line is the full turn up. -/
theorem factor_vAnnulus_self (hn : 2 ≤ n) (i p : Fin n) :
    L.factor (vAnnulus i (finRotate n i)) p i = L.path p 0 n := by
  rw [factor, L.prod_weight_vAnnulus hn, one_smul, colJump_vAnnulus_finRotate hn, if_pos rfl,
    if_neg (finRotate_ne_self hn).symm, sub_zero]

/-- The factor of a column on its right line is the full turn down. -/
theorem factor_vAnnulus_next (hn : 2 ≤ n) (i p : Fin n) :
    L.factor (vAnnulus i (finRotate n i)) p (finRotate n i) = L.path p n 0 := by
  rw [factor, L.prod_weight_vAnnulus hn, one_smul, colJump_vAnnulus_finRotate hn, if_pos rfl,
    if_neg (finRotate_ne_self hn), zero_sub]
  conv_rhs => rw [show L.path p (n : ℤ) 0 = L.path p (0 + (n : ℤ)) (-(n : ℤ) + n) by
    rw [zero_add, neg_add_cancel], L.path_add, shift_natCast]

/-- The factor of a column on the other lines. -/
theorem factor_vAnnulus_of_ne (hn : 2 ≤ n) {i c : Fin n} (h : c ≠ i) (h' : c ≠ finRotate n i)
    (p : Fin n) : L.factor (vAnnulus i (finRotate n i)) p c = 1 := by
  rw [factor, L.prod_weight_vAnnulus hn, one_smul, colJump_vAnnulus_finRotate hn, if_neg h,
    if_neg h', sub_zero, path_self]

/-- A family carried along by the steps is carried along by a rectangle. -/
theorem intertwine_factor {G : Fin n → A}
    (hup : ∀ j, G j * L.up j = L.up j * G (shift 1 j))
    (hdown : ∀ j, G (shift 1 j) * L.down j = L.down j * G j) (r : EmptyRectB n) (c : Fin n) :
    G (r.src c) * L.factor r.rect.chain (r.src c) c =
      L.factor r.rect.chain (r.src c) c * G (r.tgt c) := by
  have h := L.intertwine_path (r.src c) hup hdown 0 (colJump r.rect.chain c)
  rw [shift_zero, ← colJump_chain_shift r c] at h
  rw [factor, mul_smul_comm, h, smul_mul_assoc]

end LineTransport

end Grid

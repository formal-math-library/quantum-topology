/-
The weights of the labels in one block, class by class.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.ArcWeights

/-!
# The weights of a block of labels

The labels `j : ℕ` fall into the blocks `[s q, (s + 1) q)` and into the classes modulo `p`.  Let
`P` vanish below `p` and grow by `j / q` from `j` to `j + p`.  Then the sum of `4 P j + 2 s - 1`
over the labels of a class in the block `s` is the weight `arcWeight` of that class, so for
`q = m p + r` the total over the classes below `r`, scaled by `m (p - r)`, is at most the total
over the other classes scaled by `(m + 1) r`, and less unless `p ∣ s`.

## Main results

* `FarFloer.Cosmetic.sum_blockWeight_class`: the weight of a class.
* `FarFloer.Cosmetic.blockWeight_le_and_lt`: the inequality, strict unless `p ∣ s`.
-/

open Finset

namespace FarFloer.Cosmetic

/-- The number of labels of the class `ρ` below `x`. -/
def classCount (p x ρ : ℕ) : ℕ :=
  (x + (p - 1 - ρ)) / p

variable {p q : ℕ}

/-- The labels of the class `ρ` below `x` are the first `classCount p x ρ` of them. -/
theorem lt_classCount_iff {ρ : ℕ} (hρ : ρ < p) (x k : ℕ) :
    k < classCount p x ρ ↔ ρ + p * k < x := by
  rw [classCount, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul, mul_comm k]
  omega

/-- The count grows with the bound. -/
theorem classCount_mono (ρ : ℕ) {x y : ℕ} (h : x ≤ y) : classCount p x ρ ≤ classCount p y ρ :=
  Nat.div_le_div_right (by omega)

/-- No label lies below zero. -/
theorem classCount_zero {ρ : ℕ} (hρ : ρ < p) : classCount p 0 ρ = 0 := by
  rw [classCount, Nat.div_eq_of_lt (by omega)]

/-- A block has `m` labels in a class, and one more on the arc of the block. -/
theorem classCount_block {ρ : ℕ} (hρ : ρ < p) (t : ℕ) :
    (classCount p ((t + 1) * q) ρ : ℤ) =
      classCount p (t * q) ρ + ((q / p : ℕ) + arc p (q % p : ℕ) t ρ) := by
  have hp : (p : ℤ) ≠ 0 := by omega
  have hcast : ∀ x : ℕ, (classCount p x ρ : ℤ) = ((x : ℤ) - 1 - ρ) / p + 1 := by
    intro x
    rw [classCount, Int.natCast_div]
    push_cast [show ρ ≤ p - 1 by omega, show 1 ≤ p by omega]
    rw [show (x : ℤ) + (p - 1 - ρ) = (x : ℤ) - 1 - ρ + 1 * p by ring,
      Int.add_mul_ediv_right _ _ hp]
  have hq : (q : ℤ) = (q / p : ℕ) * p + (q % p : ℕ) := by
    exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod q p).symm :
      q = q / p * p + q % p)
  rw [hcast, hcast]
  generalize q / p = m at *
  generalize q % p = r at *
  push_cast [arc]
  rw [hq, show ((t : ℤ) + 1) * ((m : ℤ) * p + r) - 1 - ρ =
      ((t : ℤ) + 1) * r - 1 - ρ + ((t : ℤ) + 1) * m * p by ring,
    show (t : ℤ) * ((m : ℤ) * p + r) - 1 - ρ = (t : ℤ) * r - 1 - ρ + (t : ℤ) * m * p by ring,
    Int.add_mul_ediv_right _ _ hp, Int.add_mul_ediv_right _ _ hp]
  ring

variable {P : ℕ → ℤ}

/-- **The weight of a class in a block.** -/
theorem sum_blockWeight_class (hP₀ : ∀ j < p, P j = 0)
    (hP : ∀ j, P (j + p) = P j + (j / q : ℕ)) {ρ : ℕ} (hρ : ρ < p) (s : ℕ) :
    ∑ j ∈ (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p = ρ), (4 * P j + (2 * s - 1)) =
      arcWeight p (q % p : ℕ) (q / p : ℕ) s ρ := by
  have hstep : ∀ k, P (ρ + p * k) = ∑ i ∈ range k, (((ρ + p * i) / q : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => simpa using hP₀ ρ hρ
    | succ k ih => rw [mul_add, mul_one, ← add_assoc, hP, ih, sum_range_succ]
  have hdiv : ∀ t k, classCount p (t * q) ρ ≤ k → k < classCount p ((t + 1) * q) ρ →
      (ρ + p * k) / q = t := by
    intro t k hlo hhi
    rw [lt_classCount_iff hρ] at hhi
    have hlo' : ¬ ρ + p * k < t * q := fun h => absurd ((lt_classCount_iff hρ _ _).2 h) (by omega)
    exact Nat.div_eq_of_lt_le (by omega) hhi
  -- the value at the first label of the class in the block `t`
  have hfirst : ∀ t : ℕ, P (ρ + p * classCount p (t * q) ρ) =
      ∑ u ∈ range t, (u : ℤ) * ((q / p : ℕ) + arc p (q % p : ℕ) u ρ) := by
    intro t
    induction t with
    | zero => simp [classCount_zero hρ, hP₀ ρ hρ]
    | succ t ih =>
      have hle := classCount_mono (p := p) ρ (show t * q ≤ (t + 1) * q by rw [Nat.succ_mul]; omega)
      have hc := classCount_block (q := q) hρ t
      have hblock : ∑ k ∈ Ico (classCount p (t * q) ρ) (classCount p ((t + 1) * q) ρ),
          (((ρ + p * k) / q : ℕ) : ℤ) =
          ((classCount p ((t + 1) * q) ρ : ℤ) - classCount p (t * q) ρ) * t := by
        rw [sum_congr rfl fun k hk => by rw [hdiv t k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2],
          sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hle]
      rw [hstep, ← sum_range_add_sum_Ico _ hle, ← hstep, ih, sum_range_succ, hblock]
      linear_combination (t : ℤ) * hc
  have hle := classCount_mono (p := p) ρ (show s * q ≤ (s + 1) * q by rw [Nat.succ_mul]; omega)
  have himage : (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p = ρ) =
      (Ico (classCount p (s * q) ρ) (classCount p ((s + 1) * q) ρ)).image
        (fun k => ρ + p * k) := by
    ext j
    simp only [mem_filter, mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hj⟩
      have hj' : ρ + p * (j / p) = j := by rw [← hj, Nat.mod_add_div]
      refine ⟨j / p, ⟨?_, (lt_classCount_iff hρ _ _).2 (hj'.symm ▸ hhi)⟩, hj'⟩
      refine not_lt.1 fun h => ?_
      rw [lt_classCount_iff hρ, hj'] at h
      omega
    · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
      rw [lt_classCount_iff hρ] at hhi
      refine ⟨⟨not_lt.1 fun h => absurd ((lt_classCount_iff hρ _ _).2 h) (by omega), hhi⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  have hlin : ∀ i : ℕ, classCount p (s * q) ρ + i ≤ classCount p ((s + 1) * q) ρ →
      P (ρ + p * (classCount p (s * q) ρ + i)) =
        P (ρ + p * classCount p (s * q) ρ) + i * s := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, mul_add, mul_one, ← add_assoc, hP, ih (by omega),
        hdiv s _ (by omega) (by omega)]
      push_cast
      ring
  rw [himage, sum_image fun a _ b _ h => by
    have : p * a = p * b := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left (by omega) this]
  rw [sum_Ico_eq_sum_range, sum_congr rfl fun i hi => by
    rw [hlin i (by simp at hi; omega)]]
  have hc := classCount_block (q := q) hρ s
  have hgauss : ∀ N : ℕ, ∑ i ∈ range N, (4 * (P (ρ + p * classCount p (s * q) ρ) + i * s) +
      (2 * s - 1)) = N * (4 * P (ρ + p * classCount p (s * q) ρ) + (2 * s - 1)) +
        2 * s * N * (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [hgauss, Nat.cast_sub hle, hc, hfirst]
  simp only [arcWeight]
  ring

/-- The weights of the classes in a set, as the sum of `arcWeight`. -/
theorem sum_blockWeight_classes (hP₀ : ∀ j < p, P j = 0)
    (hP : ∀ j, P (j + p) = P j + (j / q : ℕ)) (s : ℕ) {S : Finset ℕ}
    (hS : ∀ ρ ∈ S, ρ < p) :
    ∑ j ∈ (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p ∈ S), (4 * P j + (2 * s - 1)) =
      ∑ ρ ∈ S, arcWeight p (q % p : ℕ) (q / p : ℕ) s ρ := by
  rw [← sum_fiberwise_of_maps_to (g := (· % p)) (t := S) fun j hj => (mem_filter.1 hj).2]
  refine sum_congr rfl fun ρ hρ => ?_
  rw [filter_filter, ← sum_blockWeight_class hP₀ hP (hS ρ hρ) s]
  exact sum_congr (filter_congr fun j _ => ⟨fun h => h.2, fun h => ⟨h ▸ hρ, h⟩⟩) fun _ _ => rfl

variable (hp : 1 < p) (hpq : p < q) (hco : Nat.Coprime p q) (hP₀ : ∀ j < p, P j = 0)
  (hP : ∀ j, P (j + p) = P j + (j / q : ℕ)) {s : ℕ} (hs : 0 < s)

include hp hpq hco hP₀ hP hs

/-- The inequality between the two sides, with its case of strictness. -/
theorem blockWeight_le_and_lt :
    ((q / p : ℕ) * ((p : ℤ) - (q % p : ℕ)) *
        ∑ j ∈ (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p < q % p),
          (4 * P j + (2 * s - 1)) ≤
      ((q / p : ℕ) + 1) * ((q % p : ℕ) : ℤ) *
        ∑ j ∈ (Ico (s * q) ((s + 1) * q)).filter (fun j => q % p ≤ j % p),
          (4 * P j + (2 * s - 1))) ∧
    (¬ p ∣ s →
      (q / p : ℕ) * ((p : ℤ) - (q % p : ℕ)) *
        ∑ j ∈ (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p < q % p),
          (4 * P j + (2 * s - 1)) <
      ((q / p : ℕ) + 1) * ((q % p : ℕ) : ℤ) *
        ∑ j ∈ (Ico (s * q) ((s + 1) * q)).filter (fun j => q % p ≤ j % p),
          (4 * P j + (2 * s - 1))) := by
  have hr : 0 < q % p := Nat.pos_of_ne_zero fun h => by
    have := Nat.eq_one_of_dvd_coprimes hco dvd_rfl (Nat.dvd_of_mod_eq_zero h)
    omega
  have hrp : q % p < p := Nat.mod_lt _ (by omega)
  have e₁ := sum_blockWeight_classes hP₀ hP s (S := range (q % p))
    fun ρ h => (mem_range.1 h).trans hrp
  have e₂ := sum_blockWeight_classes hP₀ hP s (S := Ico (q % p) p) fun ρ h => (mem_Ico.1 h).2
  have f₁ : (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p ∈ range (q % p)) =
      (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p < q % p) :=
    filter_congr fun j _ => mem_range
  have f₂ : (Ico (s * q) ((s + 1) * q)).filter (fun j => j % p ∈ Ico (q % p) p) =
      (Ico (s * q) ((s + 1) * q)).filter (fun j => q % p ≤ j % p) :=
    filter_congr fun j _ => mem_Ico.trans (and_iff_left (Nat.mod_lt _ (by omega)))
  rw [f₁] at e₁
  rw [f₂] at e₂
  rw [e₁, e₂]
  have hm : (1 : ℤ) ≤ (q / p : ℕ) := by exact_mod_cast Nat.div_pos hpq.le (by omega)
  have hr' : (0 : ℤ) < (q % p : ℕ) := by exact_mod_cast hr
  have hrp' : ((q % p : ℕ) : ℤ) < p := by exact_mod_cast hrp
  refine ⟨?_, fun hps => ?_⟩
  · have h := arcWeight_le hr' hrp' hm hs
    rwa [Int.toNat_natCast, Int.toNat_natCast] at h
  · have hdvd : ¬ (p : ℤ) ∣ (s : ℤ) * (q % p : ℕ) := fun h => hps <| by
      have h' : p ∣ s * (q % p) := by exact_mod_cast h
      exact (Nat.Coprime.dvd_mul_right
        (Nat.Coprime.symm ((Nat.gcd_rec p q).symm.trans hco))).1 h'
    have h := arcWeight_lt hr' hrp' hm hs hdvd
    rwa [Int.toNat_natCast, Int.toNat_natCast] at h

end FarFloer.Cosmetic

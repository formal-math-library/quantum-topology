/-
The contribution of the ends at one orbit to the index.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WritheArithmetic

/-!
# The ends at one orbit in the index inequality

The ends of a current at one orbit, some of them of components with multiplicities, and the cylinder
over the orbit contribute indices of covers, winding numbers and intersections of pushed ends to the
index.  The sum of these contributions is not negative, and if it is zero the winding numbers are
determined up to their distribution among the ends.

## Main definitions

* `EmbeddedContact.Ends.endTerm`: what the ends of one sign contribute.

## Main results

* `EmbeddedContact.Ends.le_endTerm`: the estimate.
* `EmbeddedContact.Ends.eq_of_endTerm_le`: the case of equality.
* `EmbeddedContact.Ends.sum_endTerm`: all ends.
-/

open Finset

namespace EmbeddedContact.Ends

variable {ι : Type*} {a d : ι → ℕ} {w : ι → ℤ} {θ : ℝ} {n : ℕ → ℤ} {t : ℕ} {s : Finset ι}

/-- The ends of one sign at an orbit, without the cylinder over it. -/
theorem sum_max_le [Fintype ι] (ha : ∀ i, 0 < a i) (hw : ∀ i, w i ≤ ⌊a i * θ⌋) :
    ∑ i, ∑ j, max (a j * w i) (a i * w j) - ∑ i, w i + ∑ i, (⌊a i * θ⌋ + ⌈a i * θ⌉) ≤
      ∑ k ∈ Finset.Icc 1 (∑ i, a i), (⌊k * θ⌋ + ⌈k * θ⌉) := by
  classical
  have h1 := sum_max_floor_le a ha θ
  have h2 : ∑ i, ∑ j, max (a j * w i) (a i * w j) - ∑ i, w i =
      ∑ i, ((a i : ℤ) - 1) * w i + ∑ i, ∑ j with j ≠ i, max (a j * w i) (a i * w j) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase univ _ (mem_univ i), max_self, filter_ne']
    ring
  have h3 : ∑ i, ((a i : ℤ) - 1) * w i ≤ ∑ i, ((a i : ℤ) - 1) * ⌊a i * θ⌋ :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (by have := ha i; lia)
  have h4 : ∑ i, ∑ j with j ≠ i, max (a j * w i) (a i * w j) ≤
      ∑ i, ∑ j with j ≠ i, max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => max_le_max
      (mul_le_mul_of_nonneg_left (hw i) (by positivity))
      (mul_le_mul_of_nonneg_left (hw j) (by positivity))
  linarith

/-- What the ends of one sign at an orbit contribute to the index.  The end `i` in `s` is at the
cover of degree `a i` and has the winding number `w i` and the multiplicity `d i`; the cover of
degree `k` has the index `n k`, or `-n k` if the ends are negative; the cylinder over the orbit has
the multiplicity `t`. -/
def endTerm (a d : ι → ℕ) (w : ι → ℤ) (n : ℕ → ℤ) (t : ℕ) (s : Finset ι) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (∑ i ∈ s, d i * a i), n k - ∑ i ∈ s, d i * n (a i) -
    (∑ i ∈ s, ∑ j ∈ s, (d i * d j : ℤ) * max (a j * w i) (a i * w j) - ∑ i ∈ s, d i * w i) +
      ∑ k ∈ Finset.Icc 1 t, (n (∑ i ∈ s, d i * a i + k) - 2 * ∑ i ∈ s, d i * w i)

section Estimate

variable (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i) (hw : ∀ i ∈ s, w i ≤ ⌊a i * θ⌋)
  (hn : ∀ k ∈ Finset.Icc 1 (∑ i ∈ s, d i * a i + t), n k = ⌊k * θ⌋ + ⌈k * θ⌉)
include ha hd hw hn

/-- The ends of one sign at an orbit, with multiplicities. -/
theorem sum_mul_max_le : ∑ i ∈ s, ∑ j ∈ s, (d i * d j : ℤ) * max (a j * w i) (a i * w j) -
    ∑ i ∈ s, d i * w i ≤ ∑ k ∈ Finset.Icc 1 (∑ i ∈ s, d i * a i), n k - ∑ i ∈ s, d i * n (a i) := by
  have h1 := sum_max_le (ι := Σ i : s, Fin (d i)) (a := fun p => a p.1) (w := fun p => w p.1)
    (θ := θ) (fun p => ha p.1 p.1.2) fun p => hw p.1 p.1.2
  have e1 (f : ι → ℤ) : ∑ i : s, f i = ∑ i ∈ s, f i := sum_coe_sort s f
  have e2 (f : ι → ι → ℤ) : ∑ i : s, ∑ j : s, f i j = ∑ i ∈ s, ∑ j ∈ s, f i j :=
    (e1 fun i => ∑ j : s, f i j).trans (sum_congr rfl fun i _ => e1 (f i))
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul, mul_sum, ← mul_assoc] at h1
  rw [e2 fun i j => (d i * d j : ℤ) * max (a j * w i) (a i * w j), e1 fun i => d i * w i,
    e1 fun i => d i * (⌊a i * θ⌋ + ⌈a i * θ⌉), sum_coe_sort s fun i => d i * a i] at h1
  have h2 : ∀ i ∈ s, a i ≤ ∑ i ∈ s, d i * a i := fun i hi =>
    (Nat.le_mul_of_pos_left _ (hd i hi)).trans
      (single_le_sum (f := fun i => d i * a i) (fun _ _ => Nat.zero_le _) hi)
  have h3 : ∑ i ∈ s, (d i : ℤ) * n (a i) = ∑ i ∈ s, (d i : ℤ) * (⌊a i * θ⌋ + ⌈a i * θ⌉) :=
    sum_congr rfl fun i hi => by
      rw [hn (a i) (Finset.mem_Icc.2 ⟨ha i hi, (h2 i hi).trans (Nat.le_add_right _ _)⟩)]
  rw [sum_congr rfl fun k hk => hn k (Finset.Icc_subset_Icc_right (Nat.le_add_right _ _) hk), h3]
  exact le_sub_iff_add_le.2 h1

omit ha hd in
/-- The indices of the covers and the winding numbers. -/
theorem add_sum_mul_le {k : ℕ} (hk : k ∈ Finset.Icc 1 t) :
    n k + 2 * ∑ i ∈ s, d i * w i ≤ n (∑ i ∈ s, d i * a i + k) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  set A := ∑ i ∈ s, d i * a i
  set f : ℤ := ∑ i ∈ s, d i * w i
  have hf : (f : ℝ) ≤ A * θ := by
    simp only [f, A, Int.cast_sum, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun i hi => ?_
    push_cast
    rw [mul_assoc]
    gcongr
    exact Int.le_floor.1 (hw i hi)
  rw [hn k (Finset.mem_Icc.2 ⟨hk1, by lia⟩), hn (A + k) (Finset.mem_Icc.2 ⟨by lia, by lia⟩)]
  have h3 : ⌊k * θ⌋ + f ≤ ⌊(A + k : ℕ) * θ⌋ := by
    rw [← Int.floor_add_intCast]
    refine Int.floor_le_floor ?_
    push_cast
    linarith
  have h4 : ⌈k * θ⌉ + f ≤ ⌈(A + k : ℕ) * θ⌉ := by
    rw [← Int.ceil_add_intCast]
    refine Int.ceil_le_ceil ?_
    push_cast
    linarith
  linarith

/-- **The ends of one sign** at an orbit with the rotation number `θ` contribute at least as much as
the cylinder over the orbit alone. -/
theorem le_endTerm : ∑ k ∈ Finset.Icc 1 t, n k ≤ endTerm a d w n t s := by
  have h1 := sum_mul_max_le ha hd hw hn
  have h2 := sum_le_sum fun k hk => le_sub_iff_add_le.2 (add_sum_mul_le hw hn hk)
  rw [endTerm]
  exact le_add_of_nonneg_of_le (sub_nonneg.2 h1) h2

/-- **The case of equality.** -/
theorem eq_of_endTerm_le (h : endTerm a d w n t s ≤ ∑ k ∈ Finset.Icc 1 t, n k) :
    ∑ i ∈ s, ∑ j ∈ s, (d i * d j : ℤ) * max (a j * w i) (a i * w j) - ∑ i ∈ s, d i * w i =
        ∑ k ∈ Finset.Icc 1 (∑ i ∈ s, d i * a i), n k - ∑ i ∈ s, d i * n (a i) ∧
      ∀ k ∈ Finset.Icc 1 t, n k + 2 * ∑ i ∈ s, d i * w i = n (∑ i ∈ s, d i * a i + k) := by
  have h1 := sum_mul_max_le ha hd hw hn
  have h2 : ∀ k ∈ Finset.Icc 1 t, n k ≤ n (∑ i ∈ s, d i * a i + k) - 2 * ∑ i ∈ s, d i * w i :=
    fun k hk => le_sub_iff_add_le.2 (add_sum_mul_le hw hn hk)
  have h3 := sum_le_sum h2
  rw [endTerm] at h
  refine ⟨by linarith, fun k hk => ?_⟩
  have h4 := (sum_eq_sum_iff_of_le h2).1 (le_antisymm h3
      ((le_add_of_nonneg_left (sub_nonneg.2 h1)).trans h)) k hk
  exact eq_sub_iff_add_eq.1 h4

end Estimate

/-- A sum over the ends at one orbit by the signs of the ends. -/
theorem sum_orbit_eq {Ω : Type*} [DecidableEq Ω] (s : Finset ι) (σ : ι → ℤˣ) (C : ι → Ω) (c : Ω)
    (f : ι → ℤ) : ∑ i ∈ s with C i = c, f i =
      ∑ i ∈ s with σ i = 1 ∧ C i = c, f i + ∑ i ∈ s with σ i = -1 ∧ C i = c, f i := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => σ i = 1), filter_filter, filter_filter]
  congr 1
  · exact sum_congr (filter_congr fun i _ => and_comm) fun _ _ => rfl
  · refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h, h1, h1.symm]

/-- **All ends** of a current, with the cylinders over orbits, which have the multiplicities `t`:
their contribution to the index by the orbits and signs. -/
theorem sum_endTerm {Ω : Type*} [DecidableEq Ω] {σ : ι → ℤˣ} {C : ι → Ω} {S : Finset Ω}
    (hS : ∀ i ∈ s, C i ∈ S) {t p m : Ω → ℕ}
    (hp : ∀ c ∈ S, p c = ∑ i ∈ s with σ i = 1 ∧ C i = c, d i * a i + t c)
    (hm : ∀ c ∈ S, m c = ∑ i ∈ s with σ i = -1 ∧ C i = c, d i * a i + t c) (n : Ω → ℕ → ℤ) :
    ∑ c ∈ S, (endTerm a d w (n c) (t c) {i ∈ s | σ i = 1 ∧ C i = c} +
        endTerm a d w (-n c) (t c) {i ∈ s | σ i = -1 ∧ C i = c}) =
      ∑ i ∈ s, d i * (w i - σ i * n (C i) (a i)) -
        ∑ i ∈ s, ∑ j ∈ s with σ j = σ i ∧ C j = C i, (d i * d j : ℤ) * max (a j * w i) (a i * w j) -
        2 * ∑ i ∈ s, t (C i) * (d i * w i) +
      ∑ c ∈ S, (∑ k ∈ Finset.Icc 1 (p c), n c k - ∑ k ∈ Finset.Icc 1 (m c), n c k) := by
  have e1 (f : ι → ℤ) : ∑ i ∈ s, f i = ∑ c ∈ S, ∑ i ∈ s with C i = c, f i :=
    (sum_fiberwise_of_maps_to hS f).symm
  rw [e1 fun i => d i * (w i - σ i * n (C i) (a i)),
    e1 fun i => ∑ j ∈ s with σ j = σ i ∧ C j = C i, (d i * d j : ℤ) * max (a j * w i) (a i * w j),
    e1 fun i => t (C i) * (d i * w i), mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_orbit_eq s σ C c, sum_orbit_eq s σ C c, sum_orbit_eq s σ C c]
  have hs (r : ℤˣ) : ∀ i ∈ ({i ∈ s | σ i = r ∧ C i = c} : Finset ι), σ i = r ∧ C i = c :=
    fun i hi => (mem_filter.1 hi).2
  have h2 (r : ℤˣ) : ∑ i ∈ s with σ i = r ∧ C i = c, d i * (w i - σ i * n (C i) (a i)) =
      ∑ i ∈ s with σ i = r ∧ C i = c, d i * (w i - r * n c (a i)) :=
    sum_congr rfl fun i hi => by rw [(hs r i hi).1, (hs r i hi).2]
  have h3 (r : ℤˣ) : ∑ i ∈ s with σ i = r ∧ C i = c, ∑ j ∈ s with σ j = σ i ∧ C j = C i,
      (d i * d j : ℤ) * max (a j * w i) (a i * w j) = ∑ i ∈ s with σ i = r ∧ C i = c,
        ∑ j ∈ s with σ j = r ∧ C j = c, (d i * d j : ℤ) * max (a j * w i) (a i * w j) :=
    sum_congr rfl fun i hi => by rw [(hs r i hi).1, (hs r i hi).2]
  have h4 (r : ℤˣ) : ∑ i ∈ s with σ i = r ∧ C i = c, t (C i) * (d i * w i) =
      t c * ∑ i ∈ s with σ i = r ∧ C i = c, d i * w i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(hs r i hi).2]
  have h5 (A : ℕ) : ∑ k ∈ Finset.Icc 1 (A + t c), n c k =
      ∑ k ∈ Finset.Icc 1 A, n c k + ∑ k ∈ Finset.Icc 1 (t c), n c (A + k) := by
    simp only [← Ico_add_one_right_eq_Icc]
    rw [sum_Ico_add (n c) 1 (t c + 1) A, add_comm 1 A, show t c + 1 + A = A + t c + 1 from add_comm
        _ _,
      sum_Ico_consecutive _ (by lia) (by lia)]
  rw [h2, h2, h3, h3, h4, h4, hp c hc, hm c hc, h5, h5]
  simp only [endTerm, Pi.neg_apply, sum_neg_distrib, sum_sub_distrib, sum_const, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul, Units.val_one, Units.val_neg, one_mul, neg_one_mul,
    sub_neg_eq_add, mul_sub, mul_add, mul_neg, sum_add_distrib]
  ring

end EmbeddedContact.Ends

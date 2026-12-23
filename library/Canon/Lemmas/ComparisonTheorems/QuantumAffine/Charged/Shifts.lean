/-
The shifts of all currents by the Cartan modes of degree one and the commutators of all currents.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Charged.Basic
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ExponentialExchange

/-!
# The commutators of the currents of a seed

In a seed the Cartan modes `h_{i,±1}` shift the currents of every degree, since their commutators
are central.  So they spread the commutators of the currents `x^+_{i,r}` and `x^-_{i,l}` to all
degrees.

## Main statements

* `ComparisonTheorems.QuantumAffine.ChargedSeed.H_one_x`, `H_neg_one_x`: the shifts.
* `ComparisonTheorems.QuantumAffine.ChargedSeed.commDefect_eq_zero`: the commutators.
-/

namespace ComparisonTheorems.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {R A : Type*} [CommRing R] [Ring A] [Algebra ℂ A] [Algebra R A]
  {C : CartanDatum I} {q : ℂˣ} {G : ℤ → R} {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A}

/-- Every current lies in one of the two halves. -/
theorem two_mul_add_ne_zero (s : ℤˣ) (r : ℤ) : 2 * r + (s : ℤ) ≠ 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> omega

variable (C q G k x H) in
/-- The failure of the relation of the currents `x^+_{i,r}` and `x^-_{i,l}`. -/
noncomputable def commDefect (i : I) (r l : ℤ) : A :=
  ⁅x 1 i r, x (-1) i l⁆ - ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
    (G (r - l) • realPhi C q k H 1 i (r + l) - G (l - r) • realPhi C q k H (-1) i (r + l))

namespace ChargedSeed

variable (h : ChargedSeed C q G k x H)
include h

/-- Powers of the central element combine. -/
theorem G_smul_smul (m n : ℤ) (z : A) : G m • G n • z = G (m + n) • z := by
  rw [smul_smul, h.G_add]

/-- The weights of all currents. -/
theorem k_x (s : ℤˣ) (i j : I) (r : ℤ) : (k i : A) * x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j r * k i) := by
  rcases lt_or_gt_of_ne (two_mul_add_ne_zero s r) with hr | hr
  · simpa using _root_.QuantumAffine.inv_mul_smul
      (h.lower.k_x (-s) i j (-r) (by push_cast; omega))
  · exact h.upper.k_x s i j r hr

/-- All Cartan modes have weight zero. -/
theorem k_H (i j : I) {r : ℤ} (hr : r ≠ 0) : Commute (k i : A) (H j r) := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · simpa using h.lower.k_H i j (-r) (by omega)
  · exact h.upper.k_H i j r hr

/-- What commutes with the `k_i` and the Cartan modes commutes with the Cartan series. -/
theorem commute_realPhi {a : A} {i : I} (hk : Commute a (k i)) (hH : ∀ r, 0 < r → Commute a (H i r))
    (n : ℤ) : Commute a (realPhi C q k H 1 i n) := by
  unfold realPhi
  split_ifs
  · refine Commute.mul_right (by simpa using hk)
      (StatementNotions.MeromorphicTensor.commute_expCoeff (fun m => Commute.smul_right ?_ _) _)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h.H_zero]
    · exact hH _ (by simpa using hm)
  · exact Commute.zero_right _

/-- The Cartan modes of negative degree commute with the lower Cartan series. -/
theorem lie_H_neg_realPhi_neg (i j : I) {t : ℤ} (ht : 0 < t) (n : ℤ) :
    ⁅H j (-t), realPhi C q k H (-1) i n⁆ = 0 := by
  have e := h.flip.commute_realPhi (a := H j (-t)) (i := i)
    (h.k_H i j (r := -t) (by omega)).symm.units_inv_right
    (fun r hr => by simpa using h.lower.H_comm j i t r ht hr) (-n)
  rw [realPhi_flip, neg_neg] at e
  exact e.lie_eq

/-- The Cartan modes of degree one shift the currents of degree not too negative. -/
theorem H_one_x_of_le (s : ℤˣ) (i j : I) {l : ℤ} (hl : -1 ≤ 2 * l + (s : ℤ)) :
    ⁅H i 1, x s j l⁆ = (((s : ℤ) : ℂ) * hCoeff C q i j 1) • G (-s) • x s j (l + 1) := by
  rcases eq_or_lt_of_le hl with hl | hl
  · simpa [add_comm] using h.H_x 1 s i j l (by simp [← hl])
  · have := two_mul_add_ne_zero s l
    simpa [add_comm] using h.upper.H_x s i j 1 l one_pos (by omega)

/-- The Cartan modes of degree minus one shift the currents of degree not too positive. -/
theorem H_neg_one_x_of_le (s : ℤˣ) (i j : I) {l : ℤ} (hl : 2 * l + (s : ℤ) ≤ 1) :
    ⁅H i (-1), x s j l⁆ = (((s : ℤ) : ℂ) * hCoeff C q i j 1) • G (-s) • x s j (l - 1) := by
  have e := h.flip.H_one_x_of_le (-s) i j (l := -l) (by push_cast; omega)
  rw [neg_lie, neg_eq_iff_eq_neg] at e
  simpa [sub_eq_add_neg, add_comm] using e

end ChargedSeed

variable [Algebra ℂ R] [IsScalarTower ℂ R A]

/-- Complex scalars in front of a power of the central element. -/
theorem G_smul_comm (n : ℤ) (c : ℂ) (z : A) : G n • c • z = c • G n • z :=
  smul_comm _ _ _

/-- The relation of two currents in the mirrored families. -/
theorem commDefect_flip (i : I) (r l : ℤ) :
    commDefect C q (fun n => G (-n)) (fun i => (k i)⁻¹) (fun s i r => x (-s) i (-r))
      (fun i r => -H i (-r)) i r l = -commDefect C q G k x H i (-l) (-r) := by
  simp only [commDefect, realPhi_flip, neg_neg, neg_sub]
  rw [← lie_skew (x (-1) i (-r))]
  ring_nf
  module

namespace ChargedSeed

variable (h : ChargedSeed C q G k x H) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include h hq

/-- The Cartan modes `-1` as commutators. -/
theorem H_neg_one (j : I) : H j (-1) = G (-1) • ((k j : A) * ⁅x 1 j (-1), x (-1) j 0⁆) := by
  have hδ := qPow_sub_inv_ne_zero hq j
  rw [Units.val_inv_eq_inv_val] at hδ
  have e := h.lower.x_comm j 1 one_pos
  rw [realPhi_flip] at e
  simp only [neg_neg, neg_zero] at e
  rw [← lie_skew, e]
  simp [realPhi, expCoeff, Finset.sum_range_succ, PowerSeries.coeff_one, G_smul_comm,
    h.G_smul_smul, h.G_zero, smul_smul]
  rw [← neg_smul, ← mul_neg, neg_sub, inv_mul_cancel₀ hδ, one_smul]

/-- The commutators of the Cartan modes `1` and `-1`. -/
theorem lie_H_one_neg_one (i j : I) :
    ⁅H i 1, H j (-1)⁆ = (hCoeff C q i j 1 *
      ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) • (G 2 - G (-2)) • (1 : A) := by
  have e1 := h.H_one_x_of_le 1 i j (l := -1) (by simp)
  have e2 := h.H_one_x_of_le (-1) i j (l := 0) (by simp)
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_neg, zero_add,
    neg_add_cancel, neg_mul, neg_smul] at e1 e2
  rw [h.H_neg_one hq, lie_smul, lie_mul_eq, (h.k_H j i one_ne_zero).symm.lie_eq, zero_mul,
    zero_add, leibniz_lie, e1, e2, smul_lie, smul_lie, lie_neg, lie_smul, lie_smul, h.x_zero,
    h.x_one]
  simp only [smul_sub, mul_sub, mul_smul_comm, mul_neg, mul_add, Units.mul_inv, G_smul_comm,
    h.G_smul_smul, smul_add, smul_neg]
  norm_num
  module

/-- **The Cartan modes of degree one shift all currents.** -/
theorem H_one_x (s : ℤˣ) (i j : I) (l : ℤ) :
    ⁅H i 1, x s j l⁆ = (((s : ℤ) : ℂ) * hCoeff C q i j 1) • G (-s) • x s j (l + 1) := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℤ, 2 * l₀ + (s : ℤ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [⟨-1, by simp⟩, ⟨0, by simp⟩]
  rcases le_total l₀ l with hl | hl
  · exact h.H_one_x_of_le s i j (by omega)
  induction l, hl using Int.leInductionDown with
  | base => exact h.H_one_x_of_le s i j (by omega)
  | pred l hl ih =>
    have hj := hCoeff_self_ne_zero hq j one_ne_zero
    have hc : ((s : ℤ) : ℂ) * hCoeff C q j j 1 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) hj
    have e : x s j (l - 1) =
        (((s : ℤ) : ℂ) * hCoeff C q j j 1)⁻¹ • G s • ⁅H j (-1), x s j l⁆ := by
      rw [h.H_neg_one_x_of_le s j j (by omega), G_smul_comm, h.G_smul_smul, add_neg_cancel,
        h.G_zero, one_smul, inv_smul_smul₀ hc]
    rw [e, lie_smul, lie_smul, leibniz_lie, ih, h.lie_H_one_neg_one hq, lie_smul, lie_smul,
      h.H_neg_one_x_of_le s j j (by omega), smul_lie, smul_lie, (Commute.one_left _).lie_eq,
      smul_zero, smul_zero, zero_add, add_sub_cancel_right, sub_add_cancel]
    simp only [G_smul_comm, h.G_smul_smul, add_neg_cancel_left, smul_smul]
    congr 1
    field_simp

/-- **The Cartan modes of degree minus one shift all currents.** -/
theorem H_neg_one_x (s : ℤˣ) (i j : I) (l : ℤ) :
    ⁅H i (-1), x s j l⁆ = (((s : ℤ) : ℂ) * hCoeff C q i j 1) • G (-s) • x s j (l - 1) := by
  have e := h.flip.H_one_x hq (-s) i j (-l)
  rw [neg_lie, neg_eq_iff_eq_neg] at e
  simpa [sub_eq_add_neg, add_comm] using e

/-- The bracket of a Cartan mode `1` with the commutator of two currents. -/
theorem lie_H_one_lie_x (a i j : I) (r l : ℤ) :
    ⁅H a 1, ⁅x 1 i r, x (-1) j l⁆⁆ = hCoeff C q a i 1 • G (-1) • ⁅x 1 i (r + 1), x (-1) j l⁆ -
      hCoeff C q a j 1 • G 1 • ⁅x 1 i r, x (-1) j (l + 1)⁆ := by
  rw [leibniz_lie, h.H_one_x hq, h.H_one_x hq]
  simp [sub_eq_add_neg]

/-- The bracket of a Cartan mode `-1` with the commutator of two currents. -/
theorem lie_H_neg_one_lie_x (a i j : I) (r l : ℤ) :
    ⁅H a (-1), ⁅x 1 i r, x (-1) j l⁆⁆ = hCoeff C q a i 1 • G (-1) • ⁅x 1 i (r - 1), x (-1) j l⁆ -
      hCoeff C q a j 1 • G 1 • ⁅x 1 i r, x (-1) j (l - 1)⁆ := by
  rw [leibniz_lie, h.H_neg_one_x hq, h.H_neg_one_x hq]
  simp [sub_eq_add_neg]

/-- The commutators of currents of degrees at least zero, one of them positive. -/
theorem x_comm_of_pos (i : I) (r l : ℕ) (hrl : 0 < r + l) : ⁅x 1 i r, x (-1) i l⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • G (r - l) • realPhi C q k H 1 i (r + l) := by
  induction r generalizing l with
  | zero => simpa using h.upper.x_comm i l (by omega)
  | succ r ih =>
    have h0 : ⁅H i 1, ⁅x 1 i r, x (-1) i l⁆⁆ = 0 := by
      have hk := (h.k_H i i one_ne_zero).symm
      rcases Nat.eq_zero_or_pos (r + l) with h0 | h0
      · obtain ⟨rfl, rfl⟩ : r = 0 ∧ l = 0 := by omega
        rw [Nat.cast_zero, h.x_zero]
        exact ((hk.sub_right hk.units_inv_right).smul_right _).lie_eq
      · rw [ih l h0]
        exact (((h.commute_realPhi hk (fun t ht => h.upper.H_comm i i 1 t one_pos ht)
          _).smul_right _).smul_right _).lie_eq
    rw [h.lie_H_one_lie_x hq, ← smul_sub,
      smul_eq_zero_iff_right (hCoeff_self_ne_zero hq i one_ne_zero), sub_eq_zero] at h0
    have e := congrArg (G 1 • ·) h0
    have e1 := ih (l + 1) (by omega)
    push_cast at e e1 ⊢
    simp only [e1, h.G_smul_smul, G_smul_comm, add_neg_cancel, h.G_zero, one_smul] at e
    rw [e]
    ring_nf

/-- The brackets of the Cartan modes `-1` with the upper Cartan series. -/
theorem lie_H_neg_one_realPhi (i j : I) (n : ℤ) : ⁅H j (-1), realPhi C q k H 1 i n⁆ =
    hCoeff C q j i 1 • (G (-2) - G 2) • realPhi C q k H 1 i (n - 1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [realPhi, hn.not_ge, show ¬ 1 ≤ n by omega]
  · simp [realPhi, expCoeff, (h.k_H i j (r := -1) (by simp)).symm.lie_eq]
  obtain rfl | ⟨n, rfl⟩ : n = 1 ∨ ∃ m : ℕ, n = m + 2 := by
    rcases eq_or_ne n 1 with h1 | h1
    exacts [.inl h1, .inr ⟨(n - 2).toNat, by omega⟩]
  · have e1 : realPhi C q k H 1 i 1 =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) • ((k i : A) * H i 1) := by
      simp [realPhi, expCoeff, Finset.sum_range_succ, PowerSeries.coeff_one]
    have e0 : realPhi C q k H 1 i 0 = k i := by simp [realPhi, expCoeff]
    rw [e1, sub_self, e0, lie_smul, lie_mul_eq, (h.k_H i j (r := -1) (by simp)).symm.lie_eq,
      zero_mul, zero_add, ← lie_skew, h.lie_H_one_neg_one hq]
    simp only [mul_neg, mul_smul_comm, smul_neg, mul_one, smul_smul]
    rw [← mul_assoc, sub_inv_mul_hCoeff, mul_right_comm,
      mul_inv_cancel₀ (qPow_sub_inv_ne_zero hq j), one_mul]
    module
  · have e0 := h.x_comm_of_pos hq i 0 (n + 1) (by omega)
    have e1 := h.x_comm_of_pos hq i 1 n (by omega)
    have e2 := h.x_comm_of_pos hq i 1 (n + 1) (by omega)
    have e := h.lie_H_neg_one_lie_x hq j i i 1 (n + 1)
    have hd := qPow_sub_inv_ne_zero hq i
    set d := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
    push_cast at e0 e1 e2 e
    rw [add_sub_cancel_right, e0, e1, e2, lie_smul, lie_smul] at e
    have e' := congrArg (fun z => d • G n • z) e
    simp only [smul_sub, G_smul_comm, h.G_smul_smul, smul_inv_smul₀ hd] at e'
    ring_nf at e' ⊢
    rw [h.G_zero, one_smul] at e'
    rw [e']
    module

/-- The relation of two currents at a node moves along the degrees. -/
theorem commDefect_sub_one (i : I) (r l : ℤ) (h0 : commDefect C q G k x H i r l = 0) :
    commDefect C q G k x H i r (l - 1) = G (-2) • commDefect C q G k x H i (r - 1) l := by
  have e := congrArg (G (-1) • ⁅H i (-1), ·⁆) h0
  refine smul_right_injective A (hCoeff_self_ne_zero hq i one_ne_zero) ?_
  simp only [commDefect, lie_zero, lie_sub, lie_smul, h.lie_H_neg_one_lie_x hq,
    h.lie_H_neg_one_realPhi hq, h.lie_H_neg_realPhi_neg _ _ one_pos, smul_sub, sub_smul, smul_zero,
    sub_zero, G_smul_comm, h.G_smul_smul] at e ⊢
  ring_nf at e ⊢
  rw [h.G_zero] at e
  linear_combination (norm := module) -e

/-- The relations of two currents of degrees at least zero. -/
theorem commDefect_natCast (i : I) (r l : ℕ) : commDefect C q G k x H i r l = 0 := by
  rcases Nat.eq_zero_or_pos (r + l) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ l = 0 := by omega
    simp [commDefect, h.x_zero, h.G_zero, realPhi, expCoeff]
  · have e : realPhi C q k H (-1) i (r + l) = 0 := if_neg (by push_cast; omega)
    rw [commDefect, h.x_comm_of_pos hq i r l h0, e, smul_zero, sub_zero, sub_self]

/-- **The commutators of the currents at a node.** -/
theorem commDefect_eq_zero (i : I) (r l : ℤ) : commDefect C q G k x H i r l = 0 := by
  induction l using Int.induction_on generalizing r with
  | zero =>
    obtain ⟨r, rfl | rfl⟩ := r.eq_nat_or_neg
    · exact h.commDefect_natCast hq i r 0
    · have e := h.flip.commDefect_natCast hq i 0 r
      rw [commDefect_flip, neg_eq_zero] at e
      simpa using e
  | succ l ih =>
    have e := h.flip.commDefect_sub_one hq i (-l) (-r) (by
      rw [commDefect_flip, neg_neg, neg_neg, ih, neg_zero])
    rw [commDefect_flip, commDefect_flip] at e
    simp only [neg_neg, neg_sub, sub_neg_eq_add, smul_neg, neg_inj, ih] at e
    have e' := congrArg (G (-2) • ·) e
    simpa [h.G_smul_smul, h.G_zero, add_comm] using e'.symm
  | pred l ih => rw [h.commDefect_sub_one hq i r _ (ih r), ih, smul_zero]

end ChargedSeed

end ComparisonTheorems.QuantumAffine

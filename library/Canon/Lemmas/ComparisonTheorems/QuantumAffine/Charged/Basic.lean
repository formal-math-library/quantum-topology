/-
The seed of a family with the relations of the quantum affine algebra: two halves of modes and the
brackets across them.
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.Quadratic
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators

/-!
# Seeds of the relations of the quantum affine algebra

Let `A` be an algebra over a commutative ring `R`, which contains the powers `G n = c^{n/2}` of the
central element.  Candidates `x^±_{i,r}`, `h_{i,r}` and `k_i` in `A` for the generators of the
quantum affine algebra fall into two halves: the modes `x^+_{i,r}` with `r ≥ 0`, `x^-_{i,r}` and
`h_{i,r}` with `r ≥ 1`, and their mirror images.  A *seed* has the relations within each half and
the first brackets across the two.

## Main definitions

* `ComparisonTheorems.QuantumAffine.ChargedHalf`, `ChargedSeed`.
-/

namespace ComparisonTheorems.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {R A : Type*} [CommRing R] [Ring A] [Algebra ℂ A] [Algebra R A]

/-- The relations among the modes `x^+_{i,r}` with `r ≥ 0`, `x^-_{i,r}` and `h_{i,r}` with `r ≥ 1`,
where `G n` stands for `c^{n/2}`. -/
structure ChargedHalf (C : CartanDatum I) (q : ℂˣ) (G : ℤ → R) (k : I → Aˣ)
    (x : ℤˣ → I → ℤ → A) (H : I → ℤ → A) : Prop where
  /-- The units commute. -/
  k_comm : ∀ i j, Commute (k i) (k j)
  /-- The weights of the currents. -/
  k_x : ∀ (s : ℤˣ) (i j : I) (r : ℤ), 0 < 2 * r + s → (k i : A) * x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j r * k i)
  /-- The Cartan modes have weight zero. -/
  k_H : ∀ (i j : I) (r : ℤ), 0 < r → Commute (k i : A) (H j r)
  /-- The Cartan modes commute. -/
  H_comm : ∀ (i j : I) (r t : ℤ), 0 < r → 0 < t → Commute (H i r) (H j t)
  /-- The Cartan modes shift the currents. -/
  H_x : ∀ (s : ℤˣ) (i j : I) (r l : ℤ), 0 < r → 0 < 2 * l + s → ⁅H i r, x s j l⁆ =
    (((s : ℤ) : ℂ) * hCoeff C q i j r) • G (-(s * r)) • x s j (r + l)
  /-- The commutators with `x^+_{i,0}` form the Cartan series. -/
  x_comm : ∀ (i : I) (n : ℤ), 0 < n → ⁅x 1 i 0, x (-1) i n⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • G (-n) • realPhi C q k H 1 i n
  /-- The first quadratic relations. -/
  exchange : ∀ i j, exchangeDefect ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) (x 1 i) (x 1 j) 0 0 = 0
  /-- The Serre relations of degree zero. -/
  serre : ∀ i j, i ≠ j →
    qSerre ℂ (qPow C q i) (C.serreExp i j) (x 1 i 0) (x 1 j 0) = 0

/-- The relations within the two halves and the first brackets across them. -/
structure ChargedSeed (C : CartanDatum I) (q : ℂˣ) (G : ℤ → R) (k : I → Aˣ)
    (x : ℤˣ → I → ℤ → A) (H : I → ℤ → A) : Prop where
  /-- The power zero. -/
  G_zero : G 0 = 1
  /-- The powers multiply. -/
  G_add : ∀ m n, G (m + n) = G m * G n
  /-- There is no Cartan mode of degree zero. -/
  H_zero : ∀ i, H i 0 = 0
  /-- The half of the positive degrees. -/
  upper : ChargedHalf C q G k x H
  /-- The half of the negative degrees. -/
  lower : ChargedHalf C q (fun n => G (-n)) (fun i => (k i)⁻¹) (fun s i r => x (-s) i (-r))
    (fun i r => -H i (-r))
  /-- The Cartan modes `±1` shift the currents from one half to the other. -/
  H_x : ∀ (t s : ℤˣ) (i j : I) (l : ℤ), 2 * l + s = -t → ⁅H i t, x s j l⁆ =
    (((s : ℤ) : ℂ) * hCoeff C q i j t) • G (-s) • x s j (t + l)
  /-- The commutator of the modes of degree zero at a node. -/
  x_zero : ∀ i, ⁅x 1 i 0, x (-1) i 0⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ))
  /-- The commutator of the modes of the degrees `-1` and `1` at a node. -/
  x_one : ∀ i, ⁅x 1 i (-1), x (-1) i 1⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (G (-2) • (k i : A) - G 2 • (((k i)⁻¹ : Aˣ) : A))
  /-- The modes of degree zero at two nodes commute. -/
  x_ne : ∀ i j, i ≠ j → Commute (x 1 i 0) (x (-1) j 0)

variable {C : CartanDatum I} {q : ℂˣ}

/-- The numbers `q_i - q_i⁻¹` do not vanish. -/
theorem qPow_sub_inv_ne_zero (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) :
    (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
  rw [Units.val_inv_eq_inv_val]
  exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)

/-- The structure constants do not depend on the sign of the degree. -/
theorem hCoeff_neg (i j : I) (r : ℤ) : hCoeff C q i j (-r) = hCoeff C q i j r := by
  rw [hCoeff, hCoeff, neg_mul, qInt_neg, Int.cast_neg, inv_neg, neg_mul_neg]

/-- The structure constants at a node do not vanish. -/
theorem hCoeff_self_ne_zero (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i : I) {r : ℤ} (hr : r ≠ 0) :
    hCoeff C q i i r ≠ 0 := by
  rw [hCoeff, C.cartan_diag]
  exact mul_ne_zero (inv_ne_zero (Int.cast_ne_zero.2 hr))
    (_root_.QuantumAffine.qInt_ne_zero (hq i) (mul_ne_zero hr two_ne_zero))

/-- The symmetry of the structure constants. -/
theorem sub_inv_mul_hCoeff (i j : I) (r : ℤ) :
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * hCoeff C q i j r =
      ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) * hCoeff C q j i r := by
  have e : qPow C q i ^ (r * C.cartan i j) = qPow C q j ^ (r * C.cartan j i) := by
    rw [mul_comm, zpow_mul, qPow_zpow_cartan, ← zpow_mul, mul_comm]
  rw [hCoeff, hCoeff, mul_left_comm, sub_inv_mul_qInt, mul_left_comm _ (r : ℂ)⁻¹, sub_inv_mul_qInt,
    zpow_neg, zpow_neg, e]

/-- The Cartan series of the mirrored families. -/
theorem realPhi_flip (k : I → Aˣ) (H : I → ℤ → A) (s : ℤˣ) (i : I) (n : ℤ) :
    realPhi C q (fun i => (k i)⁻¹) (fun i r => -H i (-r)) s i n = realPhi C q k H (-s) i (-n) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [realPhi, ← neg_smul]

/-- **The mirrored seed**, exchanging the two currents and the degrees. -/
theorem ChargedSeed.flip {G : ℤ → R} {k : I → Aˣ}
    {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A} (h : ChargedSeed C q G k x H) :
    ChargedSeed C q (fun n => G (-n)) (fun i => (k i)⁻¹) (fun s i r => x (-s) i (-r))
      (fun i r => -H i (-r)) where
  G_zero := by rw [neg_zero, h.G_zero]
  G_add m n := by rw [neg_add, h.G_add]
  H_zero i := by rw [neg_zero, h.H_zero, neg_zero]
  upper := h.lower
  lower := by simpa only [neg_neg, inv_inv] using h.upper
  H_x t s i j l hl := by
    have e := h.H_x (-t) (-s) i j (-l) (by push_cast; omega)
    push_cast at e
    rw [neg_lie, e, neg_neg, neg_mul, neg_smul, neg_neg, neg_add, hCoeff_neg]
  x_zero i := by
    rw [neg_neg, neg_zero, ← lie_skew, h.x_zero, inv_inv, ← smul_neg, neg_sub]
  x_one i := by
    simp only [neg_neg]
    rw [← lie_skew, h.x_one, inv_inv, ← smul_neg, neg_sub]
  x_ne i j hij := by
    simp only [neg_neg, neg_zero]
    exact (h.x_ne j i hij.symm).symm

end ComparisonTheorems.QuantumAffine

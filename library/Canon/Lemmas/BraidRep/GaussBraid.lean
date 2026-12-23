/-
The braid and tangle relations of the Gaussian operators on the functions on `(ℤ/p)ⁿ`.
-/
import Canon.Lemmas.BraidRep.GaussRelations

/-!
# Braid and tangle relations of the Gaussian operators

Let `u k`, `v l` be two families of elements of a complex algebra, indexed by `ℤ/p`, with
`u k * u k' = u (k + k')`, `v l * v l' = v (l + l')` and `v l * u k = χ (c k l) • (u k * v l)`
for a character `χ` of `ℤ/p` and a sign `c`, `c² = 1`.  For `(2 q)² = 1` the Gaussian sums
`G_u = ∑ k, χ (q k²) • u k`, `G_v` and the plain sums `S_u = ∑ k, u k`, `S_v` satisfy

* `G_u G_v G_u = G_v G_u G_v` (`BraidRep.gaussSum_braid`),
* `G_u G_v S_u = g • (S_v S_u)` and `S_u G_v G_u = g • (S_u S_v)` with the Gauss sum
  `g = ∑ k, χ (q k²)` (`BraidRep.gaussSum_mul_gaussSum_mul_sum`,
  `BraidRep.sum_mul_gaussSum_mul_gaussSum`).

Each side is a sum over triples of multiples of the products `u s * v t`, and the two sides
correspond under an affine bijection of the triples: completing the square.  For the operators
`BraidRep.shiftClock χ i` of two neighbouring generators these are the braid relation
`BraidRep.gaussOp_braid` and the tangle relations `BraidRep.gaussOp_mul_gaussOp_mul_sumPow`,
`BraidRep.sumPow_mul_gaussOp_mul_gaussOp` of the Gaussian representation.
-/

namespace BraidRep

open Finset

section Sums

/-- A product of three sums is the triple sum of the products. -/
theorem sum_mul_sum_mul_sum {A : Type*} [NonUnitalNonAssocSemiring A] {ι : Type*} [Fintype ι]
    (a b d : ι → A) :
    (∑ k, a k) * (∑ l, b l) * ∑ m, d m = ∑ k, ∑ l, ∑ m, a k * b l * d m := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum univ b (a k), Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

/-- Two triple sums over `ℤ/p` are equal if their terms correspond under a bijection of the
triples. -/
theorem sum_sum_sum_eq_of_equiv {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (F G : ZMod p → ZMod p → ZMod p → M)
    (e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p)
    (h : ∀ x, F x.1 x.2.1 x.2.2 = G (e x).1 (e x).2.1 (e x).2.2) :
    ∑ k, ∑ l, ∑ m, F k l m = ∑ k, ∑ l, ∑ m, G k l m := by
  have key : ∀ H : ZMod p → ZMod p → ZMod p → M,
      ∑ k, ∑ l, ∑ m, H k l m = ∑ x : ZMod p × ZMod p × ZMod p, H x.1 x.2.1 x.2.2 := by
    intro H
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
  rw [key, key]
  exact Fintype.sum_equiv e _ _ h

end Sums

section Abstract

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} [NeZero p]
variable (χ : AddChar (ZMod p) ℂ) (u v : ZMod p → A) (c q : ZMod p)

/-- **The tangle relation for Gaussian sums.**  If `u k * u k' = u (k + k')` and
`v l * u k = χ (c k l) • (u k * v l)` with `c² = 1`, then for `(2 q)² = 1` the product of the
Gaussian sums of `u` and of `v` with the plain sum of `u` is the Gauss sum `∑ k, χ (q k²)`
times the product of the plain sums of `v` and of `u`. -/
theorem gaussSum_mul_gaussSum_mul_sum (hu : ∀ k l, u k * u l = u (k + l))
    (hvu : ∀ k l, v l * u k = χ (c * k * l) • (u k * v l)) (hc : c ^ 2 = 1)
    (hq : (2 * q) ^ 2 = 1) :
    (∑ k, χ (q * k ^ 2) • u k) * (∑ l, χ (q * l ^ 2) • v l) * ∑ m, u m =
      (∑ k, χ (q * k ^ 2)) • ((∑ l, v l) * ∑ m, u m) := by
  have h4 : 4 * q ^ 2 = 1 := by linear_combination hq
  have hL : (∑ k, χ (q * k ^ 2) • u k) * (∑ l, χ (q * l ^ 2) • v l) * ∑ m, u m =
      ∑ k, ∑ l, ∑ m, χ (q * k ^ 2 + q * l ^ 2 + c * m * l) • (u (k + m) * v l) := by
    rw [sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm, smul_mul_assoc, mul_assoc, hvu, mul_smul_comm, ← mul_assoc, hu,
      smul_smul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have hR : (∑ k, χ (q * k ^ 2)) • ((∑ l, v l) * ∑ m, u m) =
      ∑ k, ∑ l, ∑ m, χ (q * k ^ 2 + c * m * l) • (u m * v l) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hvu, smul_smul, ← AddChar.map_add_eq_mul]
  rw [hL, hR]
  refine sum_sum_sum_eq_of_equiv _ _
    ⟨fun x => (x.1 - 2 * q * c * x.2.1, x.2.1, x.1 + x.2.2),
      fun y => (y.1 + 2 * q * c * y.2.1, y.2.1, y.2.2 - (y.1 + 2 * q * c * y.2.1)),
      fun x => ?_, fun y => ?_⟩ fun x => ?_
  · ext <;> simp
  · ext <;> simp
  · obtain ⟨k, l, m⟩ := x
    have hph : q * k ^ 2 + q * l ^ 2 + c * m * l =
        q * (k - 2 * q * c * l) ^ 2 + c * (k + m) * l := by
      linear_combination (-q * l ^ 2 + c * k * l) * h4 + (-4 * q ^ 3 * l ^ 2) * hc
    simp only [Equiv.coe_fn_mk]
    rw [hph]

/-- **The tangle relation for Gaussian sums, on the other side.**  If `u k * u k' = u (k + k')`
and `v l * u k = χ (c k l) • (u k * v l)` with `c² = 1`, then for `(2 q)² = 1` the product of
the plain sum of `u` with the Gaussian sums of `v` and of `u` is the Gauss sum `∑ k, χ (q k²)`
times the product of the plain sums of `u` and of `v`. -/
theorem sum_mul_gaussSum_mul_gaussSum (hu : ∀ k l, u k * u l = u (k + l))
    (hvu : ∀ k l, v l * u k = χ (c * k * l) • (u k * v l)) (hc : c ^ 2 = 1)
    (hq : (2 * q) ^ 2 = 1) :
    (∑ m, u m) * (∑ l, χ (q * l ^ 2) • v l) * ∑ k, χ (q * k ^ 2) • u k =
      (∑ k, χ (q * k ^ 2)) • ((∑ m, u m) * ∑ l, v l) := by
  have h4 : 4 * q ^ 2 = 1 := by linear_combination hq
  have hL : (∑ m, u m) * (∑ l, χ (q * l ^ 2) • v l) * ∑ k, χ (q * k ^ 2) • u k =
      ∑ m, ∑ l, ∑ k, χ (q * l ^ 2 + q * k ^ 2 + c * k * l) • (u (m + k) * v l) := by
    rw [sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hop : u m * v l * u k = χ (c * k * l) • (u (m + k) * v l) := by
      rw [mul_assoc (u _), hvu, mul_smul_comm, ← mul_assoc, hu]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hop, smul_smul]
    congr 1
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hR : (∑ k, χ (q * k ^ 2)) • ((∑ m, u m) * ∑ l, v l) =
      ∑ k, ∑ m, ∑ l, χ (q * k ^ 2) • (u m * v l) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
  rw [hL, hR]
  refine sum_sum_sum_eq_of_equiv _ _
    ⟨fun x => (x.2.2 + 2 * q * c * x.2.1, x.1 + x.2.2, x.2.1),
      fun y => (y.2.1 - (y.1 - 2 * q * c * y.2.2), y.2.2, y.1 - 2 * q * c * y.2.2),
      fun x => ?_, fun y => ?_⟩ fun x => ?_
  · ext <;> simp
  · ext <;> simp
  · obtain ⟨m, l, k⟩ := x
    have hph : q * l ^ 2 + q * k ^ 2 + c * k * l = q * (k + 2 * q * c * l) ^ 2 := by
      linear_combination (-q * l ^ 2 - c * k * l) * h4 + (-4 * q ^ 3 * l ^ 2) * hc
    simp only [Equiv.coe_fn_mk]
    rw [hph]

/-- **The braid relation for Gaussian sums.**  If `u k * u k' = u (k + k')`,
`v l * v l' = v (l + l')` and `v l * u k = χ (c k l) • (u k * v l)` with `c² = 1`, then for
`(2 q)² = 1` the Gaussian sums `G_u = ∑ k, χ (q k²) • u k` and `G_v` satisfy
`G_u G_v G_u = G_v G_u G_v`. -/
theorem gaussSum_braid (hu : ∀ k l, u k * u l = u (k + l)) (hv : ∀ k l, v k * v l = v (k + l))
    (hvu : ∀ k l, v l * u k = χ (c * k * l) • (u k * v l)) (hc : c ^ 2 = 1)
    (hq : (2 * q) ^ 2 = 1) :
    (∑ k, χ (q * k ^ 2) • u k) * (∑ l, χ (q * l ^ 2) • v l) * ∑ m, χ (q * m ^ 2) • u m =
      (∑ k, χ (q * k ^ 2) • v k) * (∑ l, χ (q * l ^ 2) • u l) * ∑ m, χ (q * m ^ 2) • v m := by
  have h4 : 4 * q ^ 2 = 1 := by linear_combination hq
  have hL : (∑ k, χ (q * k ^ 2) • u k) * (∑ l, χ (q * l ^ 2) • v l) *
      ∑ m, χ (q * m ^ 2) • u m =
      ∑ k, ∑ l, ∑ m, χ (q * k ^ 2 + q * l ^ 2 + q * m ^ 2 + c * m * l) • (u (k + m) * v l) := by
    rw [sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => ?_
    have hop : u k * v l * u m = χ (c * m * l) • (u (k + m) * v l) := by
      rw [mul_assoc (u _), hvu, mul_smul_comm, ← mul_assoc, hu]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hop, smul_smul]
    congr 1
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hR : (∑ k, χ (q * k ^ 2) • v k) * (∑ l, χ (q * l ^ 2) • u l) *
      ∑ m, χ (q * m ^ 2) • v m =
      ∑ k, ∑ l, ∑ m, χ (q * k ^ 2 + q * l ^ 2 + q * m ^ 2 + c * l * k) • (u l * v (k + m)) := by
    rw [sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => ?_
    have hop : v k * u l * v m = χ (c * l * k) • (u l * v (k + m)) := by
      rw [hvu, smul_mul_assoc, mul_assoc (u l), hv]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hop, smul_smul]
    congr 1
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hL, hR]
  refine sum_sum_sum_eq_of_equiv _ _
    ⟨fun x => (x.2.2 + q * (c + 2 * q) * (x.2.1 - x.1 - x.2.2), x.1 + x.2.2,
        x.2.1 - x.2.2 - q * (c + 2 * q) * (x.2.1 - x.1 - x.2.2)),
      fun y => (y.2.1 - y.1 + q * (c + 2 * q) * (y.1 + y.2.2 - y.2.1), y.1 + y.2.2,
        y.1 - q * (c + 2 * q) * (y.1 + y.2.2 - y.2.1)),
      fun x => ?_, fun y => ?_⟩ fun x => ?_
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · obtain ⟨k, l, m⟩ := x
    have hph : q * k ^ 2 + q * l ^ 2 + q * m ^ 2 + c * m * l =
        q * (m + q * (c + 2 * q) * (l - k - m)) ^ 2 + q * (k + m) ^ 2 +
          q * (l - m - q * (c + 2 * q) * (l - k - m)) ^ 2 +
          c * (k + m) * (m + q * (c + 2 * q) * (l - k - m)) := by
      linear_combination (-2 * q ^ 2 * (q + c) * (k - l + m) ^ 2 -
        q * (k ^ 2 - k * l + l * m - m ^ 2) + c * m * (k - l + m)) * h4 +
        (-2 * q ^ 3 * (k - l + m) ^ 2 + q * (k ^ 2 - k * l + 2 * k * m - l * m + m ^ 2)) * hc
    have hl : m + q * (c + 2 * q) * (l - k - m) + (l - m - q * (c + 2 * q) * (l - k - m)) = l := by
      ring
    simp only [Equiv.coe_fn_mk]
    rw [hph, hl]

end Abstract

section Operators

variable {p : ℕ} {n : ℕ}

/-- The operators of two neighbouring generators commute up to the value of the character at
`c k l`, with the sign `c = -1` if the first generator is the lower neighbour and `c = 1` if it
is the upper one. -/
theorem exists_shiftClock_mul_comm (χ : AddChar (ZMod p) ℂ) (i j : Fin (n - 1))
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    ∃ c : ZMod p, c ^ 2 = 1 ∧ ∀ k l : ZMod p, shiftClock χ j l * shiftClock χ i k =
      χ (c * k * l) • (shiftClock χ i k * shiftClock χ j l) := by
  obtain ⟨ε, hε, h⟩ := exists_shiftClock_mul_eq_smul χ i j hij
  refine ⟨ε, ?_, fun k l => ?_⟩
  · rcases hε with rfl | rfl <;> ring
  · rw [h k l]
    congr 2
    ring

/-- **The braid relation for the Gaussian operators** of two neighbouring generators, with
`(2 q) ^ 2 = 1`. -/
theorem gaussOp_braid [NeZero p] (χ : AddChar (ZMod p) ℂ) {q : ZMod p} (hq : (2 * q) ^ 2 = 1)
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1) :
    gaussOp χ q i * gaussOp χ q j * gaussOp χ q i =
      gaussOp χ q j * gaussOp χ q i * gaussOp χ q j := by
  obtain ⟨c, hc, hvu⟩ := exists_shiftClock_mul_comm χ i j (Or.inl hij)
  exact gaussSum_braid χ (shiftClock χ i) (shiftClock χ j) c q (shiftClock_mul χ i)
    (shiftClock_mul χ j) hvu hc hq

/-- **The tangle relation** `G_i G_j E_i = E_j E_i` of neighbours, unnormalised: for
`(2 q) ^ 2 = 1` the product of two Gaussian operators and a sum of powers is the Gauss sum times
the product of the two sums of powers. -/
theorem gaussOp_mul_gaussOp_mul_sumPow [NeZero p] (χ : AddChar (ZMod p) ℂ) {q : ZMod p}
    (hq : (2 * q) ^ 2 = 1) (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    gaussOp χ q i * gaussOp χ q j * sumPow χ i =
      (∑ k : ZMod p, χ (q * k ^ 2)) • (sumPow χ j * sumPow χ i) := by
  obtain ⟨c, hc, hvu⟩ := exists_shiftClock_mul_comm χ i j hij
  exact gaussSum_mul_gaussSum_mul_sum χ (shiftClock χ i) (shiftClock χ j) c q
    (shiftClock_mul χ i) hvu hc hq

/-- **The tangle relation** `E_i G_j G_i = E_i E_j` of neighbours, unnormalised: for
`(2 q) ^ 2 = 1` the product of a sum of powers and two Gaussian operators is the Gauss sum times
the product of the two sums of powers. -/
theorem sumPow_mul_gaussOp_mul_gaussOp [NeZero p] (χ : AddChar (ZMod p) ℂ) {q : ZMod p}
    (hq : (2 * q) ^ 2 = 1) (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    sumPow χ i * gaussOp χ q j * gaussOp χ q i =
      (∑ k : ZMod p, χ (q * k ^ 2)) • (sumPow χ i * sumPow χ j) := by
  obtain ⟨c, hc, hvu⟩ := exists_shiftClock_mul_comm χ i j hij
  exact sum_mul_gaussSum_mul_gaussSum χ (shiftClock χ i) (shiftClock χ j) c q
    (shiftClock_mul χ i) hvu hc hq

end Operators

end BraidRep

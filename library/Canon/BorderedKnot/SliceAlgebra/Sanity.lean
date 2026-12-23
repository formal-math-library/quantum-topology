/-
Tests of the algebras of slices.
-/
import Canon.BorderedKnot.SliceAlgebra
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Tactic.IntervalCases

/-!
# Tests of the algebras of slices

* States: their number, examples and a set that is no state.
* Pure elements: which data give one, in `B(1, 1)`, `B(1, 0)` and `B(2, 1)`, with data that are
  killed by a generating interval, of the wrong parity, or between states that are too far apart.
* The generators `U`, `C`, `R`, `L`: their values in `B(1, 1, {1})`, the relations `R L = U`,
  `C C = 0`, `C R = R C`, and the derivatives `dC = U`, `d(R C) = R U ≠ 0`.
* The idempotents, and `d d = 0` on `R C`.
* The gradings of the generators, a step past a downward strand, and the opposite, which turns
  products round, is its own inverse and exchanges the shifts.
* Every interval occupied: `d(C_1 C_2) = U_1 C_2 + C_1 U_2`, with square zero; the pure elements
  are then the monomials in `U_1, …, U_m`, and with none occupied there is one.
* In every algebra: `d d = 0`, the Leibniz rule, the Maslov grading adds up and drops by one
  under `d`, the `C_i` are central, the initial state and the
  weight determine a pure element, and more upward points give a larger algebra.
-/

namespace BorderedKnot

namespace SliceAlgebraSanity

open SliceState SliceAlgebra

/-! ### States -/

/-- A slice with `m` points has `(m + 1) choose k` states with `k` occupied intervals. -/
theorem card_idemState (m k : ℕ) : Fintype.card (IdemState m k) = (m + 1).choose k := by
  simp [Fintype.card_coe, Finset.card_powersetCard]

/-- The number of states, as a cardinal. -/
theorem natCard_idemState (m k : ℕ) : Nat.card (IdemState m k) = (m + 1).choose k := by
  rw [Nat.card_eq_fintype_card, card_idemState]

/-- The two states of one point and one occupied interval. -/
theorem idemState_one_one :
    (∃ x : IdemState 1 1, x.1 = {0}) ∧ (∃ x : IdemState 1 1, x.1 = {1}) ∧
      (∀ x : IdemState 1 1, x.1 ≠ {2}) ∧ ∀ x : IdemState 1 1, x.1 ≠ {0, 1} := by
  refine ⟨⟨⟨{0}, by decide⟩, rfl⟩, ⟨⟨{1}, by decide⟩, rfl⟩, ?_, ?_⟩ <;>
    exact fun x h => by
      have := x.2
      rw [h] at this
      exact absurd this (by decide)

/-- The state `{0}` of `B(1, 1)`. -/
def s0 : IdemState 1 1 := ⟨{0}, by decide⟩

/-- The state `{1}` of `B(1, 1)`. -/
def s1 : IdemState 1 1 := ⟨{1}, by decide⟩

/-- The states of `B(1, 1)`. -/
theorem univ_one_one : (Finset.univ : Finset (IdemState 1 1)) = {s0, s1} := by decide

/-! ### Computing with pure elements -/

section General

variable {m k : ℕ} {S : Finset ℕ}

/-- The conditions on a pure element need to be checked on the slice only. -/
theorem isAllowed_of_bounded (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ)
    (hs : ∀ t, t = 0 ∨ m < t → W t = 0) (hJ : J ⊆ S ∩ Finset.Icc 1 m)
    (hW : ∀ t ∈ Finset.range (m + 1), |countFrom x.1 t - countFrom y.1 t| ≤ W t ∧
      ((W t : ℤ) - (countFrom x.1 t - countFrom y.1 t)) % 2 = 0 ∧
      countFrom x.1 (t + 1) ≤ countFrom y.1 t ∧ countFrom y.1 (t + 1) ≤ countFrom x.1 t)
    (hv : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1), i < j → i ∉ x.1 ∩ y.1 →
      j ∉ x.1 ∩ y.1 →
      ∃ t ∈ Finset.Ioc i j, ¬ (countFrom x.1 t = countFrom y.1 t ∧ 2 ≤ W t)) :
    PureElement.IsAllowed m S x.1 y.1 W J := by
  have z : ∀ (u : IdemState m k) (t : ℕ), m < t → countFrom u.1 t = 0 := fun u t h =>
    countFrom_of_bound u.le h
  refine ⟨fun t => ?_, fun t => ?_, hs, hJ, ?_⟩
  · by_cases h : t ≤ m
    · exact (hW t (Finset.mem_range.2 (by omega))).1
    · simp [z x t (by omega), z y t (by omega)]
  · by_cases h : t ≤ m
    · exact Int.even_iff.2 (hW t (Finset.mem_range.2 (by omega))).2.1
    · simp [z x t (by omega), z y t (by omega), hs t (Or.inr (by omega))]
  · rintro (hc | ⟨i, j, hij, hjm, hi, hj, h⟩)
    · refine hc fun a => ?_
      by_cases h : a ≤ m
      · exact (hW a (Finset.mem_range.2 (by omega))).2.2
      · simp [z x a (by omega), z y a (by omega), z x (a + 1) (by omega), z y (a + 1) (by omega)]
    · obtain ⟨t, ht, hn⟩ := hv i (Finset.mem_range.2 (by omega)) j (Finset.mem_range.2 (by omega))
        hij hi hj
      exact hn (h t (Finset.mem_Ioc.1 ht).1 (Finset.mem_Ioc.1 ht).2)

/-- Data that form a pure element give that element. -/
theorem ofData_eq (r : PureElement m k S) {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    (hx : r.left = x) (hy : r.right = y) (hW : r.weight = W) (hJ : r.gens = J) :
    PureElement.ofData x y W J = some r := by
  subst hx hy hW hJ
  exact PureElement.ofData_self r

/-- The product of two pure elements, from its left state, right state, weight and generators. -/
theorem basisElem_mul (p q r : PureElement m k S) (h : p.right = q.left)
    (hd : Disjoint p.gens q.gens) (hl : r.left = p.left) (hr : r.right = q.right)
    (hW : ∀ t, r.weight t = p.weight t + q.weight t) (hJ : r.gens = p.gens ∪ q.gens) :
    basisElem p * basisElem q = basisElem r := by
  rw [mul_def, mulHom_basisElem, PureElement.mul, if_pos ⟨h, hd⟩,
    ofData_eq r hl hr (funext hW) hJ]
  rfl

/-- A product of pure elements whose states do not meet is zero. -/
theorem basisElem_mul_of_ne (p q : PureElement m k S) (h : p.right ≠ q.left) :
    basisElem p * basisElem q = 0 := by
  rw [mul_def, mulHom_basisElem, PureElement.mul, if_neg fun a => h a.1]
  rfl

/-- The element with total weights those of a pure element is that element. -/
theorem pureOf_eq (r : PureElement m k S) {x y : IdemState m k} {T : ℕ → ℤ} {J : Finset ℕ}
    (hx : r.left = x) (hy : r.right = y) (hJ : r.gens = J)
    (hT : ∀ t, T t = r.totalWeight t) : (pureOf x y T J : SliceAlgebra m k S) = basisElem r := by
  subst hJ
  have h : ∀ t, (if t ∈ r.gens then (2 : ℤ) else 0) ≤ T t := fun t => by
    rw [hT t]; unfold PureElement.totalWeight
    split <;> push_cast <;> omega
  rw [pureOf, if_pos h, ofData_eq r hx hy ?_ rfl]
  · rfl
  · funext t
    rw [hT t]; unfold PureElement.totalWeight
    split <;> simp

/-- Data that form no pure element give zero. -/
theorem pureOf_eq_zero {x y : IdemState m k} {T : ℕ → ℤ} {J : Finset ℕ}
    (h : ¬ PureElement.IsAllowed m S x.1 y.1
      (fun t => (T t - if t ∈ J then 2 else 0).toNat) J) :
    (pureOf x y T J : SliceAlgebra m k S) = 0 := by
  rw [pureOf, PureElement.ofData, dif_neg h]
  split <;> rfl

/-- A pure element is not zero. -/
theorem basisElem_ne_zero (p : PureElement m k S) : basisElem p ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

/-- The derivative of a pure element with one exterior generator. -/
theorem differential_of_gens (p r : PureElement m k S) (j : ℕ) (hj : p.gens = {j})
    (hl : r.left = p.left) (hr : r.right = p.right) (hW : r.weight = SlicePure.raise j p.weight)
    (hJ : r.gens = ∅) : differential (basisElem p) = basisElem r := by
  simp only [differential, extend_basisElem, hj, Finset.sum_singleton, PureElement.deriv,
    Finset.mem_singleton, if_pos]
  rw [ofData_eq r hl hr hW (by simp [hJ])]
  rfl

end General

/-- The weight `a` at the point `1`. -/
def atOne (a : ℕ) : ℕ → ℕ := fun t => if t = 1 then a else 0

theorem atOne_support (a : ℕ) : ∀ t, t = 0 ∨ 1 < t → atOne a t = 0 := fun t h => by
  simp only [atOne]; split <;> omega

/-- A pure element of `B(1, 1, {1})` from decidable conditions. -/
def elem (x y : IdemState 1 1) (a : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 1 {1} x.1 y.1 (atOne a) J) : PureElement 1 1 {1} :=
  ⟨x, y, atOne a, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `R_1`. -/
def r1 : PureElement 1 1 {1} :=
  elem s0 s1 1 ∅ (isAllowed_of_bounded _ _ _ _ (atOne_support 1) (by decide) (by decide) (by decide))

/-- `L_1`. -/
def l1 : PureElement 1 1 {1} :=
  elem s1 s0 1 ∅ (isAllowed_of_bounded _ _ _ _ (atOne_support 1) (by decide) (by decide) (by decide))

/-- `U_1` at `{0}`. -/
def u0 : PureElement 1 1 {1} :=
  elem s0 s0 2 ∅ (isAllowed_of_bounded _ _ _ _ (atOne_support 2) (by decide) (by decide) (by decide))

/-- `U_1` at `{1}`. -/
def u1 : PureElement 1 1 {1} :=
  elem s1 s1 2 ∅ (isAllowed_of_bounded _ _ _ _ (atOne_support 2) (by decide) (by decide) (by decide))

/-- `C_1` at `{0}`. -/
def c0 : PureElement 1 1 {1} :=
  elem s0 s0 0 {1} (isAllowed_of_bounded _ _ _ _ (atOne_support 0) (by decide) (by decide) (by decide))

/-- `C_1` at `{1}`. -/
def c1 : PureElement 1 1 {1} :=
  elem s1 s1 0 {1} (isAllowed_of_bounded _ _ _ _ (atOne_support 0) (by decide) (by decide) (by decide))

/-- `R_1 C_1`. -/
def rc : PureElement 1 1 {1} :=
  elem s0 s1 1 {1} (isAllowed_of_bounded _ _ _ _ (atOne_support 1) (by decide) (by decide) (by decide))

/-- `R_1 U_1`. -/
def ru : PureElement 1 1 {1} :=
  elem s0 s1 3 ∅ (isAllowed_of_bounded _ _ _ _ (atOne_support 3) (by decide) (by decide) (by decide))

/-- Data that give no pure element: a shift without weight, an odd weight at an idempotent, a
variable outside the slice, an exterior generator at a point that is not upward. -/
theorem not_allowed :
    (∀ J, ¬ PureElement.IsAllowed 1 {1} s0.1 s1.1 (atOne 0) J) ∧
      (∀ J, ¬ PureElement.IsAllowed 1 {1} s0.1 s0.1 (atOne 1) J) ∧
      (∀ W : ℕ → ℕ, W 2 ≠ 0 → ¬ PureElement.IsAllowed 1 {1} s0.1 s0.1 W ∅) ∧
      ¬ PureElement.IsAllowed 1 ∅ s0.1 s0.1 (atOne 0) {1} := by
  refine ⟨fun J h => absurd (h.1 1) (by decide), fun J h => absurd (h.2.1 1) (by decide),
    fun W hW h => hW (h.2.2.1 2 (Or.inr (by omega))), fun h => absurd h.2.2.2.1 (by decide)⟩

/-- A generating interval kills its monomial: `U_1 = 0` in `B(1, 0)`, and `U_1 U_2` at the state
`{1}` of `B(2, 1)` is zero although `U_1` there is not. -/
theorem vanishing_examples :
    (∀ x : IdemState 1 0, Vanishes 1 x.1 x.1 (atOne 2)) ∧
      Vanishes 2 {1} {1} (fun t => if t = 1 ∨ t = 2 then 2 else 0) ∧
      ¬ Vanishes 2 {1} {1} (atOne 2) := by
  refine ⟨fun x => Or.inr ⟨0, 1, ?_⟩, Or.inr ⟨0, 2, ?_⟩, ?_⟩
  · have hx : x.1 = ∅ := Finset.card_eq_zero.1 x.card
    refine ⟨by omega, le_rfl, by simp [hx], by simp [hx], fun t ht ht' => ?_⟩
    obtain rfl : t = 1 := by omega
    simp [atOne]
  · refine ⟨by omega, le_rfl, by decide, by decide, fun t ht ht' => ?_⟩
    interval_cases t <;> decide
  · rintro (h | ⟨i, j, hij, hj2, hi, hj, h⟩)
    · exact h (Close.refl _)
    · have := (h j hij le_rfl).2
      simp only [atOne] at this
      split at this <;> simp_all

/-- The relations of the generating intervals: `U_1 = 0` in `B(1, 0)`. -/
theorem varU_eq_zero : (varU 1 : SliceAlgebra 1 0 ∅) = 0 := by
  refine Finset.sum_eq_zero fun x _ => pureOf_eq_zero fun a => a.2.2.2.2 (Or.inr ⟨0, 1, ?_⟩)
  have hx : x.1 = ∅ := Finset.card_eq_zero.1 x.card
  refine ⟨by omega, le_rfl, by simp [hx], by simp [hx], fun t ht ht' => ?_⟩
  obtain rfl : t = 1 := by omega
  simp

/-- States that are too far apart: no element of `B(2, 1)` leads from `{0}` to `{2}`. -/
theorem far_apart (W : ℕ → ℕ) (J : Finset ℕ) :
    ¬ PureElement.IsAllowed 2 ∅ {0} {2} W J := fun h =>
  h.2.2.2.2 (Or.inl fun hc => absurd (hc 1).2 (by decide))

/-! ### The generators of `B(1, 1, {1})` -/

/-- The values of `R_1`, `L_1`, `U_1` and `C_1`. -/
theorem generators :
    (rightShift 1 : SliceAlgebra 1 1 {1}) = basisElem r1 ∧
      (leftShift 1 : SliceAlgebra 1 1 {1}) = basisElem l1 ∧
      (varU 1 : SliceAlgebra 1 1 {1}) = basisElem u0 + basisElem u1 ∧
      (genC 1 : SliceAlgebra 1 1 {1}) = basisElem c0 + basisElem c1 := by
  have hne : s0 ≠ s1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rightShift, univ_one_one, Finset.sum_pair hne]
    rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [zero_add, add_zero]
    exact pureOf_eq r1 rfl rfl rfl fun t => by
      simp [PureElement.totalWeight, r1, elem, atOne, Pi.single_apply]
  · simp only [leftShift, univ_one_one, Finset.sum_pair hne]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    simp only [zero_add, add_zero]
    exact pureOf_eq l1 rfl rfl rfl fun t => by
      simp [PureElement.totalWeight, l1, elem, atOne, Pi.single_apply]
  · simp only [varU, univ_one_one, Finset.sum_pair hne]
    congr 1
    · exact pureOf_eq u0 rfl rfl rfl fun t => by
        simp [PureElement.totalWeight, u0, elem, atOne, Pi.single_apply]
    · exact pureOf_eq u1 rfl rfl rfl fun t => by
        simp [PureElement.totalWeight, u1, elem, atOne, Pi.single_apply]
  · simp only [genC, univ_one_one, Finset.sum_pair hne]
    congr 1
    · exact pureOf_eq c0 rfl rfl rfl fun t => by
        simp [PureElement.totalWeight, c0, elem, atOne, Pi.single_apply]
    · exact pureOf_eq c1 rfl rfl rfl fun t => by
        simp [PureElement.totalWeight, c1, elem, atOne, Pi.single_apply]

/-- `R_1 L_1 = U_1 I_{0}`, `L_1 R_1 = U_1 I_{1}` and `L_1 L_1 = 0`. -/
theorem shift_products :
    (rightShift 1 * leftShift 1 : SliceAlgebra 1 1 {1}) = varU 1 * idempotent s0 ∧
      (leftShift 1 * rightShift 1 : SliceAlgebra 1 1 {1}) = varU 1 * idempotent s1 ∧
      (leftShift 1 * leftShift 1 : SliceAlgebra 1 1 {1}) = 0 ∧
      (rightShift 1 * leftShift 1 : SliceAlgebra 1 1 {1}) ≠ 0 := by
  obtain ⟨hr, hl, hu, -⟩ := generators
  have e : (rightShift 1 * leftShift 1 : SliceAlgebra 1 1 {1}) = basisElem u0 := by
    rw [hr, hl]
    exact basisElem_mul r1 l1 u0 rfl (by decide) rfl rfl
      (fun t => by simp only [u0, r1, l1, elem, atOne]; split <;> rfl) rfl
  have e' : (leftShift 1 * rightShift 1 : SliceAlgebra 1 1 {1}) = basisElem u1 := by
    rw [hr, hl]
    exact basisElem_mul l1 r1 u1 rfl (by decide) rfl rfl
      (fun t => by simp only [u1, r1, l1, elem, atOne]; split <;> rfl) rfl
  refine ⟨?_, ?_, ?_, e ▸ basisElem_ne_zero u0⟩
  · rw [e, hu, idempotent, add_mul, basisElem_mul u0 (PureElement.idem s0) u0 rfl (by decide) rfl
      rfl (fun t => by simp [PureElement.idem]) rfl, basisElem_mul_of_ne u1 _ (by decide)]
    simp
  · rw [e', hu, idempotent, add_mul, basisElem_mul_of_ne u0 _ (by decide),
      basisElem_mul u1 (PureElement.idem s1) u1 rfl (by decide) rfl
      rfl (fun t => by simp [PureElement.idem]) rfl]
    simp
  · rw [hl]; exact basisElem_mul_of_ne l1 l1 (by decide)

/-- `C_1 C_1 = 0`, `C_1` commutes with `R_1`, and `dC_1 = U_1`, `d(R_1 C_1) = R_1 U_1 ≠ 0`,
`dR_1 = 0`. -/
theorem genC_relations :
    (genC 1 * genC 1 : SliceAlgebra 1 1 {1}) = 0 ∧
      (genC 1 * rightShift 1 : SliceAlgebra 1 1 {1}) = basisElem rc ∧
      (rightShift 1 * genC 1 : SliceAlgebra 1 1 {1}) = basisElem rc ∧
      differential (genC 1 : SliceAlgebra 1 1 {1}) = varU 1 ∧
      differential (basisElem rc) = basisElem ru ∧
      differential (rightShift 1 : SliceAlgebra 1 1 {1}) = 0 := by
  obtain ⟨hr, -, hu, hc⟩ := generators
  have h00 : basisElem c0 * basisElem c0 = 0 := by
    rw [mul_def, mulHom_basisElem, PureElement.mul, if_neg (by simp [c0, elem])]; rfl
  have h11 : basisElem c1 * basisElem c1 = 0 := by
    rw [mul_def, mulHom_basisElem, PureElement.mul, if_neg (by simp [c1, elem])]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc, add_mul, mul_add, mul_add, h00, h11, basisElem_mul_of_ne c0 c1 (by decide),
      basisElem_mul_of_ne c1 c0 (by decide)]
    simp
  · rw [hc, hr, add_mul, basisElem_mul c0 r1 rc rfl (by decide) rfl rfl
      (fun t => by simp [rc, c0, r1, elem, atOne]) rfl, basisElem_mul_of_ne c1 r1 (by decide)]
    simp
  · rw [hc, hr, mul_add, basisElem_mul_of_ne r1 c0 (by decide),
      basisElem_mul r1 c1 rc rfl (by decide) rfl rfl
      (fun t => by simp [rc, c1, r1, elem, atOne]) rfl]
    simp
  · rw [hc, hu, map_add, differential_of_gens c0 u0 1 rfl rfl rfl
      (funext fun t => by simp only [u0, c0, elem, atOne, SlicePure.raise]; split <;> rfl) rfl,
      differential_of_gens c1 u1 1 rfl rfl rfl
      (funext fun t => by simp only [u1, c1, elem, atOne, SlicePure.raise]; split <;> rfl) rfl]
  · exact differential_of_gens rc ru 1 rfl rfl rfl
      (funext fun t => by simp only [ru, rc, elem, atOne, SlicePure.raise]; split <;> rfl) rfl
  · rw [hr]; simp [differential, r1, elem]

/-- `d d (R_1 C_1) = 0`. -/
theorem differential_differential :
    differential (differential (basisElem rc)) = 0 := by
  rw [genC_relations.2.2.2.2.1]
  simp [differential, ru, elem]

/-- The gradings: in `B(1, 1, {1})` the pairs `(M, A)` of `R_1`, `U_1`, `C_1` are `(-1, -1/2)`,
`(-2, -1)`, `(-1, -1)`. -/
theorem gradings :
    (r1.maslov = -1 ∧ r1.alexander = -1 / 2) ∧ (u0.maslov = -2 ∧ u0.alexander = -1) ∧
      c0.maslov = -1 ∧ c0.alexander = -1 := by
  simp [PureElement.maslov, PureElement.alexander, PureElement.totalWeight, r1, u0, c0, elem,
    atOne]
  norm_num

/-- The doubled weights of `R_1` and `R_1 C_1` at `1`, exterior generators included. -/
theorem totalWeight_values : r1.totalWeight 1 = 1 ∧ rc.totalWeight 1 = 3 := by decide

/-- An element of doubled weight one at an upward point has Alexander grading minus one half. -/
theorem alexander_r1 :
    ∀ p : PureElement 1 1 {1}, p.weight 1 = 1 → p.gens = ∅ → p.alexander = -1 / 2 := by
  intro p h g
  simp [PureElement.alexander, PureElement.totalWeight, h, g]
  norm_num

/-- `U_1` and `C_1` are not zero. -/
theorem varU_genC_ne_zero :
    (varU 1 : SliceAlgebra 1 1 {1}) ≠ 0 ∧ (genC 1 : SliceAlgebra 1 1 {1}) ≠ 0 := by
  have hne : ∀ p q : PureElement 1 1 {1}, p ≠ q → basisElem p + basisElem q ≠ 0 := fun p q h e => by
    have := congrArg (fun a => coeff a p) e
    change (Finsupp.single p (1 : ZMod 2) + Finsupp.single q (1 : ZMod 2) :
      PureElement 1 1 {1} →₀ ZMod 2) p = 0 at this
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this
    simp at this
  obtain ⟨-, -, hu, hc⟩ := generators
  refine ⟨hu ▸ hne _ _ (fun h => ?_), hc ▸ hne _ _ (fun h => ?_)⟩
  · exact absurd (congrArg (fun p => p.left.1) h) (by decide)
  · exact absurd (congrArg (fun p => p.left.1) h) (by decide)

/-- The shifts at the second point: `R_2` and `L_2` are not zero in `B(2, 1)`. -/
theorem second_shifts :
    (rightShift 2 : SliceAlgebra 2 1 ∅) ≠ 0 ∧ (leftShift 2 : SliceAlgebra 2 1 ∅) ≠ 0 := by
  have hs : ∀ t, t = 0 ∨ 2 < t → (if t = 2 then 1 else 0) = (0 : ℕ) := fun t h => by
    split <;> omega
  let a : IdemState 2 1 := ⟨{1}, by decide⟩
  let b : IdemState 2 1 := ⟨{2}, by decide⟩
  let c : IdemState 2 1 := ⟨{0}, by decide⟩
  have hr := isAllowed_of_bounded (S := ∅) a b (fun t => if t = 2 then 1 else 0) ∅ hs (by decide)
    (by decide) (by decide)
  have hl := isAllowed_of_bounded (S := ∅) b a (fun t => if t = 2 then 1 else 0) ∅ hs (by decide)
    (by decide) (by decide)
  have hu : (Finset.univ : Finset (IdemState 2 1)) = {c, a, b} := by decide
  constructor
  · rw [rightShift, hu]
    simp only [Finset.sum_insert (show c ∉ ({a, b} : Finset _) by decide),
      Finset.sum_pair (show a ≠ b by decide)]
    simp +decide only [a, b, c, if_pos, if_neg, zero_add, add_zero]
    rw [pureOf_eq (x := a) (y := b) (T := Pi.single 2 1) (J := ∅)
      ⟨_, _, _, _, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩ rfl rfl rfl
      (fun t => by simp [PureElement.totalWeight, Pi.single_apply])]
    exact basisElem_ne_zero _
  · rw [leftShift, hu]
    simp only [Finset.sum_insert (show c ∉ ({a, b} : Finset _) by decide),
      Finset.sum_pair (show a ≠ b by decide)]
    simp +decide only [a, b, c, if_pos, if_neg, zero_add, add_zero]
    rw [pureOf_eq (x := b) (y := a) (T := Pi.single 2 1) (J := ∅)
      ⟨_, _, _, _, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2⟩ rfl rfl rfl
      (fun t => by simp [PureElement.totalWeight, Pi.single_apply])]
    exact basisElem_ne_zero _

/-- A product of two shifts past neighbouring points is zero in `B(2, 1)`: `R_1 R_2 = 0` and
`L_2 L_1 = 0`. -/
theorem shifts_apart :
    (rightShift 1 * rightShift 2 : SliceAlgebra 2 1 ∅) = 0 ∧
      (leftShift 2 * leftShift 1 : SliceAlgebra 2 1 ∅) = 0 := by
  have key : ∀ (x y y' z : IdemState 2 1) (T T' : ℕ → ℤ),
      (∀ W J, ¬ PureElement.IsAllowed 2 ∅ x.1 z.1 W J) →
        (pureOf x y T ∅ * pureOf y' z T' ∅ : SliceAlgebra 2 1 ∅) = 0 := by
    intro x y y' z T T' h
    unfold pureOf PureElement.ofData
    split_ifs <;> first | exact mul_zero _ | exact zero_mul _ | skip
    rw [ofOption, ofOption, mul_def, mulHom_basisElem, PureElement.mul]
    split_ifs
    · rw [PureElement.ofData, dif_neg (h _ _)]; rfl
    · rfl
  let a : IdemState 2 1 := ⟨{1}, by decide⟩
  let b : IdemState 2 1 := ⟨{2}, by decide⟩
  let c : IdemState 2 1 := ⟨{0}, by decide⟩
  have hu : (Finset.univ : Finset (IdemState 2 1)) = {c, a, b} := by decide
  have far' : ∀ W J, ¬ PureElement.IsAllowed 2 ∅ {2} {0} W J := fun W J h =>
    h.2.2.2.2 (Or.inl fun hc => absurd (hc 1).1 (by decide))
  constructor
  · rw [rightShift, rightShift, hu]
    simp only [Finset.sum_insert (show c ∉ ({a, b} : Finset _) by decide),
      Finset.sum_pair (show a ≠ b by decide)]
    simp +decide only [a, b, c, if_pos, if_neg, zero_add, add_zero]
    exact key _ _ _ _ _ _ far_apart
  · rw [leftShift, leftShift, hu]
    simp only [Finset.sum_insert (show c ∉ ({a, b} : Finset _) by decide),
      Finset.sum_pair (show a ≠ b by decide)]
    simp +decide only [a, b, c, if_pos, if_neg, zero_add, add_zero]
    exact key _ _ _ _ _ _ far'

/-- In a slice with the first point upward and the second downward, the move of the occupied
interval across the second point has Alexander grading one half. -/
theorem exists_alexander_pos : ∃ p : PureElement 2 1 {1}, p.alexander = 1 / 2 := by
  have hs : ∀ t, t = 0 ∨ 2 < t → (if t = 2 then 1 else 0) = (0 : ℕ) := fun t h => by
    split <;> omega
  have h := isAllowed_of_bounded (m := 2) (k := 1) (S := {1}) ⟨{1}, by decide⟩ ⟨{2}, by decide⟩
    (fun t => if t = 2 then 1 else 0) ∅ hs (by decide) (by decide) (by decide)
  refine ⟨⟨⟨{1}, by decide⟩, ⟨{2}, by decide⟩, _, ∅, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2⟩, ?_⟩
  rw [PureElement.alexander, Finset.sum_eq_single_of_mem 2 (by simp) fun t _ ht => by
    simp [PureElement.totalWeight, ht]]
  simp [PureElement.totalWeight]

/-- The opposite of `R_1` is `L_1`, and `U_1` is its own opposite. -/
theorem opposite_values :
    opposite (basisElem r1) = basisElem l1 ∧ opposite (basisElem u0) = basisElem u0 := by
  simp only [opposite, extend_basisElem]
  exact ⟨rfl, rfl⟩

/-- The idempotents are orthogonal and sum to one. -/
theorem idempotent_laws :
    (idempotent s0 * idempotent s0 : SliceAlgebra 1 1 {1}) = idempotent s0 ∧
      (idempotent s0 * idempotent s1 : SliceAlgebra 1 1 {1}) = 0 ∧
      (idempotent s0 + idempotent s1 : SliceAlgebra 1 1 {1}) = 1 ∧
      (idempotent s0 : SliceAlgebra 1 1 {1}) ≠ 0 := by
  refine ⟨?_, ?_, ?_, basisElem_ne_zero _⟩
  · exact basisElem_mul _ _ _ rfl (by decide) rfl rfl (fun t => rfl) rfl
  · exact basisElem_mul_of_ne _ _ (by decide)
  · rw [one_def, univ_one_one, Finset.sum_pair (by decide)]; rfl

/-- Turning round reverses the order of a product. -/
theorem opposite_mul {m k : ℕ} {S : Finset ℕ} (p q : PureElement m k S) :
    opposite (basisElem p * basisElem q) = opposite (basisElem q) * opposite (basisElem p) := by
  have symm : ∀ (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ),
      PureElement.IsAllowed m S x.1 y.1 W J → PureElement.IsAllowed m S y.1 x.1 W J :=
    fun x y W J h => ⟨fun t => by rw [abs_sub_comm]; exact h.1 t, fun t => by
      have e := h.2.1 t
      rw [Int.even_iff] at e ⊢
      omega, h.2.2.1, h.2.2.2.1, fun v => h.2.2.2.2 v.symm⟩
  simp only [opposite, extend_basisElem]
  rw [mul_def, mul_def, mulHom_basisElem, mulHom_basisElem]
  by_cases h : p.right = q.left ∧ Disjoint p.gens q.gens
  · have h' : q.opposite.right = p.opposite.left ∧ Disjoint q.opposite.gens p.opposite.gens :=
      ⟨h.1.symm, h.2.symm⟩
    rw [PureElement.mul, if_pos h, PureElement.mul, if_pos h']
    by_cases hA : PureElement.IsAllowed m S p.left.1 q.right.1
        (fun t => p.weight t + q.weight t) (p.gens ∪ q.gens)
    · rw [PureElement.ofData, dif_pos hA, PureElement.ofData,
        dif_pos (show PureElement.IsAllowed m S q.opposite.left.1 p.opposite.right.1
          (fun t => q.opposite.weight t + p.opposite.weight t)
          (q.opposite.gens ∪ p.opposite.gens) by
            simpa [PureElement.opposite, Nat.add_comm, Finset.union_comm] using symm _ _ _ _ hA)]
      refine (extend_basisElem _ _).trans (congrArg basisElem ?_)
      ext1 <;> simp [PureElement.opposite, Nat.add_comm, Finset.union_comm]
    · rw [PureElement.ofData, dif_neg hA, PureElement.ofData,
        dif_neg (show ¬ PureElement.IsAllowed m S q.opposite.left.1 p.opposite.right.1
          (fun t => q.opposite.weight t + p.opposite.weight t)
          (q.opposite.gens ∪ p.opposite.gens) from fun e =>
            hA (by simpa [PureElement.opposite, Nat.add_comm, Finset.union_comm]
              using symm _ _ _ _ e))]
      exact map_zero _
  · rw [PureElement.mul, if_neg h, PureElement.mul,
      if_neg (show ¬ (q.opposite.right = p.opposite.left ∧
        Disjoint q.opposite.gens p.opposite.gens) from fun e => h ⟨e.1.symm, e.2.symm⟩)]
    exact map_zero _

/-- The data of a pure element, read from right to left. -/
theorem isAllowed_symm {m k : ℕ} {S : Finset ℕ} {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    (h : PureElement.IsAllowed m S x.1 y.1 W J) : PureElement.IsAllowed m S y.1 x.1 W J :=
  ⟨fun t => by rw [abs_sub_comm]; exact h.1 t, fun t => by
    have e := h.2.1 t
    rw [Int.even_iff] at e ⊢
    omega, h.2.2.1, h.2.2.2.1, fun v => h.2.2.2.2 v.symm⟩

/-- Turning round exchanges the two states of a pure element given by its data. -/
theorem opposite_pureOf {m k : ℕ} {S : Finset ℕ} (x y : IdemState m k) (T : ℕ → ℤ)
    (J : Finset ℕ) :
    opposite (pureOf x y T J : SliceAlgebra m k S) = pureOf y x T J := by
  unfold pureOf
  split_ifs
  · unfold PureElement.ofData
    by_cases h : PureElement.IsAllowed m S x.1 y.1
        (fun t => (T t - if t ∈ J then 2 else 0).toNat) J
    · rw [dif_pos h, dif_pos (isAllowed_symm h)]
      exact extend_basisElem _ _
    · rw [dif_neg h, dif_neg fun e => h (isAllowed_symm e)]
      exact map_zero _
  · exact map_zero _

/-- Turning round is its own inverse, fixes the idempotents, the `U_i` and the `C_i`, and
exchanges `R_i` and `L_i`. -/
theorem opposite_laws {m k : ℕ} {S : Finset ℕ} (a : SliceAlgebra m k S) (x : IdemState m k)
    (i : ℕ) :
    opposite (opposite a) = a ∧
      opposite (idempotent x : SliceAlgebra m k S) = idempotent x ∧
      opposite (varU i : SliceAlgebra m k S) = varU i ∧
      opposite (genC i : SliceAlgebra m k S) = genC i ∧
      opposite (rightShift i : SliceAlgebra m k S) = leftShift i ∧
      opposite (leftShift i : SliceAlgebra m k S) = rightShift i := by
  have h : ∀ b : SliceAlgebra m k S, opposite (opposite b) = b := fun b => by
    suffices opposite ∘ₗ opposite = (LinearMap.id : SliceAlgebra m k S →ₗ[SliceField] _) from
      LinearMap.congr_fun this b
    refine ext_basisElem fun p => ?_
    rw [LinearMap.comp_apply, opposite, extend_basisElem, extend_basisElem]
    rfl
  have hR : opposite (rightShift i : SliceAlgebra m k S) = leftShift i := by
    rw [rightShift, leftShift, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [apply_ite opposite, opposite_pureOf, map_zero]
  refine ⟨h a, extend_basisElem _ _, ?_, ?_, hR, by rw [← hR, h]⟩
  · rw [varU, map_sum]
    exact Finset.sum_congr rfl fun x _ => opposite_pureOf _ _ _ _
  · rw [genC, map_sum]
    exact Finset.sum_congr rfl fun x _ => opposite_pureOf _ _ _ _

/-- Turning round moves some element. -/
theorem exists_opposite_ne :
    ∃ p : PureElement 1 1 {1}, opposite (basisElem p) ≠ basisElem p := by
  refine ⟨r1, fun e => ?_⟩
  rw [opposite_values.1] at e
  exact absurd (congrArg (fun q => q.left.1) (Finsupp.single_left_injective one_ne_zero e)) (by decide)

/-- `C_1` has Maslov grading minus one. -/
theorem maslov_genC :
    ∀ p : PureElement 1 1 {1}, p.weight 1 = 0 → p.gens = {1} → p.maslov = -1 := by
  intro p h g
  simp [PureElement.maslov, PureElement.totalWeight, h, g]

/-! ### Every interval occupied -/

/-- The state of two points with every interval occupied. -/
def all3 : IdemState 2 3 := ⟨{0, 1, 2}, by decide⟩

/-- The doubled weights `a` and `b` at two points. -/
def atBoth (a b : ℕ) : ℕ → ℕ := fun t => if t = 1 then a else if t = 2 then b else 0

theorem atBoth_support (a b : ℕ) : ∀ t, t = 0 ∨ 2 < t → atBoth a b t = 0 := fun t h => by
  simp only [atBoth]; split_ifs <;> omega

/-- A monomial with exterior generators over a full state. -/
def full3 (a b : ℕ) (J : Finset ℕ)
    (h : PureElement.IsAllowed 2 {1, 2} all3.1 all3.1 (atBoth a b) J) : PureElement 2 3 {1, 2} :=
  ⟨all3, all3, atBoth a b, J, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `C_1 C_2`. -/
def c12 : PureElement 2 3 {1, 2} :=
  full3 0 0 {1, 2} (isAllowed_of_bounded _ _ _ _ (atBoth_support 0 0) (by decide) (by decide) (by decide))

/-- `U_1 C_2`. -/
def u1c2 : PureElement 2 3 {1, 2} :=
  full3 2 0 {2} (isAllowed_of_bounded _ _ _ _ (atBoth_support 2 0) (by decide) (by decide) (by decide))

/-- `C_1 U_2`. -/
def c1u2 : PureElement 2 3 {1, 2} :=
  full3 0 2 {1} (isAllowed_of_bounded _ _ _ _ (atBoth_support 0 2) (by decide) (by decide) (by decide))

/-- `U_1 U_2`, not zero when every interval is occupied. -/
def u12 : PureElement 2 3 {1, 2} :=
  full3 2 2 ∅ (isAllowed_of_bounded _ _ _ _ (atBoth_support 2 2) (by decide) (by decide) (by decide))

/-- `d(C_1 C_2) = U_1 C_2 + C_1 U_2`, whose derivative is twice `U_1 U_2`. -/
theorem differential_two_gens :
    differential (basisElem c12) = basisElem u1c2 + basisElem c1u2 ∧
      differential (basisElem u1c2) = basisElem u12 ∧
      differential (differential (basisElem c12)) = 0 := by
  have hw : ∀ t, atBoth 2 0 t = SlicePure.raise 1 (atBoth 0 0) t ∧
      atBoth 0 2 t = SlicePure.raise 2 (atBoth 0 0) t ∧
      atBoth 2 2 t = SlicePure.raise 2 (atBoth 2 0) t ∧
      atBoth 2 2 t = SlicePure.raise 1 (atBoth 0 2) t := fun t => by
    rcases t with _ | _ | _ | n <;> simp [atBoth, SlicePure.raise]
  have e : differential (basisElem c12) = basisElem u1c2 + basisElem c1u2 := by
    simp only [differential, extend_basisElem, c12, full3, Finset.sum_pair (show (1 : ℕ) ≠ 2 by decide),
      PureElement.deriv]
    rw [if_pos (by decide), if_pos (by decide),
      ofData_eq (x := all3) (y := all3) (J := ({1, 2} : Finset ℕ).erase 1) u1c2 rfl rfl
        (funext fun t => (hw t).1) (by decide),
      ofData_eq (x := all3) (y := all3) (J := ({1, 2} : Finset ℕ).erase 2) c1u2 rfl rfl
        (funext fun t => (hw t).2.1) (by decide)]
    rfl
  have e1 : differential (basisElem u1c2) = basisElem u12 :=
    differential_of_gens u1c2 u12 2 rfl rfl rfl (funext fun t => (hw t).2.2.1) rfl
  refine ⟨e, e1, ?_⟩
  rw [e, map_add, e1, differential_of_gens c1u2 u12 1 rfl rfl rfl
    (funext fun t => (hw t).2.2.2) rfl]
  exact ZModModule.add_self _

/-- The product of two exterior generators is no cycle. -/
theorem two_gens_not_cycle :
    ∀ p : PureElement 2 3 {1, 2}, p.gens = {1, 2} → p.weight 1 = 0 → p.weight 2 = 0 →
      differential (basisElem p) ≠ 0 := by
  intro p hg h1 h2
  have hst : ∀ u : IdemState 2 3, u = all3 := by decide
  obtain rfl : p = c12 := by
    ext1
    · exact hst _
    · exact hst _
    · funext t
      rcases t with _ | _ | _ | n
      · simpa [c12, full3, atBoth] using p.support 0 (.inl rfl)
      · simpa [c12, full3, atBoth] using h1
      · simpa [c12, full3, atBoth] using h2
      · simpa [c12, full3, atBoth] using p.support (n + 3) (.inr (by omega))
    · exact hg
  rw [differential_two_gens.1]
  intro e
  have := congrArg (fun a => coeff a u1c2) e
  change (Finsupp.single u1c2 (1 : ZMod 2) + Finsupp.single c1u2 (1 : ZMod 2) :
    PureElement 2 3 {1, 2} →₀ ZMod 2) u1c2 = 0 at this
  rw [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne fun h => absurd (congrArg PureElement.gens h) (by decide)] at this
  simp at this

/-! ### Downward points -/

/-- A slice whose point is not upward has no exterior generator. -/
theorem downward_no_gens : ∀ p : PureElement 1 1 ∅, p.gens = ∅ := fun p =>
  Finset.subset_empty.1 (by simpa using p.gens_subset)

/-! ### No strands -/

/-- The algebra without points is the field: one state and one pure element. -/
theorem zero_zero (p : PureElement 0 0 ∅) :
    p.gens = ∅ ∧ p.weight = (fun _ => 0) ∧ p.left = p.right := by
  refine ⟨Finset.subset_empty.1 (by simpa using p.gens_subset), funext fun t => ?_, ?_⟩
  · exact p.support t (by omega)
  · exact Subtype.ext ((Finset.card_eq_zero.1 p.left.card).trans
      (Finset.card_eq_zero.1 p.right.card).symm)

/-! ### Laws of the source in every algebra -/

section Laws

variable {m k : ℕ} {S S' : Finset ℕ}

/-- The differential squares to zero and obeys the Leibniz rule. -/
theorem differential_laws (a b : SliceAlgebra m k S) :
    differential (differential a) = 0 ∧
      differential (a * b) = differential a * b + a * differential b :=
  ⟨SliceAlgebra.differential_differential a, SliceAlgebra.differential_mul a b⟩

/-- The field has two elements, so no signs are needed. -/
theorem add_self_slice (a : SliceAlgebra m k S) : a + a = 0 := ZModModule.add_self a

/-- **The Maslov grading adds up in a product.** -/
theorem maslov_additive {p q r : PureElement m k S} (h : PureElement.mul p q = some r) :
    r.maslov = p.maslov + q.maslov :=
  PureElement.maslov_mul h

/-- **The differential lowers the Maslov grading by one.** -/
theorem maslov_differential {p q : PureElement m k S}
    (h : coeff (differential (basisElem p)) q ≠ 0) : q.maslov = p.maslov - 1 := by
  rw [differential_basisElem, coeff_eq, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hq : PureElement.deriv j p = some q := by
    cases hd : PureElement.deriv j p with
    | none => exact absurd (by simp [hd, ofOption]) hne
    | some u =>
      rw [hd, ofOption, toFinsupp_basisElem] at hne
      exact congrArg some (by_contra fun e => hne (Finsupp.single_eq_of_ne (Ne.symm e)))
  rw [PureElement.deriv, if_pos hj] at hq
  obtain ⟨hW, hJ⟩ : q.weight = SlicePure.raise j p.weight ∧ q.gens = p.gens.erase j := by
    unfold PureElement.ofData at hq
    split at hq <;> cases hq
    exact ⟨rfl, rfl⟩
  have htot : ∀ t, q.totalWeight t = p.totalWeight t := fun t => by
    simp only [PureElement.totalWeight, hW, hJ, Finset.mem_erase, SlicePure.raise]
    by_cases ht : t = j
    · simp [ht, hj]
    · simp [ht]
  simp only [PureElement.maslov, htot, hJ, Finset.card_erase_of_mem hj]
  have : 0 < p.gens.card := Finset.card_pos.2 ⟨j, hj⟩
  omega

/-- On one downward strand every pure element has Maslov grading zero, also a step to the
right, whose Alexander grading is one half. -/
theorem rightStep_downward :
    (∀ p : PureElement 1 1 ∅, p.maslov = 0) ∧
      ∃ p : PureElement 1 1 ∅, p.left.1 = {0} ∧ p.right.1 = {1} ∧ p.weight 1 = 1 ∧
        p.maslov = 0 ∧ p.alexander = 1 / 2 := by
  have hz : ∀ p : PureElement 1 1 ∅, p.maslov = 0 := fun p => by
    have hg : p.gens = ∅ := Finset.subset_empty.1 (p.gens_subset.trans (by simp))
    simp [PureElement.maslov, hg]
  have hc : ∀ t, 2 ≤ t → countFrom ({0} : Finset ℕ) t = 0 ∧ countFrom ({1} : Finset ℕ) t = 0 :=
    fun t ht => ⟨countFrom_of_bound (m := 1) (by simp) ht, countFrom_of_bound (m := 1) (by simp) ht⟩
  refine ⟨hz, ⟨⟨{0}, by decide⟩, ⟨{1}, by decide⟩, fun t => if t = 1 then 1 else 0, ∅, fun t => ?_,
    fun t => ?_, fun t ht => if_neg (by omega), Finset.empty_subset _, ?_⟩,
    rfl, rfl, rfl, hz _, ?_⟩
  · rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
    · decide
    · decide
    · simp [hc t ht, show t ≠ 1 by omega]
  · rw [Int.even_iff]
    rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
    · decide
    · decide
    · simp [hc t ht, show t ≠ 1 by omega]
  · rintro (hclose | ⟨i, j, hij, hj, -, -, hall⟩)
    · refine hclose fun t => ?_
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
      · decide
      · decide
      · simp [hc t ht, hc (t + 1) (by omega)]
    · exact absurd (hall 1 (by omega) (by omega)).2 (by simp)
  · simp [PureElement.alexander, PureElement.totalWeight]

/-- The element `I_x C_i` at an upward point `i`. -/
def genCAt (i : ℕ) (hi : i ∈ S ∩ Finset.Icc 1 m) (x : IdemState m k) : PureElement m k S where
  left := x
  right := x
  weight _ := 0
  gens := {i}
  min_le t := by simp
  parity t := by simp
  support _ _ := rfl
  gens_subset := Finset.singleton_subset_iff.2 hi
  not_vanishes := not_vanishes_zero m x.1

/-- `C_i` is the sum of the `I_x C_i`. -/
theorem genC_eq (i : ℕ) (hi : i ∈ S ∩ Finset.Icc 1 m) :
    (genC i : SliceAlgebra m k S) = ∑ x, basisElem (genCAt i hi x) :=
  Finset.sum_congr rfl fun x _ => pureOf_eq (genCAt i hi x) rfl rfl rfl fun t => by
    simp [PureElement.totalWeight, genCAt, Pi.single_apply]

/-- The exterior generators commute with the whole algebra. -/
theorem genC_comm (i : ℕ) (hi : i ∈ S ∩ Finset.Icc 1 m) (a : SliceAlgebra m k S) :
    genC i * a = a * genC i := by
  suffices h : ∀ p : PureElement m k S, genC i * basisElem p = basisElem p * genC i by
    induction a using induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [mul_add, add_mul, ha, ha']
    | single p r =>
      have h' := h p
      simp only [mul_def, map_smul, LinearMap.smul_apply] at h' ⊢
      rw [h']
  intro p
  rw [genC_eq i hi, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_eq_single p.left (fun x _ hx => basisElem_mul_of_ne _ _ hx) (by simp),
    Finset.sum_eq_single p.right (fun x _ hx => basisElem_mul_of_ne _ _ (Ne.symm hx)) (by simp),
    mul_def, mul_def, mulHom_basisElem, mulHom_basisElem]
  simp [PureElement.mul, genCAt, Finset.union_comm]

/-- In particular with the shifts and the variables. -/
theorem genC_comm_generators (i j : ℕ) (hi : i ∈ S ∩ Finset.Icc 1 m) :
    (genC i * leftShift j : SliceAlgebra m k S) = leftShift j * genC i ∧
      (genC i * rightShift j : SliceAlgebra m k S) = rightShift j * genC i ∧
      (genC i * varU j : SliceAlgebra m k S) = varU j * genC i :=
  ⟨genC_comm i hi _, genC_comm i hi _, genC_comm i hi _⟩

/-- The initial state, the weight and the exterior generators determine a pure element. -/
theorem eq_of_left_of_totalWeight (p q : PureElement m k S) (hl : p.left = q.left)
    (hg : p.gens = q.gens) (hw : ∀ t, p.totalWeight t = q.totalWeight t) : p = q := by
  have hW : p.weight = q.weight := funext fun t => by
    have := hw t
    simp only [PureElement.totalWeight, hg] at this
    omega
  have h : ∀ t, countFrom p.right.1 t = countFrom q.right.1 t := by
    intro t
    induction t with
    | zero => rw [countFrom_zero, countFrom_zero, p.right.card, q.right.card]
    | succ t ih =>
      have e1 := Int.even_iff.1 (p.parity (t + 1))
      have e2 := Int.even_iff.1 (q.parity (t + 1))
      rw [hl, hW] at e1
      have b1 := countFrom_eq_succ_add_ind p.right.1 t
      have b2 := countFrom_eq_succ_add_ind q.right.1 t
      simp only [ind] at b1 b2
      split_ifs at b1 b2 <;> omega
  have hr : p.right.1 = q.right.1 := by
    ext t
    have h1 := countFrom_eq_succ_add_ind p.right.1 t
    have h2 := countFrom_eq_succ_add_ind q.right.1 t
    have a1 := h t
    have a2 := h (t + 1)
    simp only [ind] at h1 h2
    split_ifs at h1 h2 <;> simp_all
  ext1
  exacts [hl, Subtype.ext hr, hW, hg]

/-- A pure element for the upward points `S` is one for every larger set of upward points. -/
def incl (h : S ⊆ S') (p : PureElement m k S) : PureElement m k S' :=
  ⟨p.left, p.right, p.weight, p.gens, p.min_le, p.parity, p.support,
    p.gens_subset.trans (Finset.inter_subset_inter_right h), p.not_vanishes⟩

theorem map_incl_ofData (h : S ⊆ S') (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ)
    (hJ : J ⊆ S ∩ Finset.Icc 1 m) :
    (PureElement.ofData (S := S) x y W J).map (incl h) =
      PureElement.ofData (S := S') x y W J := by
  by_cases hA : PureElement.IsAllowed m S x.1 y.1 W J
  · rw [PureElement.ofData, dif_pos hA, PureElement.ofData,
      dif_pos (show PureElement.IsAllowed m S' x.1 y.1 W J from
        ⟨hA.1, hA.2.1, hA.2.2.1, hJ.trans (Finset.inter_subset_inter_right h), hA.2.2.2.2⟩)]
    rfl
  · rw [PureElement.ofData, dif_neg hA, PureElement.ofData,
      dif_neg (show ¬ PureElement.IsAllowed m S' x.1 y.1 W J from fun e =>
        hA ⟨e.1, e.2.1, e.2.2.1, hJ, e.2.2.2.2⟩)]
    rfl

/-- The algebra of fewer upward points is a differential subalgebra: the inclusion of its pure
elements is injective and respects products and derivatives. -/
theorem incl_hom (h : S ⊆ S') :
    Function.Injective (incl (m := m) (k := k) h) ∧
      (∀ p q : PureElement m k S,
        PureElement.mul (incl h p) (incl h q) = (PureElement.mul p q).map (incl h)) ∧
      ∀ (j : ℕ) (p : PureElement m k S),
        PureElement.deriv j (incl h p) = (PureElement.deriv j p).map (incl h) := by
  refine ⟨fun p q e => ?_, fun p q => ?_, fun j p => ?_⟩
  · ext1
    exacts [congrArg (fun u : PureElement m k S' => u.left) e,
      congrArg (fun u : PureElement m k S' => u.right) e,
      congrArg (fun u : PureElement m k S' => u.weight) e,
      congrArg (fun u : PureElement m k S' => u.gens) e]
  · by_cases hc : p.right = q.left ∧ Disjoint p.gens q.gens
    · rw [PureElement.mul, if_pos (show (incl h p).right = (incl h q).left ∧
          Disjoint (incl h p).gens (incl h q).gens from hc), PureElement.mul, if_pos hc,
        map_incl_ofData h _ _ _ _ (Finset.union_subset p.gens_subset q.gens_subset)]
      rfl
    · rw [PureElement.mul, if_neg (show ¬ ((incl h p).right = (incl h q).left ∧
          Disjoint (incl h p).gens (incl h q).gens) from hc), PureElement.mul, if_neg hc]
      rfl
  · by_cases hc : j ∈ p.gens
    · rw [PureElement.deriv, if_pos (show j ∈ (incl h p).gens from hc), PureElement.deriv,
        if_pos hc, map_incl_ofData h _ _ _ _ ((Finset.erase_subset _ _).trans p.gens_subset)]
      rfl
    · rw [PureElement.deriv, if_neg (show j ∉ (incl h p).gens from hc), PureElement.deriv,
        if_neg hc]
      rfl

/-- `B(m, k, S)` is a differential subalgebra of `B(m, k, S')` for `S ⊆ S'`. -/
theorem exists_inclusion (h : S ⊆ S') :
    ∃ f : SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra m k S', Function.Injective f ∧ f 1 = 1 ∧
      (∀ p, f (basisElem p) = basisElem (incl h p)) ∧
      (∀ a b, f (a * b) = f a * f b) ∧ ∀ a, f (differential a) = differential (f a) := by
  obtain ⟨hi, hm, hd⟩ := incl_hom (m := m) (k := k) h
  let f : SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra m k S' :=
    extend fun p => basisElem (incl h p)
  have hf : ∀ p, f (basisElem p) = basisElem (incl h p) := extend_basisElem _
  have ho : ∀ o : Option (PureElement m k S), f (ofOption o) = ofOption (o.map (incl h)) := by
    rintro (_ | p)
    · exact map_zero f
    · exact hf p
  refine ⟨f, ?_, ?_, hf, fun a b => ?_, fun a => ?_⟩
  · classical
    let g : SliceAlgebra m k S' →ₗ[ZMod 2] SliceAlgebra m k S :=
      extend fun q => if e : ∃ p, incl h p = q then basisElem e.choose else 0
    have hgf : ∀ a, g (f a) = a := fun a => LinearMap.congr_fun (f := g.comp f)
      (g := LinearMap.id) (ext_basisElem fun p => by
        simp only [LinearMap.comp_apply, hf, g, extend_basisElem, LinearMap.id_apply]
        rw [dif_pos ⟨p, rfl⟩, hi (show ∃ q, incl h q = incl h p from ⟨p, rfl⟩).choose_spec]) a
    exact Function.LeftInverse.injective hgf
  · rw [one_def, map_sum, one_def]
    exact Finset.sum_congr rfl fun x _ => hf _
  · induction a using induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, map_add, map_add, add_mul, ha, ha']
    | single p r =>
      induction b using induction_linear with
      | zero => simp
      | add b b' hb hb' => rw [mul_add, map_add, map_add, mul_add, hb, hb']
      | single q r' =>
        simp only [mul_def, map_smul, LinearMap.smul_apply, mulHom_basisElem, hf, ho, hm]
  · induction a using induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, ha, ha']
    | single p r =>
      simp only [map_smul, hf, differential, extend_basisElem, map_sum, ho, hd]
      rfl

/-- The state with every interval occupied. -/
def fullState (m : ℕ) : IdemState m (m + 1) :=
  ⟨Finset.range (m + 1), Finset.mem_powersetCard.2 ⟨subset_rfl, Finset.card_range _⟩⟩

theorem eq_fullState (x : IdemState m (m + 1)) : x = fullState m :=
  Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.1 x.2).1
    (by simp [fullState, x.card]))

/-- The monomial `U_1^{a_0} ⋯ U_m^{a_{m-1}}` with every interval occupied. -/
def fullMonomial (a : Fin m → ℕ) : PureElement m (m + 1) ∅ where
  left := fullState m
  right := fullState m
  weight t := if h : 1 ≤ t ∧ t ≤ m then 2 * a ⟨t - 1, by omega⟩ else 0
  gens := ∅
  min_le t := by simp
  parity t := by
    rw [sub_self, sub_zero]
    split
    · exact_mod_cast even_two_mul _
    · simp
  support t ht := dif_neg (by omega)
  gens_subset := Finset.empty_subset _
  not_vanishes := by
    rintro (h | ⟨i, j, hij, hj, hi, -⟩)
    · exact h (Close.refl _)
    · exact hi (by simp [fullState]; omega)

/-- `B(m, m + 1)` is the polynomial algebra on `U_1, …, U_m`: its pure elements are the
monomials, multiplied by adding exponents; for `m = 1` it is `F[U]`. -/
theorem full_monomials :
    Function.Bijective (fullMonomial (m := m)) ∧
      (∀ a b : Fin m → ℕ,
        basisElem (fullMonomial a) * basisElem (fullMonomial b) =
          basisElem (fullMonomial (a + b))) ∧
      basisElem (fullMonomial (0 : Fin m → ℕ)) = 1 := by
  refine ⟨⟨fun a b e => funext fun i => ?_, fun p => ?_⟩, fun a b => ?_, ?_⟩
  · have := congrFun (congrArg PureElement.weight e) (i + 1)
    simpa [fullMonomial] using this
  · refine ⟨fun i => p.weight (i + 1) / 2, ?_⟩
    ext1
    · exact (eq_fullState _).symm
    · exact (eq_fullState _).symm
    · funext t
      have e := p.parity t
      rw [eq_fullState p.left, eq_fullState p.right, Int.even_iff] at e
      by_cases h : 1 ≤ t ∧ t ≤ m
      · show dite _ _ _ = _
        rw [dif_pos h]
        simp only [show t - 1 + 1 = t by omega]
        omega
      · show dite _ _ _ = _
        rw [dif_neg h, p.support t (by omega)]
    · exact (Finset.subset_empty.1 (by simpa using p.gens_subset)).symm
  · refine basisElem_mul _ _ _ rfl (Finset.disjoint_empty_left _) rfl rfl (fun t => ?_) rfl
    simp only [fullMonomial]
    split <;> simp [mul_add]
  · rw [one_def, Finset.sum_eq_single (fullState m) (fun x _ h => absurd (eq_fullState x) h)
      (by simp)]
    congr 1
    ext1 <;> first | rfl | (funext t; simp [fullMonomial, PureElement.idem])

/-- `B(m, 0)` is the field: its only pure element is the idempotent. -/
theorem empty_state (p q : PureElement m 0 ∅) : p = q := by
  have hst : ∀ x : IdemState m 0, x.1 = ∅ := fun x => Finset.card_eq_zero.1 x.card
  have hW : ∀ u : PureElement m 0 ∅, ∀ t, u.weight t = 0 := by
    intro u t
    by_cases h : 1 ≤ t ∧ t ≤ m
    · have e := u.parity t
      rw [hst u.left, hst u.right, sub_self, sub_zero, Int.even_iff] at e
      by_contra hne
      refine u.not_vanishes (Or.inr ⟨t - 1, t, by omega, h.2, by simp [hst], by simp [hst],
        fun s hs hs' => ?_⟩)
      obtain rfl : s = t := by omega
      exact ⟨by rw [hst u.left, hst u.right], by omega⟩
    · exact u.support t (by omega)
  ext1
  · exact Subtype.ext ((hst _).trans (hst _).symm)
  · exact Subtype.ext ((hst _).trans (hst _).symm)
  · exact funext fun t => (hW p t).trans (hW q t).symm
  · exact (Finset.subset_empty.1 (by simpa using p.gens_subset)).trans
      (Finset.subset_empty.1 (by simpa using q.gens_subset)).symm

end Laws

end SliceAlgebraSanity

end BorderedKnot

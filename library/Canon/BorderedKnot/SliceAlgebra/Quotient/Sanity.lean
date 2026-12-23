/-
Tests of the algebra of a slice as a quotient.
-/
import Canon.BorderedKnot.SliceAlgebra.Quotient
import Canon.Lemmas.BorderedKnot.PureOption
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.ExtendedHomomorphism
import Mathlib.Data.Finset.NoncommProd

/-!
# Tests of the algebra of a slice as a quotient

* `B_0(m, k)`: the product of two parts, the unit, the part between two idempotents, the weights,
  the shifts and the variables, generation by these elements, and the states `{0}`, `{1}` of
  `B_0(1, 1)`, `{0}`, `{1}`, `{2}` of `B_0(2, 1)` and `{0, 2, 3}`, `{1, 2, 3}` of `B_0(4, 3)`.
* `B(m, k)`: which monomials are zero, the grading by weights, when nothing is divided out, the
  field `B(m, 0)`, the polynomial ring `B(m, m + 1)`, and the monomials of `B(2, 1)` at its three
  states.  The first state and the weight determine a homogeneous element.
* `B(m, k, S)`: it contains `B(m, k)`, the `C_j` are central with square zero, and the differential
  is the only derivation that vanishes on `B(m, k)` and sends `C_j` to `U_j`.  The `C_j` are
  adjoined freely.  The pure elements are a basis.  For `j ∈ S` the shifts `R_j`, `L_j` and `C_j`
  have Maslov degree minus one and `U_j` has degree minus two.
* The isomorphism with `BorderedKnot.SliceAlgebra` matches idempotents, shifts, variables, exterior
  generators and differentials.
-/

namespace ComparisonTheorems.SliceAlgebra

namespace QuotientSanity

open BorderedKnot BorderedKnot.SliceState MvPolynomial

variable {m k : ℕ} {S : Finset ℕ}

/-! ### The algebra `B_0(m, k)` -/

/-- Parts at consecutive pairs of states multiply with the monomial `g^{x,y,z}`, whose exponents
make the weights add up. -/
theorem product_of_parts {x y z : IdemState m k} {g : Finset.Icc 1 m →₀ ℕ}
    (h : ∀ i, (g i : ℚ) = relativeWeight x y i + relativeWeight y z i - relativeWeight x z i)
    (p q : VarRing m) : phi x y p * phi y z q = phi x z (p * q * monomial g 1) := by
  obtain rfl : g = productExponent x y z := Finsupp.ext fun i => by
    have := (h i).trans (productExponent_apply x y z i).symm
    exact_mod_cast this
  exact phi_mul_phi x y z p q

/-- Parts whose states do not meet have product zero. -/
theorem product_of_parts_apart {x y y' z : IdemState m k} (h : y ≠ y') (p q : VarRing m) :
    phi x y p * phi y' z q = 0 := by
  refine PairSum.ext fun a c => ?_
  rw [PairSum.mul_apply, PairSum.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = y
  · subst hb; simp [phi_apply, h]
  · simp [phi_apply, hb]

/-- The unit is the sum of the idempotents. -/
theorem one_eq_sum_idempotents : (1 : PairSum m k) = ∑ x, phi x x 1 := by
  refine PairSum.ext fun x y => ?_
  rw [PairSum.one_apply, PairSum.sum_apply]
  simp only [phi_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, Finset.sum_eq_zero fun z _ => if_neg fun h' => h (h'.1.trans h'.2.symm)]

/-- `I_x a I_y` is the part of `a` at `(x, y)`. -/
theorem idempotent_mul_mul_idempotent (x y : IdemState m k) (a : PairSum m k) :
    phi x x 1 * a * phi y y 1 = phi x y (a x y) := by
  have e : a = ∑ u, ∑ v, phi u v (a u v) := PairSum.eq_sum_single a
  conv_lhs => rw [e]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single x (fun u _ hu => by
      simp only [Finset.mul_sum, product_of_parts_apart hu.symm, Finset.sum_const_zero, zero_mul])
      (by simp),
    Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single y (fun v _ hv => by
      rw [phi_mul_phi, product_of_parts_apart hv]) (by simp), phi_mul_phi, phi_mul_phi,
    productExponent_left, productExponent_right]
  simp

/-- `φ^{x,y}` identifies the polynomial ring with the part of the algebra between `I_x` and
`I_y`. -/
theorem phi_bijOn (x y : IdemState m k) :
    Set.BijOn (phi x y) Set.univ {a | phi x x 1 * a * phi y y 1 = a} := by
  refine ⟨fun p _ => ?_, fun p _ q _ hpq => ?_, fun a ha => ⟨a x y, Set.mem_univ _, ?_⟩⟩
  · exact (idempotent_mul_mul_idempotent x y _).trans (by rw [phi_apply, if_pos ⟨rfl, rfl⟩])
  · simpa [phi_apply] using congrFun (congrFun hpq x) y
  · exact (idempotent_mul_mul_idempotent x y a).symm.trans ha

/-- `φ^{x,y}(U^t)` is homogeneous of weight `w^{x,y} + t`, and of no other weight. -/
theorem phi_monomial_mem_weightPart (x y : IdemState m k) (t : Finset.Icc 1 m →₀ ℕ)
    (w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) :
    phi x y (monomial t 1) ∈ (PairAlgebra m k).2.1 w ↔
      ∀ i, (w i : ℚ) = relativeWeight x y i + t i := by
  constructor
  · intro h i
    refine h x y t ?_ i
    rw [phi_apply, if_pos ⟨rfl, rfl⟩, mem_support_iff, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  · intro h x' y' u hu i
    rw [phi_apply] at hu
    split_ifs at hu with hxy
    · obtain rfl : u = t := by simpa using support_monomial_subset hu
      rw [hxy.1, hxy.2, h i]
    · simp at hu

/-! ### Shifts and variables -/

/-- A state with `j` in the place of `j - 1`. -/
theorem exists_shifted {x : IdemState m k} {j : Finset.Icc 1 m} (h : (j : ℕ) - 1 ∈ x.1)
    (h' : (j : ℕ) ∉ x.1) : ∃ y : IdemState m k, y.1 = insert (j : ℕ) (x.1.erase (j - 1)) := by
  refine ⟨⟨_, Finset.mem_powersetCard.2 ⟨Finset.insert_subset ?_ ((Finset.erase_subset _ _).trans
    (Finset.mem_powersetCard.1 x.2).1), ?_⟩⟩, rfl⟩
  · have := Finset.mem_Icc.1 j.2
    exact Finset.mem_range.2 (by omega)
  · rw [Finset.card_insert_of_notMem fun hj => h' (Finset.mem_of_mem_erase hj),
      Finset.card_erase_add_one h, x.card]

/-- The right shift leads from a state with `j - 1` and without `j` to the one with `j` in its
place, and the left shift leads back. -/
theorem idempotent_mul_shift {x y : IdemState m k} {j : Finset.Icc 1 m}
    (h : (j : ℕ) - 1 ∈ x.1) (h' : (j : ℕ) ∉ x.1)
    (hy : y.1 = insert (j : ℕ) (x.1.erase (j - 1))) :
    phi x x 1 * rightShift j = phi x y 1 ∧ phi y y 1 * leftShift j = phi y x 1 := by
  constructor
  · rw [phi_mul_rightShift x ⟨h, h', hy⟩, productExponent_left]
    simp
  · rw [phi_mul_leftShift y ⟨h, h', hy⟩, productExponent_left]
    simp

/-- The right shift vanishes at all states but those with `j - 1` and without `j`. -/
theorem idempotent_mul_rightShift_eq_zero {x : IdemState m k} {j : Finset.Icc 1 m}
    (h : ¬ ((j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1)) : phi x x 1 * rightShift j = 0 := by
  rw [phi_mul_of_row (z := x) (q := 0) fun w => ?_]
  · simp
  · rw [rightShift_apply, if_neg fun h' => h ⟨h'.1, h'.2.1⟩, ite_self]

/-- The left shift vanishes at all states but those with `j` and without `j - 1`. -/
theorem idempotent_mul_leftShift_eq_zero {y : IdemState m k} {j : Finset.Icc 1 m}
    (h : ¬ ((j : ℕ) ∈ y.1 ∧ (j : ℕ) - 1 ∉ y.1)) : phi y y 1 * leftShift j = 0 := by
  rw [phi_mul_of_row (z := y) (q := 0) fun w => ?_]
  · simp
  · rw [leftShift_apply, if_neg fun h' => h ?_, ite_self]
    have hj := Finset.mem_Icc.1 j.2
    rw [h'.2.2]
    exact ⟨Finset.mem_insert_self _ _, fun hm => by
      rcases Finset.mem_insert.1 hm with e | hm
      · omega
      · exact Finset.notMem_erase _ _ hm⟩

/-- A step and the step back cross the position `j` once. -/
theorem productExponent_back {x y : IdemState m k} {j : Finset.Icc 1 m} (h : (j : ℕ) - 1 ∈ x.1)
    (h' : (j : ℕ) ∉ x.1) (hy : y.1 = insert (j : ℕ) (x.1.erase (j - 1))) :
    productExponent x y x = Finsupp.single j 1 := by
  ext i
  have e := two_mul_productExponent x y x i
  have hj := Finset.mem_Icc.1 j.2
  have hij : j = i ↔ (i : ℕ) = j := ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩
  rw [hy, countFrom_move h h', abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at e
  rw [Finsupp.single_apply, if_congr hij rfl rfl]
  split_ifs at e ⊢ <;> omega

/-- At a state with `j - 1` and without `j`, the right shift and the left shift back give `U_j`. -/
theorem rightShift_mul_leftShift {x : IdemState m k} {j : Finset.Icc 1 m} (h : (j : ℕ) - 1 ∈ x.1)
    (h' : (j : ℕ) ∉ x.1) : phi x x 1 * rightShift j * leftShift j = phi x x 1 * varU j := by
  obtain ⟨y, hy⟩ := exists_shifted h h'
  rw [(idempotent_mul_shift h h' hy).1, phi_mul_leftShift x ⟨h, h', hy⟩,
    productExponent_back h h' hy, phi_mul_varU, one_mul]
  rfl

/-- The variables are central, and multiply the parts of an element. -/
theorem varU_mul (j : Finset.Icc 1 m) (a : PairSum m k) :
    varU j * a = a * varU j ∧ varU j * a = (X j : VarRing m) • a := by
  rw [varU_eq_algebraMap]
  exact ⟨Algebra.commutes _ _, (Algebra.smul_def _ _).symm⟩

/-- No part is zero. -/
theorem phi_one_ne_zero (x y : IdemState m k) : phi x y 1 ≠ 0 := fun h => by
  have := congrFun (congrFun h x) y
  rw [phi_apply, if_pos ⟨rfl, rfl⟩, PairSum.zero_apply] at this
  exact one_ne_zero this

/-- The states `{0}` and `{1}` of `B_0(1, 1)`: the shifts between them and their products. -/
theorem shifts_one_one {x y : IdemState 1 1} (hx : x.1 = {0}) (hy : y.1 = {1})
    (j : Finset.Icc 1 1) :
    phi x x 1 * rightShift j = phi x y 1 ∧ phi y y 1 * rightShift j = 0 ∧
      phi y y 1 * leftShift j = phi y x 1 ∧ phi x x 1 * leftShift j = 0 ∧
        phi x y 1 * phi y x 1 = phi x x (X j) ∧ phi y x 1 * phi x y 1 = phi y y (X j) := by
  have hj : (j : ℕ) = 1 := by have := Finset.mem_Icc.1 j.2; omega
  have h : (j : ℕ) - 1 ∈ x.1 := by simp [hx, hj]
  have h' : (j : ℕ) ∉ x.1 := by simp [hx, hj]
  have hxy : y.1 = insert (j : ℕ) (x.1.erase (j - 1)) := by rw [hx, hy, hj]; decide
  have e : productExponent y x y = Finsupp.single j 1 := Finsupp.ext fun i => by
    have e1 := two_mul_productExponent y x y i
    have e2 := two_mul_productExponent x y x i
    rw [productExponent_back h h' hxy] at e2
    simp only [sub_self, abs_zero, sub_zero, abs_sub_comm (countFrom y.1 i)] at e1 e2
    omega
  refine ⟨(idempotent_mul_shift h h' hxy).1, idempotent_mul_rightShift_eq_zero fun a => a.2 ?_,
    (idempotent_mul_shift h h' hxy).2, idempotent_mul_leftShift_eq_zero fun a => a.2 h, ?_, ?_⟩
  · simp [hy, hj]
  · rw [phi_mul_phi, productExponent_back h h' hxy, one_mul, one_mul]
    rfl
  · rw [phi_mul_phi, e, one_mul, one_mul]
    rfl

/-- The states `{0, 2, 3}` and `{1, 2, 3}` of `B_0(4, 3)`: the shifts between them, and the variable
that they multiply to. -/
theorem shifts_four_three {x y : IdemState 4 3} {j : Finset.Icc 1 4} (hx : x.1 = {0, 2, 3})
    (hy : y.1 = {1, 2, 3}) (hj : (j : ℕ) = 1) :
    phi x x 1 * rightShift j * phi y y 1 ≠ 0 ∧ phi y y 1 * leftShift j * phi x x 1 ≠ 0 ∧
      phi x x 1 * rightShift j * leftShift j = phi x x 1 * varU j := by
  have h : (j : ℕ) - 1 ∈ x.1 := by simp [hx, hj]
  have h' : (j : ℕ) ∉ x.1 := by simp [hx, hj]
  have hxy : y.1 = insert (j : ℕ) (x.1.erase (j - 1)) := by rw [hx, hy, hj]; decide
  refine ⟨?_, ?_, rightShift_mul_leftShift h h'⟩
  · rw [(idempotent_mul_shift h h' hxy).1, phi_mul_phi, productExponent_right]
    simpa using phi_one_ne_zero x y
  · rw [(idempotent_mul_shift h h' hxy).2, phi_mul_phi, productExponent_right]
    simpa using phi_one_ne_zero y x

/-- In `B_0(1, 1)` the elements between `{0}` and `{1}` have half-integral weights: the weight of a
shift is one half. -/
theorem weight_of_shift {x y : IdemState 1 1} (hx : x.1 = {0}) (hy : y.1 = {1})
    (w : Finset.Icc 1 1 → AddSubgroup.zmultiples (1 / 2 : ℚ)) :
    phi x y 1 ∈ (PairAlgebra 1 1).2.1 w ↔ ∀ i, (w i : ℚ) = 1 / 2 := by
  refine (phi_monomial_mem_weightPart x y 0 w).trans (forall_congr' fun i => ?_)
  have hi : (i : ℕ) = 1 := by have := Finset.mem_Icc.1 i.2; omega
  have h1 : weight x 1 = 0 := by rw [weight, hx]; decide
  have h2 : weight y 1 = 1 := by rw [weight, hy]; decide
  rw [relativeWeight, hi, h1, h2]
  norm_num

/-- In `B_0(2, 1)` the way from `{0}` over `{1}` to `{2}` crosses each point once, and the way from
`{0}` over `{2}` to `{1}` crosses the second point there and back. -/
theorem productExponent_two_one {x y z : IdemState 2 1} (hx : x.1 = {0}) (hy : y.1 = {1})
    (hz : z.1 = {2}) (i : Finset.Icc 1 2) :
    productExponent x y z i = 0 ∧ productExponent x z y i = if (i : ℕ) = 2 then 1 else 0 := by
  have h1 := two_mul_productExponent x y z i
  have h2 := two_mul_productExponent x z y i
  have h3 : ∀ t ∈ Finset.Icc 1 2, countFrom {0} t = 0 ∧ countFrom {2} t = 1 ∧
      countFrom {1} t = if t = 2 then 0 else 1 := by decide
  obtain ⟨h4, h5, h6⟩ := h3 i i.2
  rw [hx, hy, hz, h4, h5, h6] at h1 h2
  split_ifs at h1 h2 ⊢ <;> norm_num at h1 h2 <;> omega

/-- The shifts `R_j` and `L_j` are homogeneous with weight one half at `j`, and `U_j` with weight
one at `j`. -/
theorem weight_of_generators (j : Finset.Icc 1 m)
    (w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) :
    ((∀ i, (w i : ℚ) = if i = j then 1 / 2 else 0) →
        rightShift j ∈ (PairAlgebra m k).2.1 w ∧ leftShift j ∈ (PairAlgebra m k).2.1 w) ∧
      ((∀ i, (w i : ℚ) = if i = j then 1 else 0) → varU j ∈ (PairAlgebra m k).2.1 w) := by
  refine ⟨fun hw => ⟨fun x y t ht i => ?_, fun y x t ht i => ?_⟩, fun hw x y t ht i => ?_⟩
  · rw [rightShift_apply] at ht
    split_ifs at ht with h
    · obtain rfl : t = 0 := by simpa [support_one] using ht
      rw [hw, (relativeWeight_shift h i).1]
      simp
    · simp at ht
  · rw [leftShift_apply] at ht
    split_ifs at ht with h
    · obtain rfl : t = 0 := by simpa [support_one] using ht
      rw [hw, (relativeWeight_shift h i).2]
      simp
    · simp at ht
  · rw [varU_apply] at ht
    split_ifs at ht with h
    · subst h
      obtain rfl : t = Finsupp.single j 1 := by simpa [support_X] using ht
      rw [hw, relativeWeight_self, Finsupp.single_apply]
      simp [eq_comm]
    · simp at ht

/-! ### Generation of `B_0(m, k)` -/

/-- If some count of `x` is smaller than that of `y`, then an element of `x` can move to the right
towards `y`. -/
theorem exists_step {x y : IdemState m k} {t : ℕ} (h : countFrom x.1 t < countFrom y.1 t) :
    ∃ j : Finset.Icc 1 m, (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧
      countFrom x.1 j < countFrom y.1 j := by
  have mono : ∀ (z : IdemState m k) (i j : ℕ), i ≤ j → countFrom z.1 j ≤ countFrom z.1 i :=
    fun z i j hij => by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact (countFrom_step _ _).1.trans ih
  have hm : ∀ t, countFrom x.1 t < countFrom y.1 t → t ≤ m := fun t h => by
    by_contra h'
    rw [countFrom_of_bound x.le (by omega), countFrom_of_bound y.le (by omega)] at h
    omega
  obtain ⟨u, hu, hlast⟩ : ∃ u, countFrom x.1 u < countFrom y.1 u ∧
      ¬ countFrom x.1 (u + 1) < countFrom y.1 (u + 1) := by
    by_contra hc
    push Not at hc
    have : ∀ n, countFrom x.1 (t + n) < countFrom y.1 (t + n) := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => exact hc _ ih
    have := hm _ (this (m + 1))
    omega
  have hex : ∃ a, countFrom x.1 a = countFrom x.1 u := ⟨u, rfl⟩
  have ha := Nat.find_spec hex
  have hau := Nat.find_min' hex rfl
  have hmin : ∀ b, b < Nat.find hex → countFrom x.1 b ≠ countFrom x.1 u := fun b => Nat.find_min hex
  generalize Nat.find hex = a at ha hau hmin
  have ha1 : 1 ≤ a := by
    by_contra h0
    obtain rfl : a = 0 := by omega
    have := mono y 0 u (Nat.zero_le _)
    rw [countFrom_zero, x.card] at ha
    rw [countFrom_zero, y.card] at this
    omega
  have hya := mono y a u hau
  have hxu := countFrom_step x.1 u
  have hyu := countFrom_step y.1 u
  refine ⟨⟨a, Finset.mem_Icc.2 ⟨ha1, hau.trans (hm u hu)⟩⟩, ?_, ?_, by simp only; omega⟩
  · have h1 := hmin (a - 1) (by omega)
    have h2 := countFrom_step x.1 (a - 1)
    have h3 := mono x (a - 1) u (by omega)
    rw [mem_iff_countFrom]
    simp only [show a - 1 + 1 = a by omega] at h2 ⊢
    omega
  · rw [mem_iff_countFrom]
    have h1 := mono x a (a + 1) (by omega)
    have h2 := mono x (a + 1) (u + 1) (by omega)
    simp only
    omega

/-- No variable appears in a product along a way on which the distances of the counts add up. -/
theorem phi_eq_mul {x y z : IdemState m k} (h : ∀ t, |countFrom x.1 t - countFrom y.1 t| +
    |countFrom y.1 t - countFrom z.1 t| = |countFrom x.1 t - countFrom z.1 t|) :
    phi x z 1 = phi x y 1 * phi y z 1 := by
  have : productExponent x y z = 0 := Finsupp.ext fun i => by
    have := two_mul_productExponent x y z i
    have := h i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  rw [phi_mul_phi, this]
  simp

/-- `B_0(m, k)` is generated by the idempotents, the shifts and the variables. -/
theorem closure_shifts (m k : ℕ) : Subring.closure (Set.range (fun x => phi x x 1) ∪
    (Set.range rightShift ∪ Set.range leftShift ∪ Set.range varU) : Set (PairSum m k)) = ⊤ := by
  generalize hA : Subring.closure (Set.range (fun x => phi x x 1) ∪
    (Set.range rightShift ∪ Set.range leftShift ∪ Set.range varU) : Set (PairSum m k)) = A
  have hI : ∀ x, phi x x 1 ∈ A := fun x => hA ▸ Subring.subset_closure (Or.inl ⟨x, rfl⟩)
  have hR : ∀ j, rightShift j ∈ A := fun j =>
    hA ▸ Subring.subset_closure (Or.inr (Or.inl (Or.inl ⟨j, rfl⟩)))
  have hL : ∀ j, leftShift j ∈ A := fun j =>
    hA ▸ Subring.subset_closure (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hU : ∀ j, varU j ∈ A := fun j => hA ▸ Subring.subset_closure (Or.inr (Or.inr ⟨j, rfl⟩))
  have h1 : ∀ n, ∀ x y : IdemState m k, ∑ t ∈ Finset.range (m + 1),
      (countFrom x.1 t - countFrom y.1 t).natAbs = n → phi x y 1 ∈ A := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hn
      have hlt : ∀ (u v : IdemState m k) (j : Finset.Icc 1 m),
          (∀ t, |countFrom x.1 t - countFrom y.1 t| = |countFrom u.1 t - countFrom v.1 t| +
            if t = j then 1 else 0) →
          ∑ t ∈ Finset.range (m + 1), (countFrom u.1 t - countFrom v.1 t).natAbs < n :=
        fun u v j h => by
          rw [← hn]
          refine Finset.sum_lt_sum (fun t _ => ?_) ⟨j, ?_, ?_⟩
          · have := h t
            simp only [abs_eq_max_neg] at this
            split_ifs at this <;> omega
          · have := Finset.mem_Icc.1 j.2
            exact Finset.mem_range.2 (by omega)
          · have := h j
            rw [if_pos rfl] at this
            simp only [abs_eq_max_neg] at this
            omega
      have hmove : ∀ {x y : IdemState m k} {j : Finset.Icc 1 m}, (j : ℕ) - 1 ∈ x.1 → (j : ℕ) ∉ x.1 →
          y.1 = insert (j : ℕ) (x.1.erase (j - 1)) →
            ∀ t, countFrom y.1 t = countFrom x.1 t + if t = j then 1 else 0 := by
        intro x y j h h' hy t
        have := Finset.mem_Icc.1 j.2
        rw [hy, countFrom_move h h']
        split_ifs <;> omega
      by_cases hxy : x = y
      · exact hxy ▸ hI x
      obtain ⟨t, ht⟩ : ∃ t, countFrom x.1 t ≠ countFrom y.1 t := by
        by_contra h
        push Not at h
        exact hxy (Subtype.ext (eq_of_countFrom_eq h))
      rcases lt_or_gt_of_ne ht with ht | ht
      · obtain ⟨j, h1, h2, h3⟩ := exists_step ht
        obtain ⟨z, hz⟩ := exists_shifted h1 h2
        have hc := hmove h1 h2 hz
        have hd : ∀ t, |countFrom x.1 t - countFrom y.1 t| = |countFrom z.1 t - countFrom y.1 t| +
            if t = j then 1 else 0 := fun t => by
          rw [hc]
          split_ifs with h
          · subst h
            simp only [abs_eq_max_neg]
            omega
          · simp
        rw [phi_eq_mul (y := z) fun t => by
          rw [hd, hc, sub_add_cancel_left, abs_neg, add_comm]
          split_ifs <;> simp]
        refine A.mul_mem ?_ (ih _ (hlt z y j hd) _ _ rfl)
        exact (idempotent_mul_shift h1 h2 hz).1 ▸ A.mul_mem (hI x) (hR j)
      · obtain ⟨j, h1, h2, h3⟩ := exists_step ht
        obtain ⟨z, hz⟩ := exists_shifted h1 h2
        have hc := hmove h1 h2 hz
        have hd : ∀ t, |countFrom x.1 t - countFrom y.1 t| = |countFrom x.1 t - countFrom z.1 t| +
            if t = j then 1 else 0 := fun t => by
          rw [hc]
          split_ifs with h
          · subst h
            simp only [abs_eq_max_neg]
            omega
          · simp
        rw [phi_eq_mul (y := z) fun t => by
          rw [hd, hc, add_sub_cancel_left]
          split_ifs <;> simp]
        refine A.mul_mem (ih _ (hlt x z j hd) _ _ rfl) ?_
        exact (idempotent_mul_shift h1 h2 hz).2 ▸ A.mul_mem (hI z) (hL j)
  have h2 : ∀ (x : IdemState m k) (p : VarRing m), phi x x p ∈ A := fun x p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
      · rw [map_zero, map_zero]; exact A.zero_mem
      · rw [map_one]; exact hI x
    | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
    | mul_X p j hp =>
      have := A.mul_mem hp (A.mul_mem (hI x) (hU j))
      rw [phi_mul_varU, phi_mul_phi, productExponent_left] at this
      simpa using this
  rw [eq_top_iff]
  intro a _
  have e : a = ∑ x, ∑ y, phi x y (a x y) := PairSum.eq_sum_single a
  rw [e]
  refine A.sum_mem fun x _ => A.sum_mem fun y _ => ?_
  have := A.mul_mem (h2 x (a x y)) (h1 _ x y rfl)
  rw [phi_mul_phi, productExponent_left] at this
  simpa using this

/-! ### The algebra `B(m, k)` -/

/-- A monomial is zero in `B(m, k)` if its two states are too far apart, or if the variables of an
interval between places without common elements divide it. -/
theorem toReduced_phi_eq_zero_iff (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) :
    toReduced (phi x y (monomial e 1)) = 0 ↔ Vanishes m x.1 y.1 (doubledWeight x y e) := by
  refine ⟨fun h => ?_, fun h => mk'_eq_zero_of_mem (phi_monomial_mem h)⟩
  have h1 := congrArg (reducedHom m k ∅) h
  rw [reducedHom_toReduced, pairHom_phi, entryHom_monomial, map_zero, monomialValue] at h1
  rw [← (isAdmissible_doubledWeight (S := ∅) x y e (Finset.empty_subset _)).ofData_eq_none_iff]
  by_contra hn
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hn
  rw [hp] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1)

/-- At a state `x`, a monomial is zero in `B(m, k)` exactly when it contains all variables between
two places that are not in `x`. -/
theorem toReduced_phi_self_eq_zero_iff (x : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) :
    toReduced (phi x x (monomial e 1)) = 0 ↔ ∃ i j, i < j ∧ j ≤ m ∧ i ∉ x.1 ∧ j ∉ x.1 ∧
      ∀ t : Finset.Icc 1 m, i < t → t ≤ j → e t ≠ 0 := by
  rw [toReduced_phi_eq_zero_iff]
  constructor
  · rintro (h | ⟨i, j, hij, hjm, hi, hj, h⟩)
    · exact absurd (Close.refl _) h
    · rw [Finset.inter_self] at hi hj
      refine ⟨i, j, hij, hjm, hi, hj, fun t h1 h2 h0 => ?_⟩
      have := (h t h1 h2).2
      simp [doubledWeight, h0] at this
  · rintro ⟨i, j, hij, hjm, hi, hj, h⟩
    refine Or.inr ⟨i, j, hij, hjm, by rwa [Finset.inter_self], by rwa [Finset.inter_self],
      fun t h1 h2 => ⟨rfl, ?_⟩⟩
    have ht : t ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have := h ⟨t, ht⟩ h1 h2
    simp only [doubledWeight, dif_pos ht]
    omega

/-- The relations divide something out exactly when two neighbouring places can be free. -/
theorem toReduced_injective_iff :
    Function.Injective (toReduced (m := m) (k := k)) ↔ m ≤ k := by
  constructor
  · intro h
    by_contra hk
    let x : IdemState m k := ⟨Finset.range k, Finset.mem_powersetCard.2
      ⟨Finset.range_subset_range.2 (by omega), Finset.card_range k⟩⟩
    let j : Finset.Icc 1 m := ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    have h0 : toReduced (phi x x 1 * varU j) = 0 := mk'_eq_zero_of_mem
      (TwoSidedIdeal.subset_span (Or.inr ⟨x, j, by simp [x, j], by simp [x, j], rfl⟩))
    have h1 := congrFun (congrFun ((map_eq_zero_iff _ h).1 h0) x) x
    rw [phi_mul_varU, phi_apply, if_pos ⟨rfl, rfl⟩] at h1
    exact X_ne_zero _ h1
  · intro h
    have key : ∀ (x : IdemState m k) {i j : ℕ}, i < j → j ≤ m → i ∉ x.1 → j ∉ x.1 → False := by
      intro x i j hij hj hi hj'
      have h1 : insert i (insert j x.1) ⊆ Finset.range (m + 1) :=
        Finset.insert_subset (Finset.mem_range.2 (by omega)) (Finset.insert_subset
          (Finset.mem_range.2 (by omega)) (Finset.mem_powersetCard.1 x.2).1)
      have h2 := Finset.card_le_card h1
      rw [Finset.card_insert_of_notMem (by simp [hi, hij.ne]), Finset.card_insert_of_notMem hj',
        x.card, Finset.card_range] at h2
      omega
    have hbot : relationIdeal m k = ⊥ := by
      rw [relationIdeal, eq_bot_iff, TwoSidedIdeal.span_le]
      rintro a (⟨i, j, h, h'⟩ | ⟨x, j, h, h', rfl⟩)
      · refine (TwoSidedIdeal.mem_bot _).2 ?_
        have hi := Finset.mem_Icc.1 i.2
        have hj := Finset.mem_Icc.1 j.2
        rcases h' with rfl | rfl
        · refine PairSum.ext fun x z => Finset.sum_eq_zero fun y _ => ?_
          rw [leftShift_apply, leftShift_apply]
          split_ifs with h1 h2
          · refine (key y (i := i - 1) (j := j) (by omega) hj.2 ?_ h1.2.1).elim
            rw [h2.2.2]
            simp
            omega
          all_goals simp
        · refine PairSum.ext fun x z => Finset.sum_eq_zero fun y _ => ?_
          rw [rightShift_apply, rightShift_apply]
          split_ifs with h1 h2
          · refine (key y (i := i - 1) (j := j) (by omega) hj.2 ?_ h2.2.1).elim
            rw [h1.2.2]
            simp
            omega
          all_goals simp
      · have hj := Finset.mem_Icc.1 j.2
        exact (key x (by omega) hj.2 h h').elim
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : a ∈ relationIdeal m k := (relationIdeal m k).ringCon.eq.1 ha
    rwa [hbot, TwoSidedIdeal.mem_bot] at h1

/-- With a single state, `B_0(m, k)` is the polynomial ring in the `U_j`. -/
theorem algebraMap_bijective (x : IdemState m k) (h : ∀ y, y = x) :
    Function.Bijective (algebraMap (VarRing m) (PairSum m k)) := by
  have h1 : ∀ p : VarRing m, algebraMap (VarRing m) (PairSum m k) p = phi x x p := fun p => by
    refine PairSum.ext fun y z => ?_
    rw [Algebra.algebraMap_eq_smul_one, PairSum.smul_apply, PairSum.one_apply, phi_apply, h y, h z]
    simp
  constructor
  · intro p q hpq
    rw [h1, h1] at hpq
    simpa [phi_apply] using congrFun (congrFun hpq x) x
  · intro a
    refine ⟨a x x, PairSum.ext fun y z => ?_⟩
    rw [h1, phi_apply, h y, h z, if_pos ⟨rfl, rfl⟩]

/-- With every place occupied, `B(m, m + 1)` is the polynomial ring in the `U_j`. -/
theorem exists_ringEquiv_full (m : ℕ) :
    ∃ e : MvPolynomial (Finset.Icc 1 m) (ZMod 2) ≃+* ReducedAlgebra m (m + 1),
      ∀ j, e (X j) = toReduced (varU j) := by
  have h := algebraMap_bijective (m := m) (k := m + 1) ⟨Finset.range (m + 1), by simp⟩ fun y =>
    Subtype.ext (Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.1 y.2).1
      (by rw [y.card, Finset.card_range]))
  refine ⟨RingEquiv.ofBijective (toReduced.comp (algebraMap (VarRing m) (PairSum m (m + 1))))
    ⟨(toReduced_injective_iff.2 m.le_succ).comp h.1, (RingCon.mk'_surjective _).comp h.2⟩,
    fun j => congrArg toReduced (varU_eq_algebraMap j).symm⟩

/-- With no place occupied, `B(m, 0)` is the field with two elements. -/
theorem exists_ringEquiv_empty (m : ℕ) : Nonempty (ZMod 2 ≃+* ReducedAlgebra m 0) := by
  let x : IdemState m 0 := ⟨∅, by simp⟩
  have hx : ∀ y, y = x := fun y => Subtype.ext (Finset.card_eq_zero.1 y.card)
  have h := algebraMap_bijective x hx
  have h1 : (1 : PairSum m 0) = phi x x 1 := by
    rw [one_eq_sum_idempotents, Fintype.sum_eq_single x fun y hy => absurd (hx y) hy]
  have hU : ∀ j, toReduced (varU j : PairSum m 0) = 0 := fun j => by
    rw [← one_mul (varU j), h1]
    exact mk'_eq_zero_of_mem (TwoSidedIdeal.subset_span (Or.inr ⟨x, j, by simp [x], by simp [x],
      rfl⟩))
  have : Nontrivial (ReducedAlgebra m 0) := by
    refine ⟨1, 0, fun h0 => ?_⟩
    have h2 : toReduced (phi x x (monomial 0 1)) = 0 := (congrArg toReduced h1.symm).trans h0
    obtain ⟨i, j, hij, hjm, -, -, h3⟩ := (toReduced_phi_self_eq_zero_iff x 0).1 h2
    exact h3 ⟨j, Finset.mem_Icc.2 ⟨by omega, hjm⟩⟩ hij le_rfl rfl
  let f := (toReduced.comp (algebraMap (VarRing m) (PairSum m 0))).comp C
  refine ⟨RingEquiv.ofBijective f ⟨f.injective, fun b => ?_⟩⟩
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective _ b
  obtain ⟨p, rfl⟩ := h.2 a
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨c, rfl⟩
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    exact ⟨c + d, by rw [map_add, hc, hd, map_add, map_add]⟩
  | mul_X p j _ => exact ⟨0, by rw [map_zero, map_mul, map_mul, ← varU_eq_algebraMap, hU, mul_zero]⟩

/-- The variable `U_1` is zero in `B(1, 0)`, and in `B(1, 1)` it is not zero at either state. -/
theorem varU_one (j : Finset.Icc 1 1) : toReduced (varU j : PairSum 1 0) = 0 ∧
    ∀ x : IdemState 1 1, toReduced (phi x x 1 * varU j) ≠ 0 := by
  constructor
  · let x : IdemState 1 0 := ⟨∅, by simp⟩
    have h : varU j = phi x x 1 * varU j := by
      rw [phi_mul_varU, varU, Fintype.sum_eq_single x fun y hy =>
        absurd (Subtype.ext (Finset.card_eq_zero.1 y.card)) hy]
    rw [h]
    exact mk'_eq_zero_of_mem (TwoSidedIdeal.subset_span (Or.inr ⟨x, j, by simp [x], by simp [x],
      rfl⟩))
  · intro x h
    have h1 := toReduced_injective_iff.2 le_rfl (h.trans (map_zero _).symm)
    rw [phi_mul_varU] at h1
    have h2 := congrFun (congrFun h1 x) x
    rw [phi_apply, if_pos ⟨rfl, rfl⟩] at h2
    exact X_ne_zero _ h2

/-- The monomials of `B(2, 1)` at its three states. -/
theorem monomials_two_one {x y z : IdemState 2 1} (hx : x.1 = {0}) (hy : y.1 = {1})
    (hz : z.1 = {2}) (e : Finset.Icc 1 2 →₀ ℕ) {i j : Finset.Icc 1 2} (hi : (i : ℕ) = 1)
    (hj : (j : ℕ) = 2) :
    (toReduced (phi x x (monomial e 1)) = 0 ↔ e j ≠ 0) ∧
      (toReduced (phi y y (monomial e 1)) = 0 ↔ e i ≠ 0 ∧ e j ≠ 0) ∧
        (toReduced (phi z z (monomial e 1)) = 0 ↔ e i ≠ 0) := by
  have hij : ∀ t : Finset.Icc 1 2, t = i ∨ t = j := fun t => by
    have := Finset.mem_Icc.1 t.2
    rcases (show (t : ℕ) = 1 ∨ (t : ℕ) = 2 by omega) with h | h
    exacts [Or.inl (Subtype.ext (h.trans hi.symm)), Or.inr (Subtype.ext (h.trans hj.symm))]
  rw [toReduced_phi_self_eq_zero_iff, toReduced_phi_self_eq_zero_iff,
    toReduced_phi_self_eq_zero_iff, hx, hy, hz]
  simp only [Finset.mem_singleton]
  refine ⟨⟨?_, fun h => ⟨1, 2, by omega, by omega, by omega, by omega, fun t h1 h2 => ?_⟩⟩,
    ⟨?_, fun h => ⟨0, 2, by omega, by omega, by omega, by omega, fun t h1 h2 => ?_⟩⟩,
    ⟨?_, fun h => ⟨0, 1, by omega, by omega, by omega, by omega, fun t h1 h2 => ?_⟩⟩⟩
  · rintro ⟨a, b, hab, hb, ha0, hb0, h⟩
    exact h j (by omega) (by omega)
  · rcases hij t with rfl | rfl
    · omega
    · exact h
  · rintro ⟨a, b, hab, hb, ha0, hb0, h⟩
    exact ⟨h i (by omega) (by omega), h j (by omega) (by omega)⟩
  · rcases hij t with rfl | rfl
    exacts [h.1, h.2]
  · rintro ⟨a, b, hab, hb, ha0, hb0, h⟩
    exact h i (by omega) (by omega)
  · rcases hij t with rfl | rfl
    · exact h
    · omega

/-- Two right shifts move an element of `{0}` by two places in `B_0(2, 1)`, and this is zero in
`B(2, 1)`. -/
theorem two_right_shifts {x z : IdemState 2 1} (hx : x.1 = {0}) (hz : z.1 = {2})
    {i j : Finset.Icc 1 2} (hi : (i : ℕ) = 1) (hj : (j : ℕ) = 2) :
    phi x x 1 * rightShift i * rightShift j = phi x z 1 ∧
      toReduced (phi x x 1 * rightShift i * rightShift j) = 0 := by
  let y : IdemState 2 1 := ⟨{1}, by decide⟩
  have h1 : phi x x 1 * rightShift i = phi x y 1 := by
    rw [phi_mul_rightShift x (u := x) (v := y) (by rw [hx, hi]; decide), productExponent_left]
    simp
  have h2 : productExponent x y z = 0 := Finsupp.ext fun t => by
    have h3 := two_mul_productExponent x y z t
    have h4 : ∀ t ∈ Finset.Icc 1 2, |countFrom {0} t - countFrom {1} t| +
        |countFrom {1} t - countFrom {2} t| - |countFrom {0} t - countFrom {2} t| = 0 := by decide
    rw [hx, hz, h4 t t.2] at h3
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  constructor
  · rw [h1, phi_mul_rightShift x (u := y) (v := z) (by rw [hz, hj]; decide), h2]
    simp
  · have h3 : rightShift i * rightShift j ∈ relationIdeal 2 1 :=
      TwoSidedIdeal.subset_span (Or.inl ⟨i, j, by omega, Or.inr rfl⟩)
    rw [mul_assoc, map_mul, mk'_eq_zero_of_mem h3, mul_zero]

/-- Two left shifts that move two elements of `{1, 2}` by one place each are not zero in
`B(2, 2)`. -/
theorem two_left_shifts {x z : IdemState 2 2} (hx : x.1 = {1, 2}) (hz : z.1 = {0, 1})
    {i j : Finset.Icc 1 2} (hi : (i : ℕ) = 1) (hj : (j : ℕ) = 2) :
    phi x x 1 * leftShift i * leftShift j = phi x z 1 ∧
      toReduced (phi x x 1 * leftShift i * leftShift j) ≠ 0 := by
  let y : IdemState 2 2 := ⟨{0, 2}, by decide⟩
  have h1 : phi x x 1 * leftShift i = phi x y 1 := by
    rw [phi_mul_leftShift x (u := x) (v := y) (by rw [hx, hi]; decide), productExponent_left]
    simp
  have h2 : productExponent x y z = 0 := Finsupp.ext fun t => by
    have h3 := two_mul_productExponent x y z t
    have h4 : ∀ t ∈ Finset.Icc 1 2, |countFrom {1, 2} t - countFrom {0, 2} t| +
        |countFrom {0, 2} t - countFrom {0, 1} t| - |countFrom {1, 2} t - countFrom {0, 1} t| =
          0 := by decide
    rw [hx, hz, h4 t t.2] at h3
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h3 : phi x x 1 * leftShift i * leftShift j = phi x z 1 := by
    rw [h1, phi_mul_leftShift x (u := y) (v := z) (by rw [hz, hj]; decide), h2]
    simp
  refine ⟨h3, fun h => phi_one_ne_zero x z (toReduced_injective_iff.2 le_rfl ?_)⟩
  rw [← h3, h, map_zero]

/-- The exponents of a monomial are determined by its weight. -/
theorem doubledWeight_injective (x y : IdemState m k) : Function.Injective (doubledWeight x y) :=
  fun e f h => Finsupp.ext fun t => by
    have := congrFun h t
    simp only [doubledWeight, dif_pos t.2, Subtype.coe_eta] at this
    omega

/-- The monomials of pure elements do not occur in the relations. -/
theorem coeff_eq_zero {x y : IdemState m k} {p : VarRing m} (h : phi x y p ∈ relationIdeal m k)
    {e : Finset.Icc 1 m →₀ ℕ} (he : IsPure ∅ x y e ∅) : coeff e p = 0 := by
  classical
  have h1 : ∀ q : VarRing m,
      SliceAlgebra.coeff (entryHom ∅ x y q) he.toPureElement = coeff e q := fun q => by
    induction q using varRing_induction with
    | zero => rw [map_zero]; rfl
    | add q q' hq hq' => rw [map_add, coeff_add, ← hq, ← hq']; rfl
    | monomial f =>
      rw [entryHom_monomial, monomialValue_eq _ _ _ (Finset.empty_subset _), pureElement,
        coeff_monomial]
      by_cases hf : f = e
      · subst hf
        rw [dif_pos he, if_pos rfl]
        exact Finsupp.single_eq_same
      · rw [if_neg hf]
        split_ifs with h2
        · exact Finsupp.single_eq_of_ne fun h3 =>
            hf (doubledWeight_injective x y (congrArg PureElement.weight h3).symm)
        · rfl
  rw [← h1, ← pairHom_phi, ← reducedHom_toReduced, mk'_eq_zero_of_mem h, map_zero]
  rfl

/-- The relations of `B(m, k)` are spanned by monomials. -/
theorem mem_relationIdeal_iff (a : PairSum m k) : a ∈ relationIdeal m k ↔
    ∀ x y, ∀ t ∈ (a x y).support, phi x y (monomial t 1) ∈ relationIdeal m k := by
  constructor
  · intro h x y t ht
    have h1 : phi x y (a x y) ∈ relationIdeal m k := by
      rw [← idempotent_mul_mul_idempotent]
      exact (relationIdeal m k).mul_mem_right _ _ ((relationIdeal m k).mul_mem_left _ _ h)
    by_contra h2
    exact mem_support_iff.1 ht (coeff_eq_zero h1 ((isPure_iff (Finset.empty_subset _)).2 fun h3 =>
      h2 (phi_monomial_mem h3)))
  · intro h
    have e : a = ∑ x, ∑ y, phi x y (a x y) := PairSum.eq_sum_single a
    rw [e]
    refine sum_mem fun x _ => sum_mem fun y _ => ?_
    rw [(a x y).as_sum, map_sum]
    refine sum_mem fun t ht => ?_
    rw [← mul_one (coeff t (a x y)), ← C_mul_monomial, ← smul_eq_mul, map_smul, Algebra.smul_def]
    exact (relationIdeal m k).mul_mem_left _ _ (h x y t ht)

/-- If a sum of homogeneous elements of different weights is a relation, then so are its terms.  So
the weights give a grading of `B(m, k)`. -/
theorem mem_relationIdeal_of_sum (s : Finset (Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)))
    (f : (Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) → PairSum m k)
    (hf : ∀ w ∈ s, f w ∈ (PairAlgebra m k).2.1 w) (h : ∑ w ∈ s, f w ∈ relationIdeal m k) :
    ∀ w ∈ s, f w ∈ relationIdeal m k := fun w hw => by
  refine (mem_relationIdeal_iff _).2 fun x y t ht => (mem_relationIdeal_iff _).1 h x y t ?_
  rw [mem_support_iff, PairSum.sum_apply, coeff_sum, Finset.sum_eq_single w]
  · exact mem_support_iff.1 ht
  · intro w' hw' hne
    by_contra h0
    exact hne (funext fun i => Subtype.ext ((hf w' hw' x y t (mem_support_iff.2 h0) i).trans
      (hf w hw x y t ht i).symm))
  · exact fun h' => absurd hw h'

/-- The first state and the weight of a monomial determine its second state and its exponents. -/
theorem weight_injective (x : IdemState m k) : Function.Injective
    fun (q : IdemState m k × (Finset.Icc 1 m →₀ ℕ)) (t : Finset.Icc 1 m) =>
      relativeWeight x q.1 t + q.2 t := by
  rintro ⟨y, e⟩ ⟨z, f⟩ h
  have h1 : ∀ t : Finset.Icc 1 m, |(weight x t : ℤ) - weight y t| + 2 * e t =
      |(weight x t : ℤ) - weight z t| + 2 * f t := fun t => by
    have h2 := congrFun h t
    simp only [relativeWeight] at h2
    have h3 : |(weight x t : ℚ) - weight y t| + 2 * e t =
        |(weight x t : ℚ) - weight z t| + 2 * f t := by linarith
    exact_mod_cast h3
  simp only [← countFrom_eq_weight, abs_eq_max_neg] at h1
  have h2 : ∀ t, countFrom y.1 t = countFrom z.1 t := fun t => by
    induction t with
    | zero => rw [countFrom_zero, countFrom_zero, y.card, z.card]
    | succ t ih =>
      by_cases ht : t + 1 ≤ m
      · have h3 := h1 ⟨t + 1, Finset.mem_Icc.2 ⟨by omega, ht⟩⟩
        have h4 := countFrom_step y.1 t
        have h5 := countFrom_step z.1 t
        dsimp only at h3
        omega
      · rw [countFrom_of_bound y.le (by omega), countFrom_of_bound z.le (by omega)]
  obtain rfl : y = z := Subtype.ext (eq_of_countFrom_eq h2)
  exact congrArg (Prod.mk y) (Finsupp.ext fun t => by have := h1 t; omega)

/-- A non-zero homogeneous element of `B(m, k)` between two states is determined by the first state
and its weight. -/
theorem toReduced_eq_of_weight {w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)}
    {a b : PairSum m k} (ha : a ∈ (PairAlgebra m k).2.1 w) (hb : b ∈ (PairAlgebra m k).2.1 w)
    {x y z : IdemState m k} (hy : toReduced (phi x x 1 * a * phi y y 1) ≠ 0)
    (hz : toReduced (phi x x 1 * b * phi z z 1) ≠ 0) :
    toReduced (phi x x 1 * a * phi y y 1) = toReduced (phi x x 1 * b * phi z z 1) := by
  have key : ∀ {a : PairSum m k} {y : IdemState m k}, a ∈ (PairAlgebra m k).2.1 w →
      toReduced (phi x x 1 * a * phi y y 1) ≠ 0 → ∃ t : Finset.Icc 1 m →₀ ℕ,
        phi x x 1 * a * phi y y 1 = phi x y (monomial t 1) ∧
          ∀ i, (w i : ℚ) = relativeWeight x y i + t i := fun {a y} ha h => by
    rw [idempotent_mul_mul_idempotent] at h ⊢
    obtain ⟨t, ht⟩ : (a x y).support.Nonempty := by
      rw [support_nonempty]
      rintro h0
      rw [h0, map_zero, map_zero] at h
      exact h rfl
    have h1 : (a x y).support = {t} := Finset.eq_singleton_iff_unique_mem.2 ⟨ht, fun u hu =>
      congrArg Prod.snd (weight_injective x (a₁ := (y, u)) (a₂ := (y, t)) (funext fun i =>
        (ha x y u hu i).symm.trans (ha x y t ht i)))⟩
    refine ⟨t, ?_, ha x y t ht⟩
    rw [(a x y).as_sum, h1, Finset.sum_singleton]
    have : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    rw [this _ (mem_support_iff.1 ht)]
  obtain ⟨t, h1, h2⟩ := key ha hy
  obtain ⟨u, h3, h4⟩ := key hb hz
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (weight_injective x (a₁ := (y, t)) (a₂ := (z, u))
    (funext fun i => (h2 i).symm.trans (h4 i)))
  rw [h1, h3]

/-- Let `a` be homogeneous, with a whole number for its weight at `i`.  If `a R_i` is not zero in
`B(m, k)`, then `a U_i` is not zero. -/
theorem toReduced_mul_varU_ne_zero {w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)}
    {a : PairSum m k} (ha : a ∈ (PairAlgebra m k).2.1 w) {i : Finset.Icc 1 m} {n : ℤ}
    (hw : (w i : ℚ) = n) (h : toReduced (a * rightShift i) ≠ 0) : toReduced (a * varU i) ≠ 0 := by
  refine fun h0 => h ?_
  have e : a = ∑ x, ∑ y, phi x y (a x y) := PairSum.eq_sum_single a
  rw [e, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [(a x y).as_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  have h1 : phi x y (monomial (t + Finsupp.single i 1) 1) ∈ relationIdeal m k := by
    refine (mem_relationIdeal_iff (a * varU i)).1 ?_ x y _ (mem_support_iff.2 ?_)
    · simpa using (TwoSidedIdeal.rel_iff _ _ _).1
        ((relationIdeal m k).ringCon.eq.1 (h0.trans (map_zero toReduced).symm))
    · rw [← (varU_mul i a).1, (varU_mul i a).2, PairSum.smul_apply, mul_comm, coeff_mul_X]
      exact mem_support_iff.1 ht
  have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  rw [h2 _ (mem_support_iff.1 ht)]
  by_cases hy : (i : ℕ) - 1 ∈ y.1 ∧ (i : ℕ) ∉ y.1
  · obtain ⟨z, hz⟩ := exists_shifted hy.1 hy.2
    have h3 := (relationIdeal m k).mul_mem_right _ (rightShift i) h1
    rw [phi_mul_rightShift x ⟨hy.1, hy.2, hz⟩, monomial_mul, one_mul] at h3 ⊢
    rw [toReduced_phi_eq_zero_iff]
    rcases (toReduced_phi_eq_zero_iff _ _ _).1 (mk'_eq_zero_of_mem h3) with
      h3 | ⟨b, c, hbc, hc, h4, h5, h6⟩
    · exact Or.inl h3
    · refine Or.inr ⟨b, c, hbc, hc, h4, h5, fun u hu hu' => ⟨(h6 u hu hu').1, ?_⟩⟩
      obtain ⟨h7, h8⟩ := h6 u hu hu'
      have hum : u ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hui : i ≠ ⟨u, hum⟩ := by
        rintro rfl
        have h9 := ha x y t ht ⟨u, hum⟩
        rw [hz, countFrom_move hy.1 hy.2, if_pos le_rfl, if_neg (show ¬ u ≤ u - 1 by omega),
          sub_zero, countFrom_eq_weight, countFrom_eq_weight] at h7
        have h10 : (weight x u : ℚ) = weight y u + 1 := by exact_mod_cast h7
        rw [hw, relativeWeight, h10, add_sub_cancel_left, abs_one] at h9
        have h11 : ((2 * n : ℤ) : ℚ) = (1 + 2 * t ⟨u, hum⟩ : ℤ) := by
          push_cast
          linarith
        have := Int.cast_injective h11
        omega
      simpa [doubledWeight, hum, hui] using h8
  · have h3 := phi_mul_phi x y y (monomial t 1) 1
    rw [productExponent_right, mul_one, ← C_apply, C_1, mul_one] at h3
    rw [← h3, mul_assoc, idempotent_mul_rightShift_eq_zero hy, mul_zero, map_zero]

/-! ### The algebra `B(m, k, S)` -/

/-- The elements `C_j` are central. -/
theorem varC_commutes (j : GenIndex m S) (a : (ExtendedAlgebra m k S).carrier) :
    toExterior (varC j) * a = a * toExterior (varC j) := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (squareIdeal m k S).ringCon a
  refine (map_mul toExterior _ _).symm.trans (Eq.trans (congrArg _ ?_) (map_mul toExterior _ _))
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | single e b => rw [varC, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      add_comm, one_mul, mul_one]

/-- The elements `C_j` have square zero. -/
theorem varC_sq (j : GenIndex m S) :
    (toExterior (varC j) ^ 2 : (ExtendedAlgebra m k S).carrier) = 0 :=
  (map_pow toExterior _ _).symm.trans (mk'_eq_zero_of_mem (TwoSidedIdeal.subset_span ⟨j, rfl⟩))

/-- `dC_j = U_j`. -/
theorem differential_varC (j : GenIndex m S) :
    (ExtendedAlgebra m k S).d (toExterior (varC j)) =
      toExterior (AddMonoidAlgebra.single 0 (toReduced (varU j.1))) := by
  refine congrArg toExterior ?_
  rw [polynomialDifferential, varC, centralDerivation_single, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Finsupp.single_eq_of_ne hi]
  · simp

/-- The differential vanishes on `B(m, k)`. -/
theorem differential_coefficient (b : ReducedAlgebra m k) :
    (ExtendedAlgebra m k S).d (toExterior (AddMonoidAlgebra.single 0 b)) = 0 := by
  refine (congrArg toExterior ?_).trans (map_zero toExterior)
  rw [polynomialDifferential, centralDerivation_single]
  simp

/-- For `S ⊆ {1, …, m}` the algebra `B(m, k, S)` has for each `j ∈ S` a central element with square
zero whose differential is `U_j`. -/
theorem exists_generator (hS : S ⊆ Finset.Icc 1 m) {j : ℕ} (hj : j ∈ S) :
    ∃ c : (ExtendedAlgebra m k S).carrier, (∀ a, c * a = a * c) ∧ c ^ 2 = 0 ∧
      (ExtendedAlgebra m k S).d c =
        toExterior (AddMonoidAlgebra.single 0 (toReduced (varU ⟨j, hS hj⟩))) :=
  ⟨toExterior (varC ⟨⟨j, hS hj⟩, hj⟩), varC_commutes _, varC_sq _, differential_varC _⟩

/-- The differential is the only derivation with these values. -/
theorem eq_differential (D : (ExtendedAlgebra m k S).carrier →+ (ExtendedAlgebra m k S).carrier)
    (h0 : ∀ b : ReducedAlgebra m k, D (toExterior (AddMonoidAlgebra.single 0 b)) = 0)
    (hC : ∀ j, D (toExterior (varC j)) =
      toExterior (AddMonoidAlgebra.single 0 (toReduced (varU j.1))))
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (a : (ExtendedAlgebra m k S).carrier) :
    D a = (ExtendedAlgebra m k S).d a := by
  refine map_derivation_of_closure (RingHom.id _) D (exteriorDifferential m k S) hD
    exteriorDifferential_mul (s := toExterior '' (Set.range (AddMonoidAlgebra.single 0) ∪
      Set.range fun j => (varC j : PolynomialAlgebra m k S))) ?_ ?_ a
  · have := closure_constants_variables (R := ReducedAlgebra m k) (σ := GenIndex m S)
    rw [← RingHom.map_closure]
    refine (congrArg (Subring.map _) this).trans ?_
    rw [← RingHom.range_eq_map, RingHom.range_eq_top]
    exact RingCon.mk'_surjective _
  · rintro _ ⟨_, ⟨b, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · exact (h0 b).trans (differential_coefficient b).symm
    · exact (hC j).trans (differential_varC j).symm

/-- The `C_j` are adjoined freely: let `f` be a homomorphism from `B(m, k)` to the cycles of a
differential algebra, and let `c_j` be elements of square zero that commute with its values and with
each other and have the differentials `f(U_j)`.  Then `f` extends in one way to a homomorphism from
`B(m, k, S)` that sends `C_j` to `c_j`, and this homomorphism respects the differentials. -/
theorem existsUnique_hom {P : Type*} [Ring P] (D : P →+ P)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (f : ReducedAlgebra m k →+* P)
    (c : GenIndex m S → P) (hf : ∀ b j, Commute (f b) (c j)) (hc : ∀ i j, Commute (c i) (c j))
    (hc0 : ∀ j, c j ^ 2 = 0) (hDf : ∀ b, D (f b) = 0)
    (hDc : ∀ j, D (c j) = f (toReduced (varU j.1))) :
    ∃ F : (ExtendedAlgebra m k S).carrier →+* P,
      (∀ a, F ((ExtendedAlgebra m k S).d a) = D (F a)) ∧
      ∀ G : (ExtendedAlgebra m k S).carrier →+* P,
        ((∀ b, G (toExterior (AddMonoidAlgebra.single 0 b)) = f b) ∧
          ∀ j, G (toExterior (varC j)) = c j) ↔ G = F := by
  classical
  have hp : ∀ e : GenIndex m S → ℕ, ((Finset.univ : Finset (GenIndex m S)) : Set _).Pairwise
      (Function.onFun Commute fun j => c j ^ e j) := fun e i _ j _ _ => (hc i j).pow_pow _ _
  let g : Multiplicative (GenIndex m S →₀ ℕ) →* P :=
    { toFun e := Finset.univ.noncommProd (fun j => c j ^ e.toAdd j) (hp _)
      map_one' := by
        rw [Finset.noncommProd_eq_pow_card _ _ _ 1 fun j _ => by simp, one_pow]
      map_mul' e e' := by
        rw [← Finset.noncommProd_mul_distrib _ _ _ _ fun i _ j _ _ => (hc i j).pow_pow _ _]
        exact Finset.noncommProd_congr rfl (fun j _ => pow_add _ _ _) _ }
  have hg : ∀ j n, g (Multiplicative.ofAdd (Finsupp.single j n)) = c j ^ n := fun j n => by
    refine (Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j)
      (fun i => c i ^ Finsupp.single j n i) (hp _)).symm.trans ?_
    refine (congrArg _ (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi => ?_)).trans ?_
    · exact (congrArg _ (Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi))).trans (pow_zero _)
    · rw [one_pow, mul_one, Finsupp.single_eq_same]
  let p : PolynomialAlgebra m k S →+* P := AddMonoidAlgebra.liftNCRingHom f g fun b e =>
    Finset.noncommProd_commute Finset.univ (fun j => c j ^ e.toAdd j) (hp _) (f b) fun j _ =>
      (hf b j).pow_right _
  have hp' : ∀ e b, p (AddMonoidAlgebra.single e b) = f b * g (Multiplicative.ofAdd e) :=
    AddMonoidAlgebra.liftNCRingHom_single _ _ _
  have hker := span_ringCon_le_ker (s := Set.range fun j => varC j ^ 2) p (by
    rintro _ ⟨j, rfl⟩
    change p (AddMonoidAlgebra.single (Finsupp.single j 1) 1 ^ 2) = 0
    rw [AddMonoidAlgebra.single_pow, hp', Finsupp.smul_single, hg, smul_eq_mul, mul_one, hc0,
      mul_zero])
  let F : (ExtendedAlgebra m k S).carrier →+* P := RingCon.lift _ p hker
  have hF : ∀ e b, F (toExterior (AddMonoidAlgebra.single e b)) =
      f b * g (Multiplicative.ofAdd e) := fun e b => (RingCon.lift_mk' hker _).trans (hp' e b)
  have hF0 : ∀ b, F (toExterior (AddMonoidAlgebra.single 0 b)) = f b := fun b => by
    rw [hF, ofAdd_zero, map_one, mul_one]
  have hF1 : ∀ j, F (toExterior (varC j)) = c j := fun j => by
    rw [varC, hF, hg, map_one, one_mul, pow_one]
  have hs : Subring.closure (toExterior (m := m) (k := k) (S := S) ''
      (Set.range (AddMonoidAlgebra.single 0) ∪ Set.range varC)) = ⊤ := by
    have := closure_constants_variables (R := ReducedAlgebra m k) (σ := GenIndex m S)
    rw [← RingHom.map_closure]
    refine (congrArg (Subring.map _) this).trans ?_
    rw [← RingHom.range_eq_map, RingHom.range_eq_top]
    exact RingCon.mk'_surjective _
  refine ⟨F, map_derivation_of_closure F _ D exteriorDifferential_mul hD hs ?_,
    fun G => ⟨fun h => ?_, ?_⟩⟩
  · rintro _ ⟨_, ⟨b, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · exact (congrArg F (differential_coefficient b)).trans (by rw [map_zero, hF0, hDf])
    · exact (congrArg F (differential_varC j)).trans (by rw [hF0, hF1, hDc])
  · refine RingHom.eq_of_eqOn_set_dense hs ?_
    rintro _ ⟨_, ⟨b, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · exact (h.1 b).trans (hF0 b).symm
    · exact (h.2 j).trans (hF1 j).symm
  · rintro rfl
    exact ⟨hF0, hF1⟩

/-- `B(m, k)` is a subalgebra of `B(m, k, S)`. -/
theorem coefficient_injective : Function.Injective (β := (ExtendedAlgebra m k S).carrier)
    fun b : ReducedAlgebra m k => toExterior (AddMonoidAlgebra.single 0 b) := by
  classical
  let g : Multiplicative (GenIndex m S →₀ ℕ) →* ReducedAlgebra m k :=
    { toFun e := if e.toAdd = 0 then 1 else 0
      map_one' := if_pos rfl
      map_mul' e f := by simp only [toAdd_mul, add_eq_zero]; split_ifs <;> simp_all }
  let f : PolynomialAlgebra m k S →+* ReducedAlgebra m k :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id _) g fun b e => by
      change Commute b (if e.toAdd = 0 then 1 else 0)
      split_ifs
      exacts [Commute.one_right b, Commute.zero_right b]
  have hf : ∀ e b, f (AddMonoidAlgebra.single e b) = b * if e = 0 then 1 else 0 := fun e b =>
    AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _
  have h := span_ringCon_le_ker (s := Set.range fun j => varC j ^ 2) f (by
    rintro _ ⟨j, rfl⟩
    simp [varC, AddMonoidAlgebra.single_pow, hf])
  refine Function.LeftInverse.injective (g := RingCon.lift _ f h) fun b => ?_
  exact (RingCon.lift_mk' _ _).trans (by rw [hf, if_pos rfl, mul_one])

/-- With no exterior generators nothing is adjoined. -/
theorem coefficient_bijective_empty : Function.Bijective (β := (ExtendedAlgebra m k ∅).carrier)
    fun b : ReducedAlgebra m k => toExterior (AddMonoidAlgebra.single 0 b) := by
  refine ⟨coefficient_injective, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (squareIdeal m k ∅).ringCon a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp; rfl⟩
  | add a a' ha ha' =>
    obtain ⟨b, hb⟩ := ha
    obtain ⟨b', hb'⟩ := ha'
    refine ⟨b + b', ?_⟩
    simp only [AddMonoidAlgebra.single_add, map_add]
    exact congrArg₂ (· + ·) hb hb'
  | single e b => exact ⟨b, by rw [show e = 0 from Finsupp.ext fun j => by simpa using j.2]; rfl⟩

/-- In `B(1, 2, {1})` the element `C_1` and its differential `U_1` are not zero. -/
theorem differential_one_two (j : GenIndex 1 {1}) :
    (toExterior (varC j) : (ExtendedAlgebra 1 2 {1}).carrier) ≠ 0 ∧
      (ExtendedAlgebra 1 2 {1}).d (toExterior (varC j)) ≠ 0 := by
  have h : (ExtendedAlgebra 1 2 {1}).d (toExterior (varC j)) ≠ 0 := fun h => by
    rw [differential_varC] at h
    have h1 : toReduced (varU j.1) = 0 := coefficient_injective (h.trans (by simp))
    have h2 := toReduced_injective_iff.2 (show 1 ≤ 2 by omega) (h1.trans (map_zero _).symm)
    have h3 := congrFun (congrFun h2 ⟨{0, 1}, by decide⟩) ⟨{0, 1}, by decide⟩
    rw [varU_apply, if_pos rfl] at h3
    exact X_ne_zero _ h3
  exact ⟨fun h0 => h (by rw [h0, map_zero]), h⟩

/-- The differential squares to zero and satisfies the Leibniz rule. -/
theorem differential_rules (a b : (ExtendedAlgebra m k S).carrier) :
    (ExtendedAlgebra m k S).d ((ExtendedAlgebra m k S).d a) = 0 ∧
      (ExtendedAlgebra m k S).d (a * b) =
        (ExtendedAlgebra m k S).d a * b + a * (ExtendedAlgebra m k S).d b :=
  ⟨exteriorDifferential_self a, exteriorDifferential_mul a b⟩

/-- The differential of a product `C_i C_j`. -/
theorem differential_varC_mul (i j : GenIndex m S) :
    (ExtendedAlgebra m k S).d (toExterior (varC i * varC j)) =
      toExterior (AddMonoidAlgebra.single (Finsupp.single j 1) (toReduced (varU i.1)) +
        AddMonoidAlgebra.single (Finsupp.single i 1) (toReduced (varU j.1))) := by
  rw [map_mul, (differential_rules _ _).2, differential_varC, differential_varC, map_add, varC,
    varC]
  simp only [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, add_zero, one_mul, mul_one]

/-- `φ^{x,y}(U^e)` is the element without exterior generators. -/
theorem monomialElement_empty (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) :
    (monomialElement x y e ∅ : (ExtendedAlgebra m k S).carrier) =
      toExterior (AddMonoidAlgebra.single 0 (toReduced (phi x y (monomial e 1)))) := by
  refine congrArg toExterior (congrArg (AddMonoidAlgebra.single · _) (Finsupp.ext fun j => ?_))
  change (if (j.1 : ℕ) ∈ (∅ : Finset ℕ) then 1 else 0) = 0
  exact if_neg (Finset.notMem_empty _)

/-- A further exterior generator is a factor. -/
theorem monomialElement_insert (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) {T : Finset ℕ}
    {j : GenIndex m S} (hj : (j.1 : ℕ) ∉ T) :
    (monomialElement x y e (insert (j.1 : ℕ) T) : (ExtendedAlgebra m k S).carrier) =
      monomialElement x y e T * toExterior (varC j) := by
  refine Eq.trans (congrArg toExterior ?_) (map_mul toExterior _ _)
  rw [varC, AddMonoidAlgebra.single_mul_single, mul_one]
  refine congrArg (AddMonoidAlgebra.single · _) (Finsupp.ext fun i => ?_)
  change (if (i.1 : ℕ) ∈ insert (j.1 : ℕ) T then 1 else 0) =
    (if (i.1 : ℕ) ∈ T then 1 else 0) + Finsupp.single j 1 i
  have : j = i ↔ (i.1 : ℕ) = j.1 := ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Subtype.ext h.symm)⟩
  simp only [Finsupp.single_apply, Finset.mem_insert, this]
  by_cases h : (i.1 : ℕ) = j.1
  · rw [if_pos (Or.inl h), if_neg (h ▸ hj), if_pos h]
  · simp [h]

/-- In `B(1, 1, {1})` the data `{1}` stand for the factor `C_1`, whose differential is `U_1`. -/
theorem monomialElement_one_one (x : IdemState 1 1) (j : GenIndex 1 {1}) :
    (monomialElement x x 0 {1} : (ExtendedAlgebra 1 1 {1}).carrier) =
        monomialElement x x 0 ∅ * toExterior (varC j) ∧
      (ExtendedAlgebra 1 1 {1}).d (monomialElement x x 0 {1}) =
        monomialElement x x (Finsupp.single j.1 1) ∅ := by
  have hj : (j.1 : ℕ) = 1 := Finset.mem_singleton.1 j.2
  have h : (monomialElement x x 0 {1} : (ExtendedAlgebra 1 1 {1}).carrier) =
      monomialElement x x 0 ∅ * toExterior (varC j) := by
    rw [← monomialElement_insert x x 0 (Finset.notMem_empty _), hj]
    rfl
  refine ⟨h, ?_⟩
  have h1 : phi x x (monomial 0 1) * varU j.1 = phi x x (monomial (Finsupp.single j.1 1) 1) :=
    phi_mul_varU x j.1
  rw [h, (differential_rules _ _).2, differential_varC, monomialElement_empty,
    differential_coefficient, monomialElement_empty, zero_mul, zero_add, ← map_mul,
    AddMonoidAlgebra.single_mul_single, zero_add, ← map_mul, h1]

/-- Elements of `T` without a generator are left out. -/
theorem monomialElement_inter (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (T : Finset ℕ) :
    (monomialElement x y e T : (ExtendedAlgebra m k S).carrier) =
      monomialElement x y e (T ∩ S) := by
  refine congrArg toExterior (congrArg (AddMonoidAlgebra.single · _) (Finsupp.ext fun j => ?_))
  change (if (j.1 : ℕ) ∈ T then 1 else 0) = if (j.1 : ℕ) ∈ T ∩ S then 1 else 0
  simp [j.2]

/-- The pure elements are a basis of `B(m, k, S)`. -/
theorem exists_basis (m k : ℕ) (S : Finset ℕ) :
    ∃ b : Module.Basis {q : IdemState m k × IdemState m k × (Finset.Icc 1 m →₀ ℕ) × Finset ℕ //
        IsPure S q.1 q.2.1 q.2.2.1 q.2.2.2} (ZMod 2) ((ExtendedAlgebra m k S).carrier),
      ∀ q, b q = monomialElement q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 :=
  exists_basis_monomialElement m k S

/-- The part of degree `n` consists of the sums of pure elements for which the number of exterior
generators minus twice the weight at `S` is `n`. -/
theorem deg_eq_span (n : ℤ) : (ExtendedAlgebra m k S).deg n =
    Submodule.span (ZMod 2) {a | ∃ (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ),
      ∃ T ⊆ S ∩ Finset.Icc 1 m, T.card - 2 * ∑ j : GenIndex m S,
        (relativeWeight x y j.1 + e j.1 + if (j.1 : ℕ) ∈ T then 1 else 0) = n ∧
          a = monomialElement x y e T} := by
  have key : ∀ {x y : IdemState m k} {e : Finset.Icc 1 m →₀ ℕ} {T : Finset ℕ}
      {w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)}, T ⊆ S ∩ Finset.Icc 1 m →
      (∀ i, (w i : ℚ) = relativeWeight x y i + e i) →
        maslovDegree m S (w, generatorExponents m S T) = T.card - 2 * ∑ j : GenIndex m S,
          (relativeWeight x y j.1 + e j.1 + if (j.1 : ℕ) ∈ T then 1 else 0) := by
    intro x y e T w hT hw
    have h : ∀ j, (generatorExponents m S T j : ℚ) = if (j.1 : ℕ) ∈ T then 1 else 0 := fun j => by
      change ((if (j.1 : ℕ) ∈ T then 1 else 0 : ℕ) : ℚ) = _
      split_ifs <;> simp
    rw [maslovDegree_apply, ← card_positions (generatorExponents_le T),
      positions_generatorExponents hT]
    simp only [hw, h]
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · let f : ExteriorExtension m k S →ₗ[ZMod 2] (PureElement m k S →₀ ZMod 2) :=
      (extendedHom m k S).toAddMonoidHom.toZModLinearMap 2
    have h := (Finsupp.supported_eq_span_single (ZMod 2) {p : PureElement m k S | p.maslov = n}).le
      ((mem_maslovPart_iff n a).1 ha)
    refine (Submodule.comap_map_eq_of_injective (f := f) (extendedHom_bijective m k S).1 _).le
      (Submodule.mem_comap.2 (Submodule.span_le.2 ?_ h))
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw⟩ := PairSum.exists_weight p.left p.right (exponents p)
    refine ⟨_, Submodule.subset_span ⟨p.left, p.right, exponents p, p.gens, p.gens_subset, ?_, rfl⟩,
      extendedHom_exponents p⟩
    rw [← key p.gens_subset hw, ← maslov_eq_maslovDegree (doubledWeight_exponents p).symm
      (generatorExponents_le _) (positions_generatorExponents p.gens_subset).symm hw, hp]
  · rintro _ ⟨x, y, e, T, hT, hn, rfl⟩
    obtain ⟨w, hw⟩ := PairSum.exists_weight x y e
    exact Submodule.subset_span ⟨w, generatorExponents m S T, _, PairSum.isHomogeneous_single hw 1,
      (key hT hw).trans hn, rfl⟩

/-- An element of `B(m, k)` has minus twice its weight at `S` for its degree. -/
theorem coefficient_mem_deg {w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)}
    {a : PairSum m k} (ha : a ∈ (PairAlgebra m k).2.1 w) {n : ℤ}
    (hn : -2 * ∑ j : GenIndex m S, (w j.1 : ℚ) = n) :
    toExterior (AddMonoidAlgebra.single 0 (toReduced a)) ∈ (ExtendedAlgebra m k S).deg n :=
  Submodule.subset_span ⟨w, 0, a, ha, by rw [← hn, maslovDegree_apply]; simp, rfl⟩

/-- The degrees of the shifts, the variables and the exterior generators. -/
theorem degree_of_generators (j : Finset.Icc 1 m) :
    toExterior (AddMonoidAlgebra.single 0 (toReduced (rightShift j))) ∈
        (ExtendedAlgebra m k S).deg (if (j : ℕ) ∈ S then -1 else 0) ∧
      toExterior (AddMonoidAlgebra.single 0 (toReduced (leftShift j))) ∈
        (ExtendedAlgebra m k S).deg (if (j : ℕ) ∈ S then -1 else 0) ∧
      toExterior (AddMonoidAlgebra.single 0 (toReduced (varU j))) ∈
        (ExtendedAlgebra m k S).deg (if (j : ℕ) ∈ S then -2 else 0) ∧
      ∀ hj : (j : ℕ) ∈ S, toExterior (varC ⟨j, hj⟩) ∈ (ExtendedAlgebra m k S).deg (-1) := by
  have hs : ∀ c : ℚ, ∑ i : GenIndex m S, (if i.1 = j then c else 0) =
      if (j : ℕ) ∈ S then c else 0 := fun c => by
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => if_neg fun h => hi (Subtype.ext h))
        (by simp), if_pos rfl]
    · exact Finset.sum_eq_zero fun i _ => if_neg fun h : i.1 = j => hj (h ▸ i.2)
  have hw : ∀ (c : AddSubgroup.zmultiples (1 / 2 : ℚ)) (i : Finset.Icc 1 m),
      ((Pi.single j c : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) i : ℚ) =
        if i = j then (c : ℚ) else 0 := fun c i => by
    rw [Pi.single_apply]
    split_ifs <;> rfl
  let half : AddSubgroup.zmultiples (1 / 2 : ℚ) := ⟨1 / 2, AddSubgroup.mem_zmultiples _⟩
  let one : AddSubgroup.zmultiples (1 / 2 : ℚ) :=
    ⟨1, AddSubgroup.mem_zmultiples_iff.2 ⟨2, by norm_num⟩⟩
  have h1 := (weight_of_generators (k := k) j (Pi.single j half)).1 (hw half)
  have h2 := (weight_of_generators (k := k) j (Pi.single j one)).2 (hw one)
  refine ⟨coefficient_mem_deg h1.1 ?_, coefficient_mem_deg h1.2 ?_, coefficient_mem_deg h2 ?_,
    fun hj => Submodule.subset_span ⟨0, _, 1, PairSum.IsHomogeneous.one, ?_, by
      rw [map_one]
      rfl⟩⟩
  · simp only [hw, hs]
    split_ifs <;> norm_num [half]
  · simp only [hw, hs]
    split_ifs <;> norm_num [half]
  · simp only [hw, hs]
    split_ifs <;> norm_num [one]
  · rw [maslovDegree_apply]
    simp [Finsupp.single_apply]
    norm_num

/-! ### The algebra on the basis of pure elements -/

/-- On the elements of `B(m, k)` the isomorphism is the homomorphism from `B_0(m, k)`. -/
theorem extendedHom_coefficient (a : PairSum m k) :
    extendedHom m k S (toExterior (AddMonoidAlgebra.single 0 (toReduced a))) = pairHom m k S a := by
  rw [extendedHom_toExterior, polynomialHom_single, reducedHom_toReduced, ofAdd_zero, map_one,
    mul_one]

/-- The idempotents correspond. -/
theorem pairHom_idempotent (x : IdemState m k) :
    pairHom m k S (phi x x 1) = SliceAlgebra.idempotent x := by
  rw [pairHom_phi, show (1 : VarRing m) = monomial 0 1 from rfl, entryHom_monomial, monomialValue]
  have : doubledWeight x x 0 = fun _ => 0 := funext fun t => by simp [doubledWeight]
  rw [this]
  exact congrArg SliceAlgebra.ofOption (PureElement.ofData_self (.idem x))

/-- The variables correspond. -/
theorem pairHom_varU (j : Finset.Icc 1 m) :
    pairHom m k S (varU j) = BorderedKnot.SliceAlgebra.varU (j : ℕ) := by
  rw [SliceAlgebra.varU_eq_sum, varU, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pairHom_phi, show (X j : VarRing m) = monomial (Finsupp.single j 1) 1 from rfl,
    entryHom_monomial, monomialValue]
  congr 2
  funext t
  simp only [doubledWeight]
  split_ifs with h1 h2 h2
  · obtain rfl : j = ⟨t, h1⟩ := Subtype.ext h2.symm
    simp
  · have : j ≠ ⟨t, h1⟩ := fun e => h2 (congrArg Subtype.val e).symm
    simp [Finsupp.single_eq_of_ne' this]
  · exact absurd (h2 ▸ j.2) h1
  · rfl

/-- The doubled weights of a shift. -/
theorem doubledWeight_shift {x y : IdemState m k} {j : Finset.Icc 1 m}
    (h : (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1))) (t : ℕ) :
    doubledWeight x y 0 t = (if t = j then 1 else 0) ∧
      doubledWeight y x 0 t = (if t = j then 1 else 0) := by
  have hj := Finset.mem_Icc.1 j.2
  have hc : countFrom y.1 t = countFrom x.1 t + (if t = j then 1 else 0) := by
    rw [h.2.2, countFrom_move h.1 h.2.1]
    split_ifs <;> omega
  simp only [countFrom_eq_weight] at hc
  simp only [doubledWeight, Finsupp.coe_zero, Pi.zero_apply, mul_zero, add_zero]
  by_cases ht : t ∈ Finset.Icc 1 m
  · rw [dif_pos ht, dif_pos ht]
    split_ifs at hc ⊢ <;> omega
  · rw [dif_neg ht, dif_neg ht, if_neg (show ¬ t = (j : ℕ) from fun e => ht (e ▸ j.2))]
    exact ⟨rfl, rfl⟩

/-- An element `φ^{x,y}(1)` whose weight is one half at one place and zero elsewhere is sent to the
pure element with this weight. -/
theorem pairHom_phi_one {x y : IdemState m k} {j : ℕ}
    (h : ∀ t, doubledWeight x y 0 t = if t = j then 1 else 0) :
    pairHom m k S (phi x y 1) = SliceAlgebra.pureOf x y (Pi.single j 1) ∅ := by
  rw [pairHom_phi, show (1 : VarRing m) = monomial 0 1 from rfl, entryHom_monomial, monomialValue]
  refine (SliceAlgebra.pureOf_eq x y _ _ _ fun t => ?_).symm
  rw [h, Pi.single_apply]
  split_ifs <;> simp_all

/-- The right shifts correspond. -/
theorem pairHom_rightShift (j : Finset.Icc 1 m) :
    pairHom m k S (rightShift j) = BorderedKnot.SliceAlgebra.rightShift (j : ℕ) := by
  rw [rightShift, map_sum, BorderedKnot.SliceAlgebra.rightShift]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1))
  · rw [if_pos h, if_pos ⟨(Finset.mem_Icc.1 j.2).1, h⟩]
    exact pairHom_phi_one fun t => (doubledWeight_shift h t).1
  · rw [if_neg h, if_neg fun h' => h h'.2, map_zero]

/-- The left shifts correspond. -/
theorem pairHom_leftShift (j : Finset.Icc 1 m) :
    pairHom m k S (leftShift j) = BorderedKnot.SliceAlgebra.leftShift (j : ℕ) := by
  rw [leftShift, map_sum, BorderedKnot.SliceAlgebra.leftShift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1))
  · rw [if_pos h, if_pos ⟨(Finset.mem_Icc.1 j.2).1, h⟩]
    exact pairHom_phi_one fun t => (doubledWeight_shift h t).2
  · rw [if_neg h, if_neg fun h' => h h'.2, map_zero]

/-- The exterior generators correspond. -/
theorem extendedHom_varC (j : GenIndex m S) :
    extendedHom m k S (toExterior (varC j)) = SliceAlgebra.genC (j.1 : ℕ) := by
  rw [varC, extendedHom_toExterior, polynomialHom_single, map_one, one_mul, exteriorHom_apply,
    if_pos, toAdd_ofAdd, SliceAlgebra.genC_eq_sum]
  · have h2 : positions (generatorPosition m S) (Finsupp.single j 1) = {(j.1 : ℕ)} := by
      rw [positions, Finsupp.support_single j one_ne_zero, Finset.map_singleton]
      rfl
    rw [h2]
    rfl
  · intro i
    rw [toAdd_ofAdd, Finsupp.single_apply]
    split_ifs <;> omega

/-- The isomorphism with `BorderedKnot.SliceAlgebra` sends idempotents, shifts, variables and
exterior generators to those of the same name, and respects the differentials. -/
theorem exists_ringEquiv_generators (m k : ℕ) (S : Finset ℕ) :
    ∃ Φ : (ExtendedAlgebra m k S).carrier ≃+* BorderedKnot.SliceAlgebra m k S,
      (∀ x, Φ (toExterior (AddMonoidAlgebra.single 0 (toReduced (phi x x 1)))) =
        BorderedKnot.SliceAlgebra.idempotent x) ∧
      (∀ j, Φ (toExterior (AddMonoidAlgebra.single 0 (toReduced (rightShift j)))) =
        BorderedKnot.SliceAlgebra.rightShift (j : ℕ)) ∧
      (∀ j, Φ (toExterior (AddMonoidAlgebra.single 0 (toReduced (leftShift j)))) =
        BorderedKnot.SliceAlgebra.leftShift (j : ℕ)) ∧
      (∀ j, Φ (toExterior (AddMonoidAlgebra.single 0 (toReduced (varU j)))) =
        BorderedKnot.SliceAlgebra.varU (j : ℕ)) ∧
      (∀ j : GenIndex m S, Φ (toExterior (varC j)) = BorderedKnot.SliceAlgebra.genC (j.1 : ℕ)) ∧
      ∀ a, Φ ((ExtendedAlgebra m k S).d a) = BorderedKnot.SliceAlgebra.differential (Φ a) :=
  ⟨RingEquiv.ofBijective (extendedHom m k S) (extendedHom_bijective m k S),
    fun x => (extendedHom_coefficient _).trans (pairHom_idempotent x),
    fun j => (extendedHom_coefficient _).trans (pairHom_rightShift j),
    fun j => (extendedHom_coefficient _).trans (pairHom_leftShift j),
    fun j => (extendedHom_coefficient _).trans (pairHom_varU j), extendedHom_varC,
    extendedHom_differential⟩

end QuotientSanity

end ComparisonTheorems.SliceAlgebra

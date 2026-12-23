import Canon.DerivedGeometry.DG.Algebra

/-!
# Ordered monomials in graded commutative algebras

In a graded commutative dg algebra the product of a homogeneous element with an ordered monomial
in a family of homogeneous elements is, up to a sign that only depends on degrees and exponents,
the ordered monomial with one exponent raised. An ordered monomial in which an element of odd
degree has exponent at least two vanishes over a `ℚ`-algebra.

* `DerivedGeometry.mul_orderedMonomial`: the product of a generator with a monomial.
* `DerivedGeometry.orderedMonomial_eq_zero`: monomials with a repeated odd factor vanish.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {ι : Type u} [LinearOrder ι]

/-- The sign `(-1)ᵃ` as an element of the ground ring. -/
def degSign (a : ℕ) : k :=
  (-1) ^ a

theorem degSign_add (a b : ℕ) : (degSign (a + b) : k) = degSign a * degSign b :=
  pow_add _ _ _

theorem zsmul_negOnePow (a : ℕ) (x : A.obj.carrier) :
    ((a : ℤ).negOnePow : ℤ) • x = (degSign a : k) • x := by
  rw [Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg,
    Int.cast_one, degSign]

/-- Graded commutativity with the sign in the ground ring. -/
theorem mul_comm_degSign {a b : ℕ} {x y : A.obj.carrier} (hx : x ∈ A.obj.deg (a : ℤ))
    (hy : y ∈ A.obj.deg (b : ℤ)) : x * y = (degSign (a * b) : k) • (y * x) := by
  rw [A.property hx hy, ← Nat.cast_mul, zsmul_negOnePow]

/-- Over a `ℚ`-algebra a homogeneous element of odd degree squares to zero. -/
theorem mul_self_eq_zero_of_odd [Algebra ℚ k] {a : ℕ} (ha : Odd a) {x : A.obj.carrier}
    (hx : x ∈ A.obj.deg (a : ℤ)) : x * x = 0 := by
  have h := mul_comm_degSign hx hx
  rw [degSign, (ha.mul ha).neg_one_pow, neg_one_smul, eq_neg_iff_add_eq_zero] at h
  have e : (algebraMap ℚ k (1 / 2 : ℚ)) * (2 : k) = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  calc x * x = ((algebraMap ℚ k (1 / 2 : ℚ)) * (2 : k)) • (x * x) := by rw [e, one_smul]
    _ = (algebraMap ℚ k (1 / 2 : ℚ)) • (x * x + x * x) := by rw [mul_smul, two_smul]
    _ = 0 := by rw [h, smul_zero]

variable (y : ι → A.obj.carrier)

/-- The product of the powers of `y` along a list. -/
noncomputable def listMonomial (l : List ι) (e : ι → ℕ) : A.obj.carrier :=
  (l.map fun j => y j ^ e j).prod

omit [LinearOrder ι] in
theorem listMonomial_cons (a : ι) (l : List ι) (e : ι → ℕ) :
    listMonomial y (a :: l) e = y a ^ e a * listMonomial y l e :=
  List.prod_cons

omit [LinearOrder ι] in
theorem listMonomial_congr {l : List ι} {e e' : ι → ℕ} (h : ∀ j ∈ l, e j = e' j) :
    listMonomial y l e = listMonomial y l e' := by
  unfold listMonomial
  rw [List.map_congr_left fun j hj => by rw [h j hj]]

theorem listMonomial_filter (l : List ι) (e : ι → ℕ) :
    listMonomial y (l.filter fun j => e j ≠ 0) e = listMonomial y l e := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listMonomial_cons, List.filter_cons]
    split_ifs with h
    · rw [listMonomial_cons, ih]
    · simp only [decide_eq_true_eq, not_not] at h
      rw [h, pow_zero, one_mul, ih]

/-- An ordered monomial can be computed along any increasing list containing its support. -/
theorem listMonomial_eq_orderedMonomial {l : List ι} (hl : l.Pairwise (· < ·)) (e : ι →₀ ℕ)
    (he : ∀ j ∈ e.support, j ∈ l) : listMonomial y l e = orderedMonomial y e := by
  have h : e.support.sort (· ≤ ·) = l.filter fun j => e j ≠ 0 := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      (Finset.pairwise_sort _ _) ((hl.filter _).imp le_of_lt) ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((hl.filter _).imp ne_of_lt)).2 fun j => ?_
    simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq, Finsupp.mem_support_iff]
    exact ⟨fun h => ⟨he j (Finsupp.mem_support_iff.2 h), h⟩, fun h => h.2⟩
  rw [← listMonomial_filter, ← h]
  rfl

variable {y} {n : ι → ℕ} (hy : ∀ j, y j ∈ A.obj.deg (n j : ℤ))
include hy

omit [LinearOrder ι] in
theorem pow_mem_deg (a : ι) (r : ℕ) : y a ^ r ∈ A.obj.deg ((r * n a : ℕ) : ℤ) := by
  rw [show ((r * n a : ℕ) : ℤ) = r • (n a : ℤ) by simp]
  exact SetLike.pow_mem_graded _ (hy a)

/-- A monomial along a list is homogeneous. -/
theorem listMonomial_mem_deg (l : List ι) (e : ι → ℕ) :
    listMonomial y l e ∈ A.obj.deg (((l.map fun j => e j * n j).sum : ℕ) : ℤ) := by
  induction l with
  | nil => simpa [listMonomial] using SetLike.one_mem_graded A.obj.deg
  | cons a l ih =>
    rw [listMonomial_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    exact SetLike.mul_mem_graded (pow_mem_deg hy a (e a)) ih

/-- An ordered monomial is homogeneous of the weighted degree of its exponent. -/
theorem orderedMonomial_mem_deg (e : ι →₀ ℕ) :
    orderedMonomial y e ∈ A.obj.deg ((e.sum fun j r => r * n j : ℕ) : ℤ) := by
  have h := listMonomial_mem_deg hy (e.support.sort (· ≤ ·)) e
  rwa [show ((e.support.sort (· ≤ ·)).map fun j => e j * n j).sum = e.sum fun j r => r * n j by
    rw [Finsupp.sum, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]] at h

omit hy in
/-- The sign exponent of moving the generator `i` to its place in a monomial. -/
noncomputable def insertExponent (n : ι → ℕ) (i : ι) (l : List ι) (e : ι → ℕ) : ℕ :=
  (l.map fun j => if j < i then n i * (e j * n j) else 0).sum

/-- The product of a generator with a monomial along an increasing list containing it. -/
theorem mul_listMonomial (i : ι) {l : List ι} (hl : l.Pairwise (· < ·)) (hi : i ∈ l)
    (e : ι → ℕ) :
    y i * listMonomial y l e =
      (degSign (insertExponent n i l e) : k) • listMonomial y l (Function.update e i (e i + 1)) := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hi with rfl | hi'
    · have h₀ : insertExponent n i (i :: l) e = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        refine if_neg ?_
        rcases List.mem_cons.1 hj with rfl | hj'
        · exact lt_irrefl j
        · exact not_lt.2 (hl.1 j hj').le
      rw [h₀, degSign, pow_zero, one_smul, listMonomial_cons, listMonomial_cons,
        Function.update_self, pow_succ', mul_assoc,
        listMonomial_congr (y := y) (l := l) fun j hj =>
          (Function.update_of_ne (hl.1 j hj).ne' (e i + 1) e).symm]
    · have hai : a < i := hl.1 i hi'
      rw [listMonomial_cons, listMonomial_cons, Function.update_of_ne hai.ne, ← mul_assoc,
        mul_comm_degSign (hy i) (pow_mem_deg hy a (e a)), Algebra.smul_mul_assoc, mul_assoc,
        ih hl.2 hi', Algebra.mul_smul_comm, smul_smul, insertExponent, insertExponent,
        List.map_cons, List.sum_cons, if_pos hai, degSign_add]

/-- The product of a generator with an ordered monomial is, up to a sign that depends only on
degrees and exponents, the monomial with that exponent raised. -/
theorem mul_orderedMonomial (i : ι) (e : ι →₀ ℕ) :
    y i * orderedMonomial y e =
      (degSign (insertExponent n i ((insert i e.support).sort (· ≤ ·)) e) : k) •
        orderedMonomial y (e + Finsupp.single i 1) := by
  classical
  let l := (insert i e.support).sort (· ≤ ·)
  have hl : l.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2
  have h₁ : listMonomial y l e = orderedMonomial y e :=
    listMonomial_eq_orderedMonomial y hl e fun j hj => by simp [l, hj]
  have h₂ : listMonomial y l (Function.update e i (e i + 1)) =
      orderedMonomial y (e + Finsupp.single i 1) := by
    rw [← listMonomial_eq_orderedMonomial y hl (e + Finsupp.single i 1) fun j hj => ?_]
    · refine listMonomial_congr y fun j _ => ?_
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h, Ne.symm h]
    · rcases Finset.mem_union.1 (Finsupp.support_add hj) with h | h
      · simp [l, h]
      · simp [l, Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
  rw [← h₁, mul_listMonomial hy i hl (by simp [l]) e, h₂]

/-- An ordered monomial with a repeated factor of odd degree vanishes. -/
theorem orderedMonomial_eq_zero [Algebra ℚ k] {e : ι →₀ ℕ} {i : ι} (hodd : Odd (n i))
    (he : 2 ≤ e i) : orderedMonomial y e = 0 := by
  refine List.prod_eq_zero (List.mem_map.2 ⟨i, ?_, ?_⟩)
  · rw [Finset.mem_sort, Finsupp.mem_support_iff]
    omega
  · rw [show e i = 2 + (e i - 2) by omega, pow_add, pow_two, mul_self_eq_zero_of_odd hodd (hy i),
      zero_mul]

end DerivedGeometry

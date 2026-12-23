import Canon.FieldTheory.Finite.DistinctDegreeFactorization
import Mathlib.Algebra.Polynomial.SpecificDegree

open Polynomial UniqueFactorizationMonoid

namespace FiniteField

/-- `2 = 0` in `F_2[X]`. -/
private lemma two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  simpa using CharP.cast_eq_zero (ZMod 2)[X] 2

/-- The monic gcd is `c` when `c` is a monic common divisor divisible by every common divisor. -/
private lemma normalize_gcd_eq {K : Type*} [Field K] [DecidableEq K] {a b c : K[X]}
    (hc : c.Monic) (ha : c ∣ a) (hb : c ∣ b) (h : ∀ d, d ∣ a → d ∣ b → d ∣ c) :
    normalize (EuclideanDomain.gcd a b) = c := by
  rw [← hc.normalize_eq_self]
  exact normalize_eq_normalize
    (h _ (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b))
    (EuclideanDomain.dvd_gcd ha hb)

/-- The monic gcd is not `1` when a non-unit divides both arguments. -/
private lemma normalize_gcd_ne_one {K : Type*} [Field K] [DecidableEq K] {a b d : K[X]}
    (hd : ¬ IsUnit d) (ha : d ∣ a) (hb : d ∣ b) : normalize (EuclideanDomain.gcd a b) ≠ 1 := by
  rw [Ne, normalize_eq_one]
  exact fun hu => hd (isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd ha hb) hu)

/-- `f / f = 1` for monic `f`. -/
private lemma divByMonic_self_eq_one {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    f /ₘ f = 1 := by
  simpa using mul_divByMonic_cancel_left (1 : K[X]) hf

/-- `deg (X ^ 2 + X) = 2` over `F_2`. -/
private lemma natDegree_p : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by compute_degree!

/-- `X ^ 2 + X` is monic over `F_2`. -/
private lemma monic_p : (X ^ 2 + X : (ZMod 2)[X]).Monic :=
  monic_X_pow_add (by rw [degree_X]; norm_num)

/-- `deg (X ^ 2 + X + 1) = 2` over `F_2`. -/
private lemma natDegree_q : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!

/-- `X ^ 2 + X + 1` is monic over `F_2`. -/
private lemma monic_q : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by monicity!

/-- `deg (X ^ 2 + 1) = 2` over `F_2`. -/
private lemma natDegree_r : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!

/-- `X ^ 2 + 1` is monic over `F_2`. -/
private lemma monic_r : (X ^ 2 + 1 : (ZMod 2)[X]).Monic :=
  monic_X_pow_add (by rw [degree_one]; norm_num)

/-- `X ≠ 1`, over any field. -/
private lemma X_ne_one' {K : Type*} [Field K] : (X : K[X]) ≠ 1 := fun h => by
  simpa using congrArg natDegree h

/-- A polynomial of degree `2` is not `1`. -/
private lemma ne_one_of_natDegree_two {f : (ZMod 2)[X]} (hf : f.natDegree = 2) : f ≠ 1 := by
  rintro rfl; rw [natDegree_one] at hf; exact absurd hf (by norm_num)

/-- `X mod f = X` for monic `f` of degree `2` over `F_2`. -/
private lemma X_modByMonic_of_two {f : (ZMod 2)[X]} (hm : f.Monic) (hd : f.natDegree = 2) :
    X %ₘ f = X :=
  (modByMonic_eq_self_iff hm).mpr (degree_lt_degree (by rw [natDegree_X, hd]; norm_num))

/-- `X ^ 2 mod (X ^ 2 + X) = X` over `F_2`. -/
private lemma X_sq_modByMonic_p : (X ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + X) = X :=
  (div_modByMonic_unique 1 X monic_p ⟨by linear_combination X * two_eq_zero,
    degree_lt_degree (by rw [natDegree_X, natDegree_p]; norm_num)⟩).2

/-- `X ^ 2 mod (X ^ 2 + X + 1) = X + 1` over `F_2`. -/
private lemma X_sq_modByMonic_q : (X ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + X + 1) = X + 1 :=
  (div_modByMonic_unique 1 (X + 1) monic_q ⟨by linear_combination (X + 1) * two_eq_zero,
    degree_lt_degree (by
      rw [natDegree_q, show (X + 1 : (ZMod 2)[X]).natDegree = 1 by compute_degree!]
      norm_num)⟩).2

/-- `(X + 1) ^ 2 mod (X ^ 2 + X + 1) = X` over `F_2`. -/
private lemma X_add_one_sq_modByMonic_q : ((X + 1) ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + X + 1) = X :=
  (div_modByMonic_unique 1 X monic_q ⟨by ring,
    degree_lt_degree (by rw [natDegree_X, natDegree_q]; norm_num)⟩).2

/-- `X ^ 2 mod (X ^ 2 + 1) = 1` over `F_2`. -/
private lemma X_sq_modByMonic_r : (X ^ 2 : (ZMod 2)[X]) %ₘ (X ^ 2 + 1) = 1 :=
  (div_modByMonic_unique 1 1 monic_r ⟨by linear_combination two_eq_zero,
    degree_lt_degree (by rw [natDegree_one, natDegree_r]; norm_num)⟩).2

/-- `X ^ 2 + X + 1` is irreducible over `F_2` (degree `2`, no roots). -/
private lemma irreducible_q : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_q, Finset.mem_Icc]; omega) fun x => ?_
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]
  revert x; decide

/-- `X ^ 2` is not square-free (it is divisible by `X ^ 2`), over any field.
Catalogue: nt-def-square-free-polynomial. -/
theorem not_squarefree_X_sq {K : Type*} [Field K] : ¬ Squarefree (X ^ 2 : K[X]) :=
  fun h => not_isUnit_X (h X ⟨1, by ring⟩)

/-- `X (X - 1)` is square-free, over any field.
Catalogue: nt-def-square-free-polynomial. -/
theorem squarefree_X_mul_X_sub_one {K : Type*} [Field K] : Squarefree (X * (X - C 1) : K[X]) :=
  (separable_X.mul separable_X_sub_C ⟨1, -1, by rw [map_one]; ring⟩).squarefree

/-- Degenerate: `0` is not square-free (it is divisible by `X ^ 2`), over any field.
Catalogue: nt-def-square-free-polynomial. -/
theorem not_squarefree_zero' {K : Type*} [Field K] : ¬ Squarefree (0 : K[X]) :=
  not_squarefree_zero

/-- `X ^ 2 (X - 1)` has the square-free decomposition `((X - 1, 1), (X, 2))`, over any
field. Catalogue: nt-def-square-free-decomposition. -/
theorem isSquarefreeDecomposition_X_sq_mul_X_sub_one {K : Type*} [Field K] :
    IsSquarefreeDecomposition (X ^ 2 * (X - C 1) : K[X]) [(X - C 1, 1), (X, 2)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (X_sub_C_ne_zero 1), natDegree_X_pow,
      natDegree_X_sub_C]
    norm_num
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨monic_X_sub_C 1, by rw [natDegree_X_sub_C]; norm_num,
        (irreducible_X_sub_C 1).squarefree, one_pos⟩
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨monic_X, by rw [natDegree_X]; norm_num, irreducible_X.squarefree, two_pos⟩
  · rw [List.map_cons, List.map_cons, List.map_nil, List.pairwise_pair]
    exact ⟨-1, 1, by rw [map_one]; ring⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring

/-- Non-instance: `((X ^ 2, 1))` is not a square-free decomposition of `X ^ 2`, since `X ^ 2` is
not square-free. Catalogue: nt-def-square-free-decomposition. -/
theorem not_isSquarefreeDecomposition_X_sq_single {K : Type*} [Field K] :
    ¬ IsSquarefreeDecomposition (X ^ 2 : K[X]) [(X ^ 2, 1)] := fun ⟨_, h, _, _⟩ =>
  not_squarefree_X_sq (h _ (List.mem_singleton_self _)).2.2.1

/-- Non-instance: `((X, 1), (X, 1))` is not a square-free decomposition of `X ^ 2 = X · X`, since
the bases are not pairwise relatively prime. Catalogue: nt-def-square-free-decomposition. -/
theorem not_isSquarefreeDecomposition_X_X {K : Type*} [Field K] :
    ¬ IsSquarefreeDecomposition (X ^ 2 : K[X]) [(X, 1), (X, 1)] := fun ⟨_, _, h, _⟩ => by
  rw [List.map_cons, List.map_cons, List.map_nil, List.pairwise_pair] at h
  exact not_isUnit_X (isCoprime_self.mp h)

/-- Degenerate: the constant `1` (degree `0`) has no square-free decomposition, not even the empty
one. Catalogue: nt-def-square-free-decomposition. -/
theorem not_isSquarefreeDecomposition_one {K : Type*} [Field K] :
    ¬ IsSquarefreeDecomposition (1 : K[X]) [] := fun ⟨h, _⟩ => by simp at h

/-- The `p`-th root of `X ^ 2` over `F_2` is `X`. Catalogue:
nt-con-algorithm-sfd-square-free-decomposition. -/
theorem pthRootPoly_X_sq : pthRootPoly (X ^ 2 : (ZMod 2)[X]) = X := by
  simp [pthRootPoly, contract, Finset.sum_range_succ, coeff_X_pow, ZMod.ringChar_zmod_n,
    monomial_one_one_eq_X]

/-- Over `F_2`, Algorithm SFD on `X ^ 2` (where `D(X ^ 2) = 0`, so a `p`-th root is taken) outputs
`((X, 2))`. Catalogue: nt-con-algorithm-sfd-square-free-decomposition. -/
theorem squarefreeDecomposition_X_sq_zmodTwo :
    squarefreeDecomposition (X ^ 2 : (ZMod 2)[X]) = [(X, 2)] := by
  have hD : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_X_sq, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul]
  have hg : normalize (EuclideanDomain.gcd (X : (ZMod 2)[X]) 1) = 1 :=
    normalize_gcd_eq monic_one (one_dvd _) dvd_rfl fun _ _ h => h
  have hX2 : (X ^ 2 : (ZMod 2)[X]) ≠ 1 := ne_one_of_natDegree_two (natDegree_X_pow 2)
  have hX1 : (X : (ZMod 2)[X]) ≠ 1 := X_ne_one'
  rw [squarefreeDecomposition, hD, EuclideanDomain.gcd_zero_right,
    (monic_X_pow 2).normalize_eq_self, divByMonic_self_eq_one (monic_X_pow 2), natDegree_X_pow]
  simp [squarefreeDecompositionLoop, pthRootPoly_X_sq, hg, hX2, hX1, ZMod.ringChar_zmod_n,
    divByMonic_self_eq_one monic_X]

/-- Over `F_3`, Algorithm SFD on `X ^ 2` (where `gcd(X ^ 2, D(X ^ 2)) = X`) outputs `((X, 2))`: the
multiplicity is counted by the inner loop. Catalogue:
nt-con-algorithm-sfd-square-free-decomposition. -/
theorem squarefreeDecomposition_X_sq_zmodThree :
    squarefreeDecomposition (X ^ 2 : (ZMod 3)[X]) = [(X, 2)] := by
  have h4 : (X : (ZMod 3)[X]) = C 2 * (C 2 * X) := by
    rw [← mul_assoc, ← C_mul, show (2 * 2 : ZMod 3) = 1 by decide, C_1, one_mul]
  have hg : normalize (EuclideanDomain.gcd (X ^ 2 : (ZMod 3)[X]) (C 2 * X)) = X :=
    normalize_gcd_eq monic_X (dvd_pow_self X two_ne_zero) (dvd_mul_left X (C 2)) fun d _ h => by
      rw [h4]; exact dvd_mul_of_dvd_right h _
  have hdiv : (X ^ 2 : (ZMod 3)[X]) /ₘ X = X := by
    rw [sq, mul_divByMonic_cancel_left _ monic_X]
  have hX1 : (X : (ZMod 3)[X]) ≠ 1 := X_ne_one'
  rw [squarefreeDecomposition, derivative_X_sq, hg, hdiv, natDegree_X_pow]
  simp [squarefreeDecompositionLoop, hdiv, hX1, monic_X.normalize_eq_self,
    divByMonic_self_eq_one monic_X]

/-- Over every finite field, the `p`-th root of a constant `C a` is a `p`-th root: its `p`-th
power is `C a` (the coefficient map `a ↦ a ^ (q / p)` of eq. (20.2) inverts Frobenius, since
`a ^ q = a`). Catalogue: nt-con-algorithm-sfd-square-free-decomposition. -/
theorem pthRootPoly_C_pow_ringChar {K : Type*} [Field K] [Fintype K] (a : K) :
    pthRootPoly (C a) ^ ringChar K = C a := by
  obtain ⟨w, -, hq⟩ := FiniteField.card K (ringChar K)
  have hdvd : ringChar K ∣ Fintype.card K := by
    rw [hq]; exact dvd_pow_self _ (by
      intro h; rw [h, pow_zero] at hq; exact Fintype.one_lt_card.ne' hq)
  simp only [pthRootPoly, contract_C, natDegree_C, zero_add, Finset.sum_range_one, coeff_C_zero,
    monomial_zero_left, ← C_pow, ← pow_mul, Nat.div_mul_cancel hdvd, FiniteField.pow_card]

/-- Degenerate: over every finite field, Algorithm SFD on the constant `1` (degree `0`) outputs the
empty list. Catalogue: nt-con-algorithm-sfd-square-free-decomposition. -/
theorem squarefreeDecomposition_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    squarefreeDecomposition (1 : K[X]) = [] := by
  simp [squarefreeDecomposition, squarefreeDecompositionLoop]

/-- The monic irreducible factors of `X (X - 1) (X ^ 2 + X + 1)` over `F_2`. -/
private lemma normalizedFactors_f4 :
    normalizedFactors (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]) =
      X ::ₘ (X - C 1) ::ₘ (X ^ 2 + X + 1) ::ₘ 0 := by
  rw [normalizedFactors_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) monic_q.ne_zero,
    normalizedFactors_mul X_ne_zero (X_sub_C_ne_zero 1),
    normalizedFactors_irreducible irreducible_X,
    normalizedFactors_irreducible (irreducible_X_sub_C 1),
    normalizedFactors_irreducible irreducible_q, monic_X.normalize_eq_self,
    (monic_X_sub_C 1).normalize_eq_self, monic_q.normalize_eq_self]
  simp only [Multiset.singleton_add, Multiset.cons_add]
  rfl

/-- `deg (X (X - 1)) = 2`. -/
private lemma natDegree_X_mul_X_sub_one : (X * (X - C 1) : (ZMod 2)[X]).natDegree = 2 := by
  rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]

/-- `deg (X (X - 1) (X ^ 2 + X + 1)) = 4`. -/
private lemma natDegree_f4 : (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]).natDegree = 4 := by
  rw [natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) monic_q.ne_zero,
    natDegree_X_mul_X_sub_one, natDegree_q]

/-- `X (X - 1) (X ^ 2 + X + 1)` is square-free over `F_2`. -/
private lemma squarefree_f4 : Squarefree (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X]) := by
  rw [squarefree_iff_nodup_normalizedFactors
    (mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)) monic_q.ne_zero),
    normalizedFactors_f4, Multiset.nodup_cons, Multiset.nodup_cons, Multiset.nodup_cons,
    Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons]
  have h1 : (X : (ZMod 2)[X]) ≠ X - C 1 := fun h => by
    have := congrArg (coeff · 0) h; simp at this
  have h2 : (X : (ZMod 2)[X]) ≠ X ^ 2 + X + 1 := fun h => by
    have := congrArg natDegree h; rw [natDegree_X, natDegree_q] at this; omega
  have h3 : (X - C 1 : (ZMod 2)[X]) ≠ X ^ 2 + X + 1 := fun h => by
    have := congrArg natDegree h; rw [natDegree_X_sub_C, natDegree_q] at this; omega
  refine ⟨?_, ?_, Multiset.notMem_zero _, Multiset.nodup_zero⟩
  · rintro (h | h | h)
    exacts [h1 h, h2 h, Multiset.notMem_zero _ h]
  · rintro (h | h)
    exacts [h3 h, Multiset.notMem_zero _ h]

/-- The product of the degree-`1` factors of `X (X - 1) (X ^ 2 + X + 1)` is `X (X - 1)`. -/
private lemma prod_filter_one_f4 :
    ((normalizedFactors (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X])).filter
      fun h => h.natDegree = 1).prod = X * (X - C 1) := by
  rw [normalizedFactors_f4, Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_cons,
    Multiset.filter_zero, if_pos natDegree_X, if_pos (natDegree_X_sub_C 1),
    if_neg (by rw [natDegree_q]; norm_num)]
  simp

/-- The product of the degree-`2` factors of `X (X - 1) (X ^ 2 + X + 1)` is `X ^ 2 + X + 1`. -/
private lemma prod_filter_two_f4 :
    ((normalizedFactors (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X])).filter
      fun h => h.natDegree = 2).prod = X ^ 2 + X + 1 := by
  rw [normalizedFactors_f4, Multiset.filter_cons, Multiset.filter_cons, Multiset.filter_cons,
    Multiset.filter_zero, if_neg (by rw [natDegree_X]; norm_num),
    if_neg (by rw [natDegree_X_sub_C]; norm_num), if_pos natDegree_q]
  simp

/-- Over `F_2`, `((X (X - 1), 1), (X ^ 2 + X + 1, 2))` is the distinct-degree
factorization of `X (X - 1) (X ^ 2 + X + 1)`. Catalogue: nt-def-distinct-degree-factorization. -/
theorem isDistinctDegreeFactorization_X_mul_X_sub_one_mul :
    IsDistinctDegreeFactorization (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X])
      [(X * (X - C 1), 1), (X ^ 2 + X + 1, 2)] := by
  refine ⟨squarefree_f4, by rw [natDegree_f4]; norm_num, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ne_one_of_natDegree_two natDegree_X_mul_X_sub_one, prod_filter_one_f4.symm⟩
    · rw [List.mem_singleton] at hp
      subst hp
      exact ⟨ne_one_of_natDegree_two natDegree_q, prod_filter_two_f4.symm⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- Non-instance: over `F_2`, the one-term list `((f, 1))` is not a distinct-degree factorization
of `f = X (X - 1) (X ^ 2 + X + 1)`: the product of its degree-`1` factors is `X (X - 1) ≠ f`.
Catalogue: nt-def-distinct-degree-factorization. -/
theorem not_isDistinctDegreeFactorization_single :
    ¬ IsDistinctDegreeFactorization (X * (X - C 1) * (X ^ 2 + X + 1) : (ZMod 2)[X])
      [(X * (X - C 1) * (X ^ 2 + X + 1), 1)] := by
  rintro ⟨-, -, h, -⟩
  have h1 := (h _ (List.mem_singleton_self _)).2
  dsimp only at h1
  rw [prod_filter_one_f4] at h1
  have := congrArg natDegree h1
  rw [natDegree_f4, natDegree_X_mul_X_sub_one] at this
  omega

/-- Non-instance: `((X ^ 2, 1))` is not a distinct-degree factorization of `X ^ 2` over `F_2`
(the input must be square-free; `X ^ 2 = X · X` is the product of its degree-`1` factors with
multiplicity). Catalogue: nt-def-distinct-degree-factorization. -/
theorem not_isDistinctDegreeFactorization_X_sq :
    ¬ IsDistinctDegreeFactorization (X ^ 2 : (ZMod 2)[X]) [(X ^ 2, 1)] :=
  fun h => not_squarefree_X_sq h.1

/-- Over `F_2`, Algorithm DDF on `X ^ 2 + X = X (X + 1)` outputs `((X ^ 2 + X, 1))`.
Catalogue: nt-con-distinct-degree-factorization-algorithm. -/
theorem distinctDegreeFactorization_X_sq_add_X :
    distinctDegreeFactorization (X ^ 2 + X : (ZMod 2)[X]) = [(X ^ 2 + X, 1)] := by
  rw [distinctDegreeFactorization, X_modByMonic_of_two monic_p natDegree_p, natDegree_p]
  simp [distinctDegreeFactorizationLoop, X_sq_modByMonic_p, monic_p.normalize_eq_self,
    divByMonic_self_eq_one monic_p, ne_one_of_natDegree_two natDegree_p]

/-- Over `F_2`, Algorithm DDF on the irreducible `X ^ 2 + X + 1` finds nothing at `k = 1` and
outputs `((X ^ 2 + X + 1, 2))`. Catalogue: nt-con-distinct-degree-factorization-algorithm. -/
theorem distinctDegreeFactorization_X_sq_add_X_add_one :
    distinctDegreeFactorization (X ^ 2 + X + 1 : (ZMod 2)[X]) = [(X ^ 2 + X + 1, 2)] := by
  rw [distinctDegreeFactorization, X_modByMonic_of_two monic_q natDegree_q, natDegree_q]
  simp [distinctDegreeFactorizationLoop, X_sq_modByMonic_q, X_add_one_sq_modByMonic_q,
    monic_q.normalize_eq_self, ne_one_of_natDegree_two natDegree_q]

/-- Over `F_2`, Rabin's test accepts the irreducible `X ^ 2 + X + 1`.
Catalogue: nt-con-rabin-s-irreducibility-test. -/
theorem rabinIrreducibilityTest_X_sq_add_X_add_one :
    rabinIrreducibilityTest (X ^ 2 + X + 1 : (ZMod 2)[X]) = true := by
  simp [rabinIrreducibilityTest, rabinIrreducibilityTestLoop, natDegree_q,
    X_modByMonic_of_two monic_q natDegree_q, X_sq_modByMonic_q]

/-- Over `F_2`, Rabin's test rejects `X ^ 2`. Catalogue: nt-con-rabin-s-irreducibility-test. -/
theorem rabinIrreducibilityTest_X_sq : rabinIrreducibilityTest (X ^ 2 : (ZMod 2)[X]) = false := by
  have hX : (X : (ZMod 2)[X]) %ₘ X ^ 2 = X :=
    X_modByMonic_of_two (monic_X_pow 2) (natDegree_X_pow 2)
  have hg : normalize (EuclideanDomain.gcd (-X) (X ^ 2 : (ZMod 2)[X])) ≠ 1 :=
    normalize_gcd_ne_one not_isUnit_X (dvd_neg.mpr dvd_rfl) (dvd_pow_self X two_ne_zero)
  simp [rabinIrreducibilityTest, rabinIrreducibilityTestLoop, hX, hg]

/-- Over `F_2`, Rabin's test rejects `X ^ 2 + 1 = (X + 1) ^ 2`, whose only irreducible factor has
degree `1`. Catalogue: nt-con-rabin-s-irreducibility-test. -/
theorem rabinIrreducibilityTest_X_sq_add_one :
    rabinIrreducibilityTest (X ^ 2 + 1 : (ZMod 2)[X]) = false := by
  have hnu : ¬ IsUnit (X + 1 : (ZMod 2)[X]) := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    rw [show (X + 1 : (ZMod 2)[X]).natDegree = 1 by compute_degree!] at this
    exact one_ne_zero this
  have hg : normalize (EuclideanDomain.gcd (1 - X) (X ^ 2 + 1 : (ZMod 2)[X])) ≠ 1 :=
    normalize_gcd_ne_one hnu ⟨-1, by linear_combination two_eq_zero⟩
      ⟨X + 1, by linear_combination (-X) * two_eq_zero⟩
  simp [rabinIrreducibilityTest, rabinIrreducibilityTestLoop, natDegree_r,
    X_modByMonic_of_two monic_r natDegree_r, X_sq_modByMonic_r, hg]

/-- Degenerate: Rabin's test rejects the constant `1` (degree `0`), over every finite field.
Catalogue: nt-con-rabin-s-irreducibility-test. -/
theorem rabinIrreducibilityTest_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    rabinIrreducibilityTest (1 : K[X]) = false := by
  simp [rabinIrreducibilityTest]

/-- A coin sequence for Algorithm RIP over `F_2` with `ℓ = 2`: round `0` draws `(0, 0)` (candidate
`X ^ 2`), later rounds draw `(1, 1)` (candidate `X ^ 2 + X + 1`). -/
def ripCoins : ℕ → Fin 2 → ZMod 2 := fun n => if n = 0 then ![0, 0] else ![1, 1]

/-- The round-`0` candidate is `X ^ 2`. -/
private lemma ripCandidate_ripCoins_zero : ripCandidate 2 (ripCoins 0) = (X ^ 2 : (ZMod 2)[X]) := by
  simp [ripCandidate, ripCoins, Fin.sum_univ_two]

/-- The round-`1` candidate is `X ^ 2 + X + 1`. -/
private lemma ripCandidate_ripCoins_one :
    ripCandidate 2 (ripCoins 1) = (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  simp [ripCandidate, ripCoins, Fin.sum_univ_two]
  ring

/-- Over `F_2` with `ℓ = 2`, after one round on `ripCoins` Algorithm RIP has no output: the
candidate `X ^ 2` fails the test. Catalogue:
nt-con-algorithm-rip-random-generation-of-a-monic-irreducible-polyn. -/
theorem randomIrreduciblePolynomial_ripCoins_one :
    randomIrreduciblePolynomial 2 ripCoins 1 = none := by
  simp [randomIrreduciblePolynomial, ripCandidate_ripCoins_zero, rabinIrreducibilityTest_X_sq]

/-- Over `F_2` with `ℓ = 2`, after two rounds on `ripCoins` Algorithm RIP outputs the irreducible
`X ^ 2 + X + 1`. Catalogue: nt-con-algorithm-rip-random-generation-of-a-monic-irreducible-polyn. -/
theorem randomIrreduciblePolynomial_ripCoins_two :
    randomIrreduciblePolynomial 2 ripCoins 2 = some (X ^ 2 + X + 1) := by
  simp [randomIrreduciblePolynomial, ripCandidate_ripCoins_zero, ripCandidate_ripCoins_one,
    rabinIrreducibilityTest_X_sq, rabinIrreducibilityTest_X_sq_add_X_add_one]

/-- Degenerate: for `ℓ = 0` Algorithm RIP never outputs (there is no monic irreducible polynomial of
degree `0`), over every finite field and on every coin sequence. Catalogue:
nt-con-algorithm-rip-random-generation-of-a-monic-irreducible-polyn. -/
theorem randomIrreduciblePolynomial_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (ρ : ℕ → Fin 0 → K) (n : ℕ) : randomIrreduciblePolynomial 0 ρ n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [randomIrreduciblePolynomial, ih, ripCandidate, rabinIrreducibilityTest]

/-- Over `F_2` with `k = 1`, the trace polynomial is `X`. -/
private lemma edfTracePolynomial_zmodTwo_one : edfTracePolynomial (ZMod 2) 1 = X := by
  rw [edfTracePolynomial, ZMod.card, Nat.log_pow (by norm_num)]
  simp

/-- Over `F_2`, the EDF split of `X ^ 2 + X` at `α = [X]` is `{X, X + 1}`. -/
private lemma edfSplit_X_sq_add_X' : edfSplit 1 (X ^ 2 + X : (ZMod 2)[X]) X = {X, X + 1} := by
  have hM : (if ringChar (ZMod 2) = 2 then edfTracePolynomial (ZMod 2) 1
      else edfEulerPolynomial (ZMod 2) 1) = X := by
    rw [ZMod.ringChar_zmod_n, if_pos rfl, edfTracePolynomial_zmodTwo_one]
  have hgcd : EuclideanDomain.gcd (X : (ZMod 2)[X]) (X ^ 2 + X) = X :=
    EuclideanDomain.gcd_eq_left.mpr ⟨X + 1, by ring⟩
  have hne : ¬ ((X : (ZMod 2)[X]) = 1 ∨ (X : (ZMod 2)[X]) = X ^ 2 + X) := by
    rintro (h | h)
    · exact X_ne_one' h
    · have := congrArg natDegree h; rw [natDegree_p, natDegree_X] at this; norm_num at this
  have hdiv : (X ^ 2 + X : (ZMod 2)[X]) /ₘ X = X + 1 := by
    rw [show (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) by ring, mul_divByMonic_cancel_left _ monic_X]
  simp only [edfSplit, hM, X_comp, X_modByMonic_of_two monic_p natDegree_p, hgcd,
    monic_X.normalize_eq_self]
  rw [if_neg hne, hdiv]

/-- Over `F_2`, one round of the Cantor–Zassenhaus algorithm on `X ^ 2 + X` with `α = [X]` outputs
its two irreducible factors `{X, X + 1}` (Algorithm DDF alone returns `X ^ 2 + X` unsplit).
Catalogue: nt-con-cantor-zassenhaus-algorithm. -/
theorem cantorZassenhaus_X_sq_add_X :
    cantorZassenhaus (X ^ 2 + X : (ZMod 2)[X]) (fun _ _ => X) 1 = {X, X + 1} := by
  rw [cantorZassenhaus, distinctDegreeFactorization_X_sq_add_X]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.singleton_biUnion,
    equalDegreeFactorization, Finset.card_singleton, natDegree_p]
  rw [if_neg (by norm_num), edfSplit_X_sq_add_X']

/-- Over `F_2`, the Cantor–Zassenhaus algorithm returns the irreducible `X ^ 2 + X + 1` unsplit, on
every coin sequence. Catalogue: nt-con-cantor-zassenhaus-algorithm. -/
theorem cantorZassenhaus_X_sq_add_X_add_one (ρ : ℕ → (ZMod 2)[X] → (ZMod 2)[X]) :
    cantorZassenhaus (X ^ 2 + X + 1 : (ZMod 2)[X]) ρ 1 = {X ^ 2 + X + 1} := by
  simp [cantorZassenhaus, distinctDegreeFactorization_X_sq_add_X_add_one, equalDegreeFactorization,
    natDegree_q]

end FiniteField

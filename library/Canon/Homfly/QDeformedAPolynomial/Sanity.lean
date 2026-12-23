/-
Tests for Q-deformed A-polynomials.
-/
import Canon.Homfly.QDeformedAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.QDeformedExists
import Canon.Lemmas.Homfly.SymmetricColoured.QDeformedUnique
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Q-deformed A-polynomials

* two polynomials of one sequence differ by a unit;
* the unknot has `(x - 1) y - (a x - a⁻¹)`, unique up to a unit; `1` is none of its;
* the constant sequence one has `y - 1` and the zero sequence `1`;
* `a` and `q` of the coefficients go to those of the field;
* every knot has one;
* every sequence with a recursion has a Q-deformed A-polynomial after finitely many terms are left
  out, which is necessary for `1, 0, 0, …`.
-/

noncomputable section

namespace Homfly.QDeformedAPolynomialSanity

open Polynomial
open scoped LaurentPolynomial Manifold
open LaurentPolynomial (T)

/-- The variables of the coefficients go to those of the field. -/
theorem variables_to_field : laurentToAQField (LaurentPolynomial.C (T 1)) = (AQField.a : AQField) ∧
    laurentToAQField (T 1) = (AQField.q : AQField) := by
  constructor <;> simp [laurentToAQField]

/-- The polynomial is determined up to a unit of `ℤ[a^±1]`. -/
theorem unique {f : ℕ → AQField} {A A' : ℤ[T;T⁻¹][X][X]}
    (hA : IsQDeformedAPolynomial f A) (hA' : IsQDeformedAPolynomial f A') :
    ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A' = C (C r) * A :=
  SymColour.exists_unit_mul_eq_of_isQDeformedAPolynomial hA hA'

/-- The polynomial of the unknot. -/
theorem unknot : IsQDeformedAPolynomial symmetricUnknotValue
    (C (X - 1) * X - C (C (T 1) * X - C (T (-1)))) :=
  SymColour.isQDeformedAPolynomial_unknot

/-- It is unique up to units. -/
theorem unknot_unique {A : ℤ[T;T⁻¹][X][X]} (h : IsQDeformedAPolynomial symmetricUnknotValue A) :
    ∃ u : ℤ[T;T⁻¹][X], IsUnit u ∧ A = C u * (C (X - 1) * X - C (C (T 1) * X - C (T (-1)))) :=
  SymColour.exists_unit_eq_unknotAPoly h

/-- The unknot's polynomial is not `1`. -/
theorem unknot_ne_one : ¬ IsQDeformedAPolynomial symmetricUnknotValue 1 := fun h => by
  obtain ⟨u, hu, h1⟩ := unknot_unique h
  have h2 : u * (X - 1) = 0 := by
    simpa [coeff_C_mul, coeff_one, coeff_X, coeff_C] using (congrArg (fun p => p.coeff 1) h1).symm
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hu.ne_zero h3
  · exact X_sub_C_ne_zero (1 : ℤ[T;T⁻¹]) (by simpa using h3)

/-- The zero sequence has the polynomial `1`. -/
theorem zero_sequence : IsQDeformedAPolynomial (fun _ => 0) 1 :=
  ⟨1, Polynomial.isPrimitive_one, fun n => by simp [sum_def],
    fun β _ _ => by simp, by simp⟩

set_option maxSynthPendingDepth 5 in
/-- The constant sequence one has the polynomial `y - 1`. -/
theorem one_sequence : IsQDeformedAPolynomial (fun _ => 1) (X - 1) := by
  let γ : ℤ[T;T⁻¹][T;T⁻¹][X][X] :=
    Polynomial.X - (1 : ℤ[T;T⁻¹][T;T⁻¹][X][X])
  refine ⟨γ, ?_, fun n => ?_, fun β hβ hrec => ?_, by simp [γ]⟩
  · intro r hr
    simp only [γ, C_dvd_iff_dvd_coeff] at hr
    exact isUnit_of_dvd_one (by simpa [coeff_one] using hr 1)
  · simp only [γ, Polynomial.map_sub, map_X, Polynomial.map_one]
    rw [sum_def]
    have hs : (X - 1 : AQField[X][X]).support ⊆ Finset.range 2 := fun i hi => by
      simp only [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hi
      simp only [Finset.mem_range]
      by_contra hlt
      simp [show 1 ≠ i by omega, show i ≠ 0 by omega] at hi
    rw [Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.1 hi]; simp,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_X, coeff_one]
  · rw [show γ = Polynomial.X - C 1 by simp [γ], natDegree_X_sub_C]
    by_contra hlt
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (show β.natDegree = 0 by omega)
    refine hβ ?_
    rw [SymColour.eq_zero_of_eval_qsq (q := AQField.q) (p := c)
      (fun n hn => by simpa using SymColour.independent_AQField 0 n (Or.inr hn))
      (fun n => by simpa [← pow_mul] using hrec n), map_zero]

set_option maxSynthPendingDepth 5 in
/-- The constant sequence one does not have the polynomial `1`. -/
theorem one_sequence_ne_one : ¬ IsQDeformedAPolynomial (fun _ => (1 : AQField)) 1 := by
  rintro ⟨γ, -, hrec, hmin, hA⟩
  have hγ : γ.natDegree = 0 ∨ γ.natDegree ≠ 0 := em _
  rcases hγ with hγ | hγ
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hγ
    rw [map_C] at hrec
    have hc := SymColour.eq_zero_of_eval_qsq (q := AQField.q) (p := mapRingHom laurentToAQField c)
      (fun n hn => by simpa using SymColour.independent_AQField 0 n (Or.inr hn))
      (fun n => by simpa [← pow_mul] using hrec n)
    rw [coe_mapRingHom] at hc
    rw [Polynomial.map_eq_zero_iff SymColour.laurentToAQField_injective] at hc
    rw [hc] at hA
    simp at hA
  · have hrec1 : QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) (fun _ => (1 : AQField))
        (X - 1) := fun n => by
      rw [sum_def]
      have hs : (X - 1 : AQField[X][X]).support ⊆ Finset.range 2 := fun i hi => by
        simp only [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hi
        simp only [Finset.mem_range]
        by_contra hlt
        simp [show 1 ≠ i by omega, show i ≠ 0 by omega] at hi
      rw [Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.1 hi]; simp,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [coeff_X, coeff_one]
    have h1 := hmin (X - 1) (X_sub_C_ne_zero 1) hrec1
    rw [show (X - 1 : AQField[X][X]) = X - C 1 by simp, natDegree_X_sub_C] at h1
    obtain ⟨c₁, c₀, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h1
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X] at hrec
    have hc : mapRingHom laurentToAQField c₀ + mapRingHom laurentToAQField c₁ = 0 :=
      SymColour.eq_zero_of_eval_qsq (q := AQField.q)
        (fun n hn => by simpa using SymColour.independent_AQField 0 n (Or.inr hn))
        fun n => by
          simpa [← pow_mul] using
            (SymColour.sum_smul_linear _ _ _ (fun _ => 1) n).symm.trans (hrec n)
    rw [← map_add, coe_mapRingHom,
      Polynomial.map_eq_zero_iff SymColour.laurentToAQField_injective] at hc
    replace hc : c₀ = -c₁ := eq_neg_iff_add_eq_zero.2 hc
    have h2 := congrArg (fun p => p.coeff 1) hA
    have h3 := congrArg (fun p => p.coeff 0) hA
    simp [hc, coeff_one, coeff_C] at h2 h3
    simp [← h2] at h3

set_option maxSynthPendingDepth 5 in
/-- The square of `y - 1` is not the polynomial of the constant sequence one: its order is not
least. -/
theorem one_sequence_ne_square :
    ¬ IsQDeformedAPolynomial (fun _ => (1 : AQField)) ((X - 1) ^ 2) := by
  rintro ⟨γ, -, -, hmin, hA⟩
  have hrec1 : QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) (fun _ => (1 : AQField))
      (X - 1) := fun n => by
    rw [sum_def]
    have hs : (X - 1 : AQField[X][X]).support ⊆ Finset.range 2 := fun i hi => by
      simp only [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hi
      simp only [Finset.mem_range]
      by_contra hlt
      simp [show 1 ≠ i by omega, show i ≠ 0 by omega] at hi
    rw [Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.1 hi]; simp,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_X, coeff_one]
  have h1 := hmin (X - 1) (X_sub_C_ne_zero 1) hrec1
  rw [show (X - 1 : AQField[X][X]) = X - C 1 by simp, natDegree_X_sub_C] at h1
  have h2 : ((X - C 1) ^ 2 : ℤ[T;T⁻¹][X][X]).natDegree ≤ 1 := by
    rw [map_one, hA]
    exact natDegree_map_le.trans h1
  rw [natDegree_pow, natDegree_X_sub_C] at h2
  omega

/-- The zero polynomial is none of the zero sequence: its content is not a unit. -/
theorem zero_sequence_ne_zero : ¬ IsQDeformedAPolynomial (fun _ => 0) 0 := by
  rintro ⟨γ, hprim, -, hmin, hA⟩
  have h1 := hmin 1 one_ne_zero fun n => by simp [sum_def]
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 (h1.trans natDegree_one.le))
  have hu := (hprim c dvd_rfl).map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1))
  rw [map_C] at hA
  rw [C_eq_zero.1 hA.symm] at hu
  exact not_isUnit_zero hu

/-- A polynomial that vanishes at all powers of `q` is zero. -/
lemma eq_zero_of_eval_pow {p : AQField[X]} (hp : ∀ n : ℕ, p.eval ((AQField.q : AQField) ^ n) = 0) :
    p = 0 := by
  refine eq_zero_of_infinite_isRoot p
    (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (AQField.q : AQField) ^ n) ?_ hp)
  intro m n hmn
  by_contra hne
  refine SymColour.independent_AQField 0 ((m : ℤ) - n) (Or.inr (by omega)) ?_
  have h1 : AQField.q ^ m = AQField.q ^ n := Units.ext (by simpa using hmn)
  rw [zpow_zero, one_mul, zpow_sub, zpow_natCast, zpow_natCast, h1, mul_inv_cancel]

/-- The sum of a polynomial of order at most two. -/
lemma sum_order_two {K : Type*} [Field K] {β : K[X][X]} (h : β.natDegree ≤ 2) (x : K) (f : ℕ → K)
    (n : ℕ) : (β.sum fun i c => c.eval x • f (n + i)) = (β.coeff 0).eval x * f n +
      (β.coeff 1).eval x * f (n + 1) + (β.coeff 2).eval x * f (n + 2) := by
  rw [Polynomial.sum_over_range' _ (fun i => by simp) 3 (Nat.lt_succ_of_le h),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp

set_option maxSynthPendingDepth 5 in
/-- The sequence `q ^ (n²)` has the polynomial `y - x`: `x` stands for `q ^ (2 n)`. -/
theorem square_sequence :
    IsQDeformedAPolynomial (fun n => (AQField.q : AQField) ^ (n ^ 2)) (X - C X) := by
  let γ : ℤ[T;T⁻¹][T;T⁻¹][X][X] := Polynomial.X - Polynomial.C (Polynomial.C (T 1) * Polynomial.X)
  refine ⟨γ, fun r hr => ?_, fun n => ?_, fun β hβ hrec => ?_, ?_⟩
  · simp only [γ, C_dvd_iff_dvd_coeff] at hr
    exact isUnit_of_dvd_one (by simpa [coeff_C] using hr 1)
  · refine (sum_order_two (β := γ.map (mapRingHom laurentToAQField))
      (natDegree_map_le.trans ((natDegree_X_sub_C _).le.trans one_le_two))
      (((AQField.q : AQField) ^ 2) ^ n) (fun k => (AQField.q : AQField) ^ (k ^ 2)) n).trans ?_
    simp [γ, coeff_X, coeff_C, laurentToAQField]
    ring
  · rw [show γ.natDegree = 1 from natDegree_X_sub_C _]
    by_contra hlt
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (show β.natDegree = 0 by omega)
    refine hβ (C_eq_zero.2 (SymColour.eq_zero_of_eval_qsq (q := AQField.q) (p := c)
      (fun n hn => by simpa using SymColour.independent_AQField 0 n (Or.inr hn)) fun n => ?_))
    have h := hrec n
    rw [sum_C_index (by simp), add_zero, smul_eq_mul, ← pow_mul] at h
    exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ AQField.q.ne_zero)
  · simp [γ]

/-- A polynomial in `x²` and one in `x²` times `x³` cancel only if both vanish. -/
lemma no_order_one {c₀ c₁ : AQField[X]}
    (h : ∀ n : ℕ, c₀.eval (((AQField.q : AQField) ^ n) ^ 2) +
      c₁.eval (((AQField.q : AQField) ^ n) ^ 2) * ((AQField.q : AQField) ^ n) ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hz : expand AQField 2 c₀ + expand AQField 2 c₁ * X ^ 3 = 0 := eq_zero_of_eval_pow fun n => by
    simpa [expand_eval] using h n
  have h0 : c₀ = 0 := Polynomial.ext fun k => by
    have := congrArg (fun p => p.coeff (k * 2)) hz
    simp only [coeff_add, coeff_zero] at this
    rw [coeff_expand_mul two_pos, coeff_mul_X_pow'] at this
    split_ifs at this with h3
    · rw [coeff_expand two_pos, if_neg (by omega)] at this
      simpa using this
    · simpa using this
  rw [h0, map_zero, zero_add] at hz
  exact ⟨h0, expand_injective two_pos
    (((mul_eq_zero.1 hz).resolve_right (pow_ne_zero 3 X_ne_zero)).trans (map_zero _).symm)⟩

set_option maxSynthPendingDepth 5 in
/-- The sequence `q ^ (3 n (n - 1) / 2)` has the polynomial `y² - x³` and none of order one, as
`x` is the square of `q ^ n`. -/
theorem cubic_sequence :
    IsQDeformedAPolynomial (fun n => (AQField.q : AQField) ^ (3 * n.choose 2))
      (X ^ 2 - C (X ^ 3)) := by
  let γ : ℤ[T;T⁻¹][T;T⁻¹][X][X] :=
    Polynomial.X ^ 2 - Polynomial.C (Polynomial.C (T 3) * Polynomial.X ^ 3)
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  refine ⟨γ, fun r hr => ?_, fun n => ?_, fun β hβ hrec => ?_, ?_⟩
  · simp only [γ, C_dvd_iff_dvd_coeff] at hr
    have h2 := hr 2
    rw [coeff_sub, coeff_X_pow, if_pos rfl, coeff_C, if_neg two_ne_zero, sub_zero] at h2
    exact isUnit_of_dvd_one h2
  · refine (sum_order_two (β := γ.map (mapRingHom laurentToAQField))
      (natDegree_map_le.trans natDegree_X_pow_sub_C.le)
      (((AQField.q : AQField) ^ 2) ^ n)
      (fun k => (AQField.q : AQField) ^ (3 * k.choose 2)) n).trans ?_
    rw [show γ.map (mapRingHom laurentToAQField) = X ^ 2 -
      C ((C (T 3) * X ^ 3 : ℤ[T;T⁻¹][T;T⁻¹][X]).map laurentToAQField) by
      simp only [γ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, coe_mapRingHom]]
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    simp [laurentToAQField, zpow_ofNat, Nat.choose_succ_succ]
    ring
  · rw [show γ.natDegree = 2 from natDegree_X_pow_sub_C]
    by_contra hlt
    obtain ⟨c₁, c₀, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show β.natDegree ≤ 1 by omega)
    refine hβ ?_
    obtain ⟨h0, h1⟩ := no_order_one (c₀ := c₀) (c₁ := c₁) fun n => by
      refine (mul_eq_zero.1 (?_ : _ * (AQField.q : AQField) ^ (3 * n.choose 2) = 0)).resolve_right
        (pow_ne_zero _ hq)
      have h := (SymColour.sum_smul_linear c₀ c₁ (((AQField.q : AQField) ^ 2) ^ n)
        (fun k => (AQField.q : AQField) ^ (3 * k.choose 2)) n).symm.trans (hrec n)
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, pow_add, ← pow_mul, mul_comm 2 n,
        pow_mul] at h
      rw [← pow_mul (_ : AQField) n 3, mul_comm n 3]
      linear_combination h
    simp [h0, h1]
  · simp [γ]

/-! ### Existence -/

/-- **Every knot has a Q-deformed A-polynomial**, also after a twist by the powers of a unit. -/
theorem exists_of_knot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly K P) (u : AQFieldˣ) :
    ∃ A, IsQDeformedAPolynomial (fun n => (u : AQField) ^ n * P n) A :=
  SymColour.exists_isQDeformedAPolynomial hP u

/-- Leaving out `n` terms of a sequence multiplies `x` by `q ^ (2 n)`. -/
lemma opValue_tail (f : ℕ → AQField) (n m : ℕ) (β : AQField[X][X]) :
    SymColour.opValue ((AQField.q : AQField) ^ 2) (fun k => f (n + k)) m
      (β.map (compRingHom (C (((AQField.q : AQField) ^ 2) ^ n) * X))) =
        SymColour.opValue ((AQField.q : AQField) ^ 2) f (n + m) β := by
  rw [SymColour.opValue, SymColour.opValue,
    sum_over_range' _ (fun i => by simp) _ (Nat.lt_succ_of_le natDegree_map_le),
    sum_over_range' _ (fun i => by simp) _ (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [eval_comp, pow_add, add_assoc]

set_option maxSynthPendingDepth 5 in
/-- A shortest operator that kills the sequence from the `n`-th term on gives the polynomial of the
sequence without its first `n` terms. -/
lemma isQDeformedAPolynomial_tail {f : ℕ → AQField} {γ : ℤ[T;T⁻¹][T;T⁻¹][X][X]} {n : ℕ}
    (hγ : Polynomial.IsPrimitive (R := ℤ[T;T⁻¹][T;T⁻¹][X]) γ)
    (h : ∀ m, SymColour.opValue ((AQField.q : AQField) ^ 2) f (n + m)
      (γ.map (mapRingHom laurentToAQField)) = 0)
    (hmin : ∀ β : AQField[X][X], β ≠ 0 → QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) f β →
      γ.natDegree ≤ β.natDegree) :
    IsQDeformedAPolynomial (fun m => f (n + m))
      (γ.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1))) := by
  let q2 : AQField := (AQField.q : AQField) ^ 2
  have hq : q2 ≠ 0 := pow_ne_zero 2 AQField.q.ne_zero
  have hT : laurentToAQField (T (2 * n)) = q2 ^ n := by
    rw [show (T (2 * n) : ℤ[T;T⁻¹][T;T⁻¹]) = T 1 ^ (2 * n) by simp [LaurentPolynomial.T_pow],
      map_pow, variables_to_field.2, pow_mul]
  have hinv : ∀ {R : Type} [CommRing R] {a b : R}, a * b = 1 →
      (compRingHom (C b * X)).comp (compRingHom (C a * X)) = RingHom.id R[X] := fun h =>
    ringHom_ext (fun r => by simp) (by simp [← mul_assoc, ← C_mul, h])
  let s : ℤ[T;T⁻¹][T;T⁻¹][X] →+* ℤ[T;T⁻¹][T;T⁻¹][X] := compRingHom (C (T (2 * n)) * X)
  let s' : ℤ[T;T⁻¹][T;T⁻¹][X] →+* ℤ[T;T⁻¹][T;T⁻¹][X] := compRingHom (C (T (-(2 * n))) * X)
  have hs : s'.comp s = .id _ := hinv (by rw [← LaurentPolynomial.T_add]; simp)
  have hs' : s.comp s' = .id _ := hinv (by rw [← LaurentPolynomial.T_add]; simp)
  refine ⟨γ.map s, fun r hr => ?_, fun m => ?_, fun δ hδ hrec => ?_, ?_⟩
  · have h₁ : C (s' r) ∣ γ := by
      have := map_dvd (mapRingHom s') hr
      rwa [coe_mapRingHom, Polynomial.map_map, hs, Polynomial.map_id, map_C] at this
    have h₂ := (hγ _ h₁).map s
    rwa [← RingHom.comp_apply, hs', RingHom.id_apply] at h₂
  · refine Eq.trans ?_ (h m)
    rw [← opValue_tail, Polynomial.map_map, Polynomial.map_map]
    congr 2
    refine ringHom_ext (fun r => by simp [s]) ?_
    simp [s, hT, q2]
  · have hinj : Function.Injective (compRingHom (C (q2 ^ n)⁻¹ * X)) :=
      Function.LeftInverse.injective (g := compRingHom (C (q2 ^ n) * X)) fun p =>
        RingHom.congr_fun (hinv (inv_mul_cancel₀ (pow_ne_zero n hq))) p
    have h₀ : ∏ i ∈ Finset.range n, (X - C (q2 ^ i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _
    refine (natDegree_map_le.trans (hmin (C (∏ i ∈ Finset.range n, (X - C (q2 ^ i))) *
      δ.map (compRingHom (C (q2 ^ n)⁻¹ * X))) (mul_ne_zero (C_ne_zero.2 h₀)
        ((Polynomial.map_ne_zero_iff hinj).2 hδ)) fun k => ?_)).trans
          ((natDegree_C_mul_le _ _).trans natDegree_map_le)
    refine (SymColour.opValue_C_mul k _ _).trans ?_
    rcases lt_or_ge k n with hk | hk
    · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 hk) (by simp [q2]), zero_mul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [← opValue_tail, Polynomial.map_map, hinv (inv_mul_cancel₀ (pow_ne_zero n hq)),
        Polynomial.map_id, SymColour.isRecursion_iff.1 hrec, mul_zero]
  · rw [Polynomial.map_map]
    congr 1
    refine ringHom_ext (fun r => by simp [s]) ?_
    simp [s]

/-- Leaving out terms does not change the polynomial. -/
theorem tail {f : ℕ → AQField} {A : ℤ[T;T⁻¹][X][X]} (h : IsQDeformedAPolynomial f A) (n : ℕ) :
    IsQDeformedAPolynomial (fun m => f (n + m)) A := by
  obtain ⟨γ, hγ, hrec, hmin, rfl⟩ := h
  exact isQDeformedAPolynomial_tail hγ (fun m => hrec (n + m)) hmin

/-- **Existence for all sequences with a recursion**, after finitely many terms are left out. -/
theorem exists_tail {f : ℕ → AQField} {β : AQField[X][X]} (hβ : β ≠ 0)
    (hf : QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) f β) :
    ∃ A n₀, ∀ n ≥ n₀, IsQDeformedAPolynomial (fun m => f (n + m)) A := by
  classical
  let := laurentToAQField.toAlgebra
  have := SymColour.isFractionRing_laurentToAQField
  have := SymColour.uniqueFactorizationMonoid_laurent
  have hex : ∃ d, ∃ β : AQField[X][X], β ≠ 0 ∧
      QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) f β ∧ β.natDegree = d :=
    ⟨_, β, hβ, hf, rfl⟩
  obtain ⟨β, hβ, hf, hd⟩ := Nat.find_spec hex
  obtain ⟨c, γ, hc, hγ, rfl⟩ := SymColour.exists_isPrimitive (R := ℤ[T;T⁻¹][T;T⁻¹]) hβ
  have hinj : Function.Injective fun n : ℕ => ((AQField.q : AQField) ^ 2) ^ n := fun m n h => by
    simp only [← pow_mul] at h
    have := SymColour.pow_q_injective h
    omega
  obtain ⟨n₀, h₀⟩ := SymColour.eventually_of_C_mul hinj hc hf
  refine ⟨_, n₀, fun n hn => isQDeformedAPolynomial_tail hγ (fun m => h₀ _ (by omega))
    fun δ hδ h => ?_⟩
  calc γ.natDegree = (SymColour.opMap ℤ[T;T⁻¹][T;T⁻¹] AQField γ).natDegree :=
        (natDegree_map_eq_of_injective
          (map_injective _ SymColour.laurentToAQField_injective) γ).symm
    _ = _ := (natDegree_C_mul hc).symm
    _ ≤ δ.natDegree := hd.trans_le (Nat.find_le ⟨δ, hδ, h, rfl⟩)

/-- Terms may have to be left out: the sequence `1, 0, 0, …` has no polynomial, as `x̂ - 1` kills it
but no operator of order zero without common factor. -/
theorem single : ¬ ∃ A, IsQDeformedAPolynomial (Pi.single 0 1) A := by
  rintro ⟨_, γ, hγ, hrec, hmin, -⟩
  have h := hmin (C (X - 1)) (C_ne_zero.2 (X_sub_C_ne_zero 1)) fun n => by
    rw [sum_C_index (by simp)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 (h.trans_eq (natDegree_C _)))
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 (hγ c dvd_rfl)
  have h := hrec 0
  simp only [map_C, coe_mapRingHom] at h
  rw [sum_C_index (by simp)] at h
  exact (hr.map laurentToAQField).ne_zero (by simpa using h)

end Homfly.QDeformedAPolynomialSanity

end

import Canon.Cluster.LogCanonical
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Seeds reached from the indeterminates

The members of a family reached by mutations from the indeterminates of a field of rational
functions are quotients of polynomials that are positive at `(1, …, 1)`, so they are non-zero. So
mutations between such seeds can be undone, and two of them are joined by mutations through
seeds with non-zero members; the principal parts stay skew-symmetric.

## Main statements

* `Cluster.SkewSymmetrizableSeed.exists_chain_of_labelledReachable`.
-/

open MvPolynomial

namespace Cluster.SkewSymmetrizableSeed

variable {m : ℕ} {ex : Finset (Fin m)}

/-- A pair of families and matrices with non-zero members and skew-symmetric principal part. -/
abbrev IsRegularPair {F : Type*} [Field F] (S : (Fin m → F) × Matrix (Fin m) ex ℤ) : Prop :=
  (∀ i, S.1 i ≠ 0) ∧ ∀ i j : ex, S.2 i j = -S.2 j i

/-- A quotient of polynomials that are positive at `(1, …, 1)`. -/
abbrev IsPositiveQuotient (f : FractionRing (MvPolynomial (Fin m) ℚ)) : Prop :=
  ∃ p q : MvPolynomial (Fin m) ℚ, 0 < eval (fun _ => (1 : ℚ)) p ∧
    0 < eval (fun _ => (1 : ℚ)) q ∧ f = algebraMap _ _ p / algebraMap _ _ q

private theorem algebraMap_ne_zero_of_eval_pos {p : MvPolynomial (Fin m) ℚ}
    (h : 0 < eval (fun _ => (1 : ℚ)) p) :
    algebraMap _ (FractionRing (MvPolynomial (Fin m) ℚ)) p ≠ 0 :=
  fun e => h.ne' (by rw [IsFractionRing.injective _ _ (e.trans (map_zero _).symm), map_zero])

/-- A quotient of polynomials that are positive at `(1, …, 1)` is not zero. -/
theorem IsPositiveQuotient.ne_zero {f : FractionRing (MvPolynomial (Fin m) ℚ)}
    (h : IsPositiveQuotient f) : f ≠ 0 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h
  exact div_ne_zero (algebraMap_ne_zero_of_eval_pos hp) (algebraMap_ne_zero_of_eval_pos hq)

private theorem isPositiveQuotient_one :
    IsPositiveQuotient (1 : FractionRing (MvPolynomial (Fin m) ℚ)) :=
  ⟨1, 1, by simp, by simp, by simp⟩

private theorem IsPositiveQuotient.mul {f g : FractionRing (MvPolynomial (Fin m) ℚ)}
    (hf : IsPositiveQuotient f) (hg : IsPositiveQuotient g) : IsPositiveQuotient (f * g) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf
  obtain ⟨p', q', hp', hq', rfl⟩ := hg
  exact ⟨p * p', q * q', by rw [map_mul]; exact mul_pos hp hp',
    by rw [map_mul]; exact mul_pos hq hq', by rw [map_mul, map_mul, div_mul_div_comm]⟩

private theorem IsPositiveQuotient.add {f g : FractionRing (MvPolynomial (Fin m) ℚ)}
    (hf : IsPositiveQuotient f) (hg : IsPositiveQuotient g) : IsPositiveQuotient (f + g) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf
  obtain ⟨p', q', hp', hq', rfl⟩ := hg
  refine ⟨p * q' + q * p', q * q', by rw [map_add, map_mul, map_mul]; positivity,
    by rw [map_mul]; exact mul_pos hq hq', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul,
    div_add_div _ _ (algebraMap_ne_zero_of_eval_pos hq) (algebraMap_ne_zero_of_eval_pos hq')]

private theorem IsPositiveQuotient.div {f g : FractionRing (MvPolynomial (Fin m) ℚ)}
    (hf : IsPositiveQuotient f) (hg : IsPositiveQuotient g) : IsPositiveQuotient (f / g) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hg
  obtain ⟨p', q', hp', hq', rfl⟩ := hf
  exact ⟨q * p', q' * p, by rw [map_mul]; exact mul_pos hq hp',
    by rw [map_mul]; exact mul_pos hq' hp, by rw [map_mul, map_mul]; field_simp⟩

private theorem IsPositiveQuotient.prod {s : Finset (Fin m)} (e : Fin m → ℕ)
    {x : Fin m → FractionRing (MvPolynomial (Fin m) ℚ)} (h : ∀ i, IsPositiveQuotient (x i)) :
    IsPositiveQuotient (∏ i ∈ s, x i ^ e i) := by
  refine Finset.prod_induction _ _ (fun _ _ => IsPositiveQuotient.mul) isPositiveQuotient_one
    fun i _ => ?_
  generalize e i = n
  induction n with
  | zero => rw [pow_zero]; exact isPositiveQuotient_one
  | succ n ih => rw [pow_succ]; exact ih.mul (h i)

/-- The members of a family reached from the indeterminates are positive quotients. -/
theorem isPositiveQuotient_of_labelledReachable {B : Matrix (Fin m) ex ℤ}
    {S : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable (fun i => algebraMap (MvPolynomial (Fin m) ℚ) _ (X i), B) S) :
    ∀ i, IsPositiveQuotient (S.1 i) := by
  induction h with
  | refl => exact fun i => ⟨X i, 1, by simp, by simp, by simp⟩
  | tail _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    intro i
    simp only [mutationAt, Function.update_apply]
    split_ifs
    · exact (((IsPositiveQuotient.prod _ ih).add (IsPositiveQuotient.prod _ ih))).div (ih _)
    · exact ih i

/-- Matrix mutation keeps a skew-symmetric principal part skew-symmetric. -/
theorem principalPart_skew_matrixMutation {B : Matrix (Fin m) ex ℤ}
    (h : ∀ i j : ex, B i j = -B j i) (k i j : ex) :
    matrixMutation (fun l : ex => (l : Fin m)) B k i j =
      -matrixMutation (fun l : ex => (l : Fin m)) B k j i := by
  by_cases hi : i = k
  · subst hi
    rw [matrixMutation_of_eq _ B i i j (Or.inl rfl), matrixMutation_of_eq _ B i j i (Or.inr rfl),
      h i j]
  by_cases hj : j = k
  · subst hj
    rw [matrixMutation_of_eq _ B j i j (Or.inr rfl), matrixMutation_of_eq _ B j j i (Or.inl rfl),
      h i j]
  rw [matrixMutation_of_ne _ B k i j (Subtype.coe_ne_coe.2 hi) hj,
    matrixMutation_of_ne _ B k j i (Subtype.coe_ne_coe.2 hj) hi, h i j, h i k, h j k]
  rcases le_total 0 (B k i) with h1 | h1 <;> rcases le_total 0 (B k j) with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, neg_nonneg.2, neg_nonpos.2, h1, h2] <;> ring

/-- Mutating twice at a label gives the pair back when the new member there is not
zero. -/
theorem mutationAt_mutationAt_of_ne_zero {F : Type*} [Field F] {x : Fin m → F}
    {B : Matrix (Fin m) ex ℤ} {k : ex} (hk : B k k = 0)
    (h' : (mutationAt k x B).1 k ≠ 0) :
    mutationAt k (mutationAt k x B).1 (mutationAt k x B).2 = (x, B) := by
  have hcol : ∀ i, matrixMutation (fun l : ex => (l : Fin m)) B k i k = -B i k := fun i =>
    matrixMutation_of_eq _ B k i k (Or.inr rfl)
  simp only [mutationAt, Function.update_self] at h'
  refine Prod.ext (funext fun i => ?_) (matrixMutation_matrixMutation _ B k)
  simp only [mutationAt, hcol, neg_neg, Function.update_idem, Function.update_self]
  rcases eq_or_ne i (k : Fin m) with rfl | hi
  swap
  · rw [Function.update_of_ne hi]
  rw [Function.update_self]
  have e : ∀ (i : Fin m) (y : F) (n : ℕ), (B i k = 0 → n = 0) →
      Function.update x (k : Fin m) y i ^ n = x i ^ n := fun i y n hn => by
    rcases eq_or_ne i (k : Fin m) with rfl | hi
    · simp [hn hk]
    · rw [Function.update_of_ne hi]
  rw [Finset.prod_congr rfl fun i _ => e i _ (-B i k).toNat fun h0 => by rw [h0]; rfl,
    Finset.prod_congr rfl fun i _ => e i _ (B i k).toNat fun h0 => by rw [h0]; rfl,
    add_comm (∏ i, x i ^ (-B i k).toNat), div_div_eq_mul_div, mul_comm,
    mul_div_assoc, div_self fun h0 => h' (by rw [h0, zero_div]), mul_one]

/-- A pair reached from the indeterminates with a skew-symmetric principal part is regular. -/
theorem isRegularPair_of_labelledReachable {B : Matrix (Fin m) ex ℤ}
    (hB : ∀ i j : ex, B i j = -B j i)
    {S : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (h : LabelledReachable (fun i => algebraMap (MvPolynomial (Fin m) ℚ) _ (X i), B) S) :
    IsRegularPair S := by
  refine ⟨fun i => (isPositiveQuotient_of_labelledReachable h i).ne_zero, ?_⟩
  induction h with
  | refl => exact hB
  | tail _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    exact principalPart_skew_matrixMutation ih k

/-- Two pairs reached from the indeterminates are joined by mutations of regular pairs. -/
theorem exists_chain_of_labelledReachable {B : Matrix (Fin m) ex ℤ}
    (hB : ∀ i j : ex, B i j = -B j i)
    {S T : (Fin m → FractionRing (MvPolynomial (Fin m) ℚ)) × Matrix (Fin m) ex ℤ}
    (hS : LabelledReachable (fun i => algebraMap (MvPolynomial (Fin m) ℚ) _ (X i), B) S)
    (hT : LabelledReachable (fun i => algebraMap (MvPolynomial (Fin m) ℚ) _ (X i), B) T) :
    Relation.ReflTransGen (fun U V => IsRegularPair U ∧ ∃ k, V = mutationAt k U.1 U.2) T S := by
  have hfwd : ∀ {S}, LabelledReachable (fun i => algebraMap (MvPolynomial (Fin m) ℚ) _ (X i), B) S →
      Relation.ReflTransGen (fun U V => IsRegularPair U ∧ ∃ k, V = mutationAt k U.1 U.2)
        ((fun i => algebraMap (MvPolynomial (Fin m) ℚ)
          (FractionRing (MvPolynomial (Fin m) ℚ)) (X i)), B) S := fun {S} h => by
    induction h with
    | refl => exact .refl
    | tail hU hs ih => exact ih.tail ⟨isRegularPair_of_labelledReachable hB hU, hs⟩
  refine Relation.ReflTransGen.trans ?_ (hfwd hS)
  induction hT with
  | refl => exact .refl
  | @tail U V hU hs ih =>
    have hV := isRegularPair_of_labelledReachable hB (hU.tail hs)
    obtain ⟨k, rfl⟩ := hs
    have hreg := isRegularPair_of_labelledReachable hB hU
    refine .head ⟨hV, k, ?_⟩ ih
    exact (mutationAt_mutationAt_of_ne_zero (by have := hreg.2 k k; omega) (hV.1 k)).symm

end Cluster.SkewSymmetrizableSeed

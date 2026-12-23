import Canon.Cluster.FeedAVariety
import Canon.Cluster.FeedXVariety
import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.Cluster.UpperAlgebraExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the regular functions on cluster Poisson varieties and on `A_prin`

The values of the transformations of `A_prin`, their compatibility with those of the `A`- and
Poisson varieties, regular functions that are not constants, and functions that are Laurent
polynomials in the first seed without being regular.  In type `A₂` the five cluster variables with
principal coefficients are regular on `A_prin`, and for every quiver its algebra is the upper
cluster algebra of Fomin and Zelevinsky.
-/

noncomputable section

open MvPolynomial
open Cluster.UpperAlgebraExamples

namespace Cluster.UpperAlgebrasSanity

/-- A cyclic quiver with three vertices and the weights `1`, `2` and `3`. -/
def cyclic : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, -3; -1, 0, 2; 3, -2, 0]

/-- Values: at `0` the variable `A 0` becomes `(5 * 3 + 1) / 2`, at `1` the variable `A 1` becomes
`(7 + 2) / 3` and `t 0` becomes `5 * 7`; twice at `0` gives `A 0 / t 0`,
`t 0` and `t 1 / t 0`. -/
theorem principal_values :
    principalARun typeATwo [0] point = Sum.elim ![8, 3] ![1 / 5, 7] ∧
      principalARun typeATwo [1] point = Sum.elim ![2, 3] ![35, 1 / 7] ∧
      principalARun typeATwo [0, 0] point = Sum.elim ![2 / 5, 3] ![5, 7 / 5] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;> rcases s with i | i <;> fin_cases i <;> decide +kernel

/-- The map `X i = t i * ∏ j, A j ^ ε i j` to the cluster Poisson variety carries the
transformation to the Poisson one. -/
theorem principal_projection :
    (fun i => principalARun cyclic [0, 2, 1] (Sum.elim ![(2 : ℚ), 3, 5] ![7, 11, 13]) (.inr i) *
        ∏ j, principalARun cyclic [0, 2, 1] (Sum.elim ![(2 : ℚ), 3, 5] ![7, 11, 13]) (.inl j) ^
          [0, 2, 1].foldl (matrixMutation id) cyclic i j) =
      xMutationRun cyclic [0, 2, 1]
        fun i => ![(7 : ℚ), 11, 13] i * ∏ j, ![(2 : ℚ), 3, 5] j ^ cyclic i j := by
  funext i
  fin_cases i <;> decide +kernel

/-- At `t = 1` a mutation is that of the cluster `A`-variety. -/
theorem principal_eq_mutateA {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
    (g : RationalFeed I) (k i : I) (a : I → K) :
    principalARun g.ε [k] (Sum.elim a 1) (.inl i) = RationalFeed.mutateA g k a i := by
  simp [principalARun, principalAMutation, RationalFeed.mutateA, finprod_eq_prod_of_fintype,
    Function.update_apply]

/-- Two mutations at `k` are an automorphism of the initial torus by monomials in the coefficients:
`A k` is divided by `t k`, and `t i` is multiplied by `t k ^ ε i k`. -/
theorem principalARun_twice {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
    {ε : Matrix I I ℤ} {k : I} (hk : ε k k = 0) {z : I ⊕ I → K} (hz : ∀ s, z s ≠ 0)
    (h : z (.inr k) * ∏ j, z (.inl j) ^ (ε k j).toNat +
      ∏ j, z (.inl j) ^ (-ε k j).toNat ≠ 0) :
    principalARun ε [k, k] z =
      Sum.elim (Function.update (z ∘ Sum.inl) k (z (.inl k) / z (.inr k)))
        fun i => z (.inr i) * z (.inr k) ^ ε i k := by
  have hprod : ∀ (a : K) (e : I → ℕ), e k = 0 →
      ∏ j, Function.update (z ∘ Sum.inl) k a j ^ e j = ∏ j, z (.inl j) ^ e j := fun a e he =>
    Finset.prod_congr rfl fun j _ => by
      by_cases hj : j = k
      · simp [hj, he]
      · simp [hj]
  have hrow : ∀ j, matrixMutation id ε k k j = -ε k j := fun j => by simp [matrixMutation]
  have hcol : ∀ i, matrixMutation id ε k i k = -ε i k := fun i => by simp [matrixMutation]
  have h0 := hz (.inr k)
  have h1 := hz (.inl k)
  funext s
  rcases s with i | i
  · by_cases hi : i = k
    · subst hi
      simp only [principalARun, principalAMutation, Sum.elim_inl, Sum.elim_inr, if_true,
        Function.update_self, hrow, neg_neg, Sum.elim_comp_inl]
      rw [hprod _ (fun j => (-ε i j).toNat) (by simp [hk]),
        hprod _ (fun j => (ε i j).toNat) (by simp [hk])]
      field_simp
      ring
    · simp only [principalARun, principalAMutation, Sum.elim_inl, Sum.elim_comp_inl,
        Function.update_of_ne hi]
  · by_cases hi : i = k
    · subst hi
      simp only [principalARun, principalAMutation, Sum.elim_inr, if_true, inv_inv, hk, zpow_zero,
        mul_one]
    · simp only [principalARun, principalAMutation, Sum.elim_inr, if_neg hi, if_true, hcol]
      rw [inv_pow, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ h0,
        ← sub_eq_add_neg, Int.toNat_sub_toNat_neg]

/-- That automorphism keeps the Poisson coordinates `t i * ∏ j, A j ^ ε i j`. -/
theorem principalARun_twice_projection {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
    {ε : Matrix I I ℤ} {k : I} (hk : ε k k = 0) {z : I ⊕ I → K} (hz : ∀ s, z s ≠ 0)
    (h : z (.inr k) * ∏ j, z (.inl j) ^ (ε k j).toNat +
      ∏ j, z (.inl j) ^ (-ε k j).toNat ≠ 0) (i : I) :
    principalARun ε [k, k] z (.inr i) * ∏ j, principalARun ε [k, k] z (.inl j) ^ ε i j =
      z (.inr i) * ∏ j, z (.inl j) ^ ε i j := by
  rw [principalARun_twice hk hz h]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => z (.inl j) ^ ε i j) (Finset.mem_univ k),
    Function.update_self, div_zpow, Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.comp_apply]]
  field_simp [zpow_ne_zero (ε i k) (hz (.inr k))]

/-- In type `A₂` the Laurent monomial `1 / X 0` of the first seed is not regular: in the seed
after the mutation at `1` it is `1 / (y 0 * (1 + y 1))`. -/
theorem inv_coord_notMem_xUpperAlgebra {K : Type} [Field K] :
    (coord K (0 : Fin 2))⁻¹ ∉ xUpperAlgebra typeATwo K := by
  intro h
  have h' := Algebra.mem_iInf.1 h [1]
  set c : Fin 2 → Polynomial K := ![Polynomial.X, -1 + Polynomial.X] with hc
  refine not_isFiniteAlong_inv (c := c) (i := 0) rfl (isFiniteAlong_of_mem_adjoin ?_ h')
  have h0 : coord K (0 : Fin 2) ≠ 0 := coord_ne_zero 0
  have h1 : coord K (1 : Fin 2) ≠ 0 := coord_ne_zero 1
  have h2 : coord K (1 : Fin 2) + 1 ≠ 0 := by
    rw [show coord K (1 : Fin 2) + 1 = algebraMap (MvPolynomial (Fin 2) K) _ (X 1 + 1) by
      rw [map_add, map_one]]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) K)
      (FractionRing (MvPolynomial (Fin 2) K)))).2 fun e => ?_
    simpa using congrArg constantCoeff e
  have y0 : xMutationRun typeATwo [1] (coord K) 0 =
      coord K 0 * coord K 1 / (coord K 1 + 1) := by
    simp [xMutationRun, xMutationValue, typeATwo]
    field_simp
  have y1 : xMutationRun typeATwo [1] (coord K) 1 = (coord K 1)⁻¹ := by
    simp [xMutationRun, xMutationValue]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
  · refine ⟨X 0 * X 1, X 1 + 1, 1, 1, -1 + Polynomial.X, ?_, by simp, ?_, ?_⟩
    · change xMutationRun typeATwo [1] (coord K) 0 * _ = _
      rw [y0, map_add, map_one, map_mul]
      field_simp
    · simp [hc]
    · simp [hc]
  · refine ⟨1, X 1, 0, -1 + Polynomial.X, 1, ?_, by simp, ?_, ?_⟩
    · change xMutationRun typeATwo [1] (coord K) 1 * _ = _
      rw [y1, map_one, inv_mul_cancel₀ h1]
    · simp [hc]
    · simp
  · refine ⟨X 1 + 1, X 0 * X 1, 1, -1 + Polynomial.X, 1, ?_, by simp, ?_, ?_⟩
    · change (xMutationRun typeATwo [1] (coord K) 0)⁻¹ * _ = _
      rw [y0, map_add, map_one, map_mul]
      field_simp
    · simp [hc]
    · simp [hc]
  · refine ⟨X 1, 1, 0, 1, -1 + Polynomial.X, ?_, by simp, by simp, ?_⟩
    · change (xMutationRun typeATwo [1] (coord K) 1)⁻¹ * _ = _
      rw [y1, inv_inv, map_one, mul_one]
    · simp [hc]

/-- A rational function of the first seed with a pole in its torus is not regular. -/
theorem inv_one_add_notMem_xUpperAlgebra {K : Type} [Field K] :
    (1 + coord K (0 : Fin 1))⁻¹ ∉ xUpperAlgebra (0 : Matrix (Fin 1) (Fin 1) ℤ) K := by
  intro h
  have h' := Algebra.mem_iInf.1 h []
  set c : Fin 1 → Polynomial K := fun _ => -1 + Polynomial.X with hc
  have key : ¬ IsFiniteAlong c (1 + coord K (0 : Fin 1))⁻¹ := by
    rintro ⟨p, q, e, u, v, h1, h2, h3, h4⟩
    have hne : 1 + coord K (0 : Fin 1) ≠ 0 := by
      rw [show 1 + coord K (0 : Fin 1) = algebraMap (MvPolynomial (Fin 1) K) _ (1 + X 0) by
        rw [map_add, map_one]]
      refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1) K)
        (FractionRing (MvPolynomial (Fin 1) K)))).2 fun e => ?_
      simpa using congrArg constantCoeff e
    have h : algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) q =
        algebraMap _ _ ((1 + X 0) * p) := by
      rw [map_mul, ← h1, ← mul_assoc, map_add, map_one, mul_inv_cancel₀ hne, one_mul]
    have h5 := congrArg (aeval c) (IsFractionRing.injective _ _ h)
    rw [map_mul, map_add, map_one, aeval_X, hc, h4] at h5
    rw [hc] at h3
    rw [h3] at h5
    have h6 : Polynomial.X ^ e * u = Polynomial.X ^ e * (Polynomial.X * v) := by
      rw [h5]
      ring
    exact h2 (by simp [mul_left_cancel₀ (pow_ne_zero e Polynomial.X_ne_zero) h6])
  refine key (isFiniteAlong_of_mem_adjoin ?_ h')
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
  · exact ⟨X 0, 1, 0, 1, -1 + Polynomial.X, by simp [xMutationRun], by simp, by simp,
      by simp [hc]⟩
  · refine ⟨1, X 0, 0, -1 + Polynomial.X, 1, ?_, by simp, by simp [hc], by simp⟩
    simp [xMutationRun]

/-- A quotient of polynomials with positive values at `(1, …, 1)`. -/
def PosAtOne {σ : Type} (z : FractionRing (MvPolynomial σ ℚ)) : Prop :=
  ∃ p q : MvPolynomial σ ℚ, z * algebraMap _ _ q = algebraMap _ _ p ∧
    0 < eval (1 : σ → ℚ) p ∧ 0 < eval (1 : σ → ℚ) q

theorem PosAtOne.ne_zero {σ : Type} {z : FractionRing (MvPolynomial σ ℚ)} (h : PosAtOne z) :
    z ≠ 0 := by
  rintro rfl
  obtain ⟨p, q, h1, h2, -⟩ := h
  rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
  simp [h1] at h2

theorem PosAtOne.mul {σ : Type} {y z : FractionRing (MvPolynomial σ ℚ)} (hy : PosAtOne y)
    (hz : PosAtOne z) : PosAtOne (y * z) := by
  obtain ⟨p, q, h1, h2, h3⟩ := hy
  obtain ⟨p', q', k1, k2, k3⟩ := hz
  refine ⟨p * p', q * q', ?_, by simp; positivity, by simp; positivity⟩
  rw [map_mul, map_mul, ← h1, ← k1]
  ring

theorem PosAtOne.inv {σ : Type} {z : FractionRing (MvPolynomial σ ℚ)} (hz : PosAtOne z) :
    PosAtOne z⁻¹ := by
  have hne := hz.ne_zero
  obtain ⟨p, q, h1, h2, h3⟩ := hz
  refine ⟨q, p, ?_, h3, h2⟩
  rw [← h1]
  field_simp

theorem PosAtOne.one_add {σ : Type} {z : FractionRing (MvPolynomial σ ℚ)} (hz : PosAtOne z) :
    PosAtOne (1 + z) := by
  obtain ⟨p, q, h1, h2, h3⟩ := hz
  refine ⟨q + p, q, ?_, by simp; positivity, h3⟩
  rw [map_add, ← h1]
  ring

/-- In the Markov quiver and its opposite the mutation keeps the product of the coordinates, and
their positivity. -/
theorem markov_step (η : Matrix (Fin 3) (Fin 3) ℤ) (hη : η = markov ∨ η = -markov) (k : Fin 3)
    (x : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℚ)) (hx : ∀ i, PosAtOne (x i)) :
    xMutationValue η k x 0 * xMutationValue η k x 1 * xMutationValue η k x 2 = x 0 * x 1 * x 2 ∧
      (∀ i, PosAtOne (xMutationValue η k x i)) ∧
      (matrixMutation id η k = markov ∨ matrixMutation id η k = -markov) := by
  have h0 := (hx k).ne_zero
  have h1 := (hx k).one_add.ne_zero
  have h2 := (hx k).inv.one_add
  refine ⟨?_, fun i => ?_, ?_⟩
  · have h3 : x k + 1 ≠ 0 := by rwa [add_comm]
    rcases hη with rfl | rfl <;> fin_cases k <;>
      simp [xMutationValue, markov, show Int.sign 2 = 1 from rfl, sq] at * <;>
      field_simp <;> ring
  · rcases hη with rfl | rfl <;> fin_cases k <;> fin_cases i <;>
      simp [xMutationValue, markov, show Int.sign 2 = 1 from rfl] at * <;>
      first
      | exact (hx _).inv
      | exact (hx _).mul ((hx _).one_add.mul (hx _).one_add)
      | exact (hx _).mul (h2.mul h2).inv
      | (simp only [sq]; exact (hx _).mul ((hx _).one_add.mul (hx _).one_add))
      | (simp only [sq]; exact (hx _).mul (h2.mul h2).inv)
  · rcases hη with rfl | rfl
    · refine Or.inr ?_
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel
    · refine Or.inl ?_
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

/-- The product of the coordinates of the Markov quiver is the same in every seed, so it and
its inverse are regular. -/
theorem markov_prod_mem :
    coord ℚ (0 : Fin 3) * coord ℚ 1 * coord ℚ 2 ∈ xUpperAlgebra markov ℚ ∧
      (coord ℚ (0 : Fin 3) * coord ℚ 1 * coord ℚ 2)⁻¹ ∈ xUpperAlgebra markov ℚ := by
  have main : ∀ (ks : List (Fin 3)) (η : Matrix (Fin 3) (Fin 3) ℤ)
      (x : Fin 3 → FractionRing (MvPolynomial (Fin 3) ℚ)), η = markov ∨ η = -markov →
      (∀ i, PosAtOne (x i)) →
      xMutationRun η ks x 0 * xMutationRun η ks x 1 * xMutationRun η ks x 2 =
        x 0 * x 1 * x 2 := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons k ks ih =>
      intro η x hη hx
      obtain ⟨e, hp, hm⟩ := markov_step η hη k x hx
      exact (ih _ _ hm hp).trans e
  have pos : ∀ i, PosAtOne (coord ℚ (i : Fin 3)) := fun i =>
    ⟨X i, 1, by simp, by simp, by simp⟩
  have gen : ∀ (ks : List (Fin 3)) (i : Fin 3),
      xMutationRun markov ks (coord ℚ) i ∈ Algebra.adjoin ℚ
        (Set.range (xMutationRun markov ks (coord ℚ)) ∪
          Set.range fun i => (xMutationRun markov ks (coord ℚ) i)⁻¹) ∧
      (xMutationRun markov ks (coord ℚ) i)⁻¹ ∈ Algebra.adjoin ℚ
        (Set.range (xMutationRun markov ks (coord ℚ)) ∪
          Set.range fun i => (xMutationRun markov ks (coord ℚ) i)⁻¹) := fun ks i =>
    ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  constructor <;> refine Algebra.mem_iInf.2 fun ks => ?_
  · rw [← main ks markov (coord ℚ) (Or.inl rfl) pos]
    exact mul_mem (mul_mem (gen ks 0).1 (gen ks 1).1) (gen ks 2).1
  · rw [← main ks markov (coord ℚ) (Or.inl rfl) pos, mul_inv, mul_inv]
    exact mul_mem (mul_mem (gen ks 0).2 (gen ks 1).2) (gen ks 2).2

/-- Mutation at the source keeps the five functions. -/
theorem fiveFunctions_source {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : 1 + a ≠ 0) : fiveFunctions a b ⊆ fiveFunctions (b * (1 + a)) a⁻¹ := by
  intro z hz
  simp only [fiveFunctions, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (inv_inv _).symm)
  · refine Or.inr (Or.inr (Or.inl ?_))
    field_simp
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    field_simp
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    field_simp
    ring
  · exact Or.inl rfl

/-- Mutation at the sink keeps the five functions. -/
theorem fiveFunctions_sink {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hb1 : 1 + b ≠ 0) : fiveFunctions a b ⊆ fiveFunctions b⁻¹ (a * (1 + b⁻¹)⁻¹) := by
  intro z hz
  have hb2 : b + 1 ≠ 0 := by rwa [add_comm]
  have e : a * (1 + b⁻¹)⁻¹ = a * b / (1 + b) := by
    field_simp
    ring
  simp only [fiveFunctions, Set.mem_insert_iff, Set.mem_singleton_iff, e] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    field_simp
    ring
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ?_)
    rw [inv_div]
  · refine Or.inr (Or.inr (Or.inl ?_))
    field_simp
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    field_simp
    ring

/-- In type `A₂` the five functions `X 0`, `1 / X 1`, `(1 + X 1) / (X 0 * X 1)`,
`(1 + X 1 + X 0 * X 1) / X 0` and `X 1 * (1 + X 0)` are regular. -/
theorem fiveFunctions_subset_xUpperAlgebra :
    fiveFunctions (coord ℚ (0 : Fin 2)) (coord ℚ 1) ⊆
      (xUpperAlgebra typeATwo ℚ : Set (FractionRing (MvPolynomial (Fin 2) ℚ))) := by
  set a2' : Matrix (Fin 2) (Fin 2) ℤ := -typeATwo with ha2'
  have hm : ∀ k, matrixMutation id typeATwo k = a2' ∧ matrixMutation id a2' k = typeATwo := by
    intro k
    constructor <;> ext i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel
  have main : ∀ (ks : List (Fin 2)) (y : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ)),
      (∀ i, PosAtOne (y i)) →
      ∀ z, (z ∈ fiveFunctions (y 0) (y 1) → z ∈ Algebra.adjoin ℚ
          (Set.range (xMutationRun typeATwo ks y) ∪
            Set.range fun i => (xMutationRun typeATwo ks y i)⁻¹)) ∧
        (z ∈ fiveFunctions (y 1) (y 0) → z ∈ Algebra.adjoin ℚ
          (Set.range (xMutationRun a2' ks y) ∪
            Set.range fun i => (xMutationRun a2' ks y i)⁻¹)) := by
    intro ks
    induction ks with
    | nil =>
      intro y _ z
      set S := Algebra.adjoin ℚ (Set.range y ∪ Set.range fun i => (y i)⁻¹)
      have h : ∀ i, y i ∈ S ∧ (y i)⁻¹ ∈ S := fun i =>
        ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
      have five : ∀ i j, ∀ z ∈ fiveFunctions (y i) (y j), z ∈ S := by
        intro i j z hz
        simp only [fiveFunctions, Set.mem_insert_iff, Set.mem_singleton_iff, div_eq_mul_inv,
          mul_inv] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact (h i).1
        · exact (h j).2
        · exact mul_mem (add_mem (one_mem _) (h j).1) (mul_mem (h i).2 (h j).2)
        · exact mul_mem (add_mem (add_mem (one_mem _) (h j).1) (mul_mem (h i).1 (h j).1)) (h i).2
        · exact mul_mem (h j).1 (add_mem (one_mem _) (h i).1)
      exact ⟨five 0 1 z, five 1 0 z⟩
    | cons k ks ih =>
      intro y hy z
      have h0 := (hy 0).ne_zero
      have h1 := (hy 1).ne_zero
      have e0 : 1 + y 0 ≠ 0 := (hy 0).one_add.ne_zero
      have e1 : 1 + y 1 ≠ 0 := (hy 1).one_add.ne_zero
      have pos : ∀ η, η = typeATwo ∨ η = a2' → ∀ i, PosAtOne (xMutationValue η k y i) := by
        rintro η (rfl | rfl) i <;> fin_cases k <;> fin_cases i <;>
          simp [xMutationValue, typeATwo, ha2'] <;>
          first
          | exact (hy _).inv
          | exact (hy _).mul (hy _).one_add
          | exact (hy _).mul (hy _).inv.one_add.inv
      constructor <;> intro hz
      · rw [xMutationRun, (hm k).1]
        refine (ih _ (pos _ (Or.inl rfl)) z).2 ?_
        fin_cases k
        · simpa [xMutationValue, typeATwo] using fiveFunctions_source h0 h1 e0 hz
        · simpa [xMutationValue, typeATwo] using fiveFunctions_sink h0 h1 e1 hz
      · rw [xMutationRun, (hm k).2]
        refine (ih _ (pos _ (Or.inr rfl)) z).1 ?_
        fin_cases k
        · simpa [xMutationValue, typeATwo, ha2'] using fiveFunctions_sink h1 h0 e0 hz
        · simpa [xMutationValue, typeATwo, ha2'] using fiveFunctions_source h1 h0 e1 hz
  intro z hz
  refine Algebra.mem_iInf.2 fun ks =>
    (main ks _ (fun i => ⟨X i, 1, by simp, by simp, by simp⟩) z).1 hz

/-- Without arrows every seed has the coordinates or their inverses, and the regular functions
are all Laurent polynomials. -/
theorem xUpperAlgebra_zero {n : ℕ} {K : Type} [Field K] :
    xUpperAlgebra (0 : Matrix (Fin n) (Fin n) ℤ) K =
      Algebra.adjoin K (Set.range (coord K) ∪ Set.range fun i : Fin n => (coord K i)⁻¹) := by
  refine le_antisymm (iInf_le _ []) (le_iInf fun ks => Algebra.adjoin_le ?_)
  have h0 : ∀ k : Fin n, matrixMutation id (0 : Matrix (Fin n) (Fin n) ℤ) k = 0 := fun k => by
    ext i j
    simp [matrixMutation]
  have h : ∀ (ks : List (Fin n)) (x : Fin n → FractionRing (MvPolynomial (Fin n) K)) (i : Fin n),
      xMutationRun 0 ks x i = x i ∨ xMutationRun 0 ks x i = (x i)⁻¹ := by
    intro ks
    induction ks with
    | nil => exact fun x i => Or.inl rfl
    | cons k ks ih =>
      intro x i
      rw [xMutationRun, h0]
      have e : xMutationValue (0 : Matrix (Fin n) (Fin n) ℤ) k x i =
          if i = k then (x i)⁻¹ else x i := by
        rw [xMutationValue]
        split <;> simp_all
      rcases ih (xMutationValue 0 k x) i with h | h <;> rw [h, e] <;> split <;> simp
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases h ks (coord K) i with e | e
  · exact Algebra.subset_adjoin (Or.inl ⟨i, e⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨i, (congrArg Inv.inv e).trans (inv_inv _)⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨i, congrArg Inv.inv e⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨i, e⟩)

/-- A regular function on the cluster `X`-variety of a feed, which has integer coefficients, is
regular over `ℚ`. -/
theorem map_regularFunctions_mem {I : Type} [Fintype I] [DecidableEq I] (f : RationalFeed I)
    (φ : FractionRing (MvPolynomial I ℤ) →+* FractionRing (MvPolynomial I ℚ))
    (hφ : ∀ i, φ (algebraMap (MvPolynomial I ℤ) _ (X i)) = coord ℚ i)
    {z : FractionRing (MvPolynomial I ℤ)}
    (hz : z ∈ RationalFeed.clusterXVariety.regularFunctions f) :
    φ z ∈ xUpperAlgebra f.ε ℚ := by
  have val : ∀ (g : RationalFeed I) (k : I) (x : I → FractionRing (MvPolynomial I ℤ)),
      φ ∘ RationalFeed.mutateX g k x = xMutationValue g.ε k (φ ∘ x) := by
    intro g k x
    funext j
    simp only [RationalFeed.mutateX, xMutationValue, Function.comp_apply]
    split <;> simp [map_inv₀, map_zpow₀]
  have mat : ∀ (g : RationalFeed I) (k : I),
      (RationalFeed.ClusterTransformation.mutation g k).ε = matrixMutation id g.ε k := by
    intro g k
    ext i j
    simp [RationalFeed.ClusterTransformation.mutation,
      RationalFeed.ClusterTransformation.mutationMatrix, matrixMutation]
  refine Algebra.mem_iInf.2 fun ks => ?_
  have main : ∀ (ks : List I) {g : RationalFeed I} (c : RationalFeed.ClusterTransformation f g),
      ∃ (g' : RationalFeed I) (c' : RationalFeed.ClusterTransformation f g'),
        φ ∘ RationalFeed.clusterXVariety.coordinates
            (fun i => algebraMap (MvPolynomial I ℤ) _ (X i)) c' =
          xMutationRun g.ε ks (φ ∘ RationalFeed.clusterXVariety.coordinates
            (fun i => algebraMap (MvPolynomial I ℤ) _ (X i)) c) := by
    intro ks
    induction ks with
    | nil => exact fun c => ⟨_, c, rfl⟩
    | cons k ks ih =>
      intro g c
      obtain ⟨g', c', e⟩ := ih (c.mutate k)
      refine ⟨g', c', ?_⟩
      rw [e, mat, xMutationRun, ← val]
      rfl
  obtain ⟨g', c', e⟩ := main ks RationalFeed.ClusterTransformation.nil
  have e' : ∀ j, φ (RationalFeed.clusterXVariety.coordinates
      (fun i => algebraMap (MvPolynomial I ℤ) _ (X i)) c' j) =
      xMutationRun f.ε ks (coord ℚ) j := fun j => by
    refine (congrFun e j).trans ?_
    rw [show (φ ∘ RationalFeed.clusterXVariety.coordinates
      (fun i => algebraMap (MvPolynomial I ℤ) _ (X i))
      (RationalFeed.ClusterTransformation.nil (f := f))) = coord ℚ from funext hφ]
  simp only [RationalFeed.clusterXVariety.regularFunctions, Subring.mem_iInf] at hz
  have hz' := hz I inferInstance g' c'
  clear hz
  induction hz' using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [e']
      exact Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)
    · rw [map_inv₀, e']
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- With one index the cluster variables `A` and `(1 + t) / A` and the coefficient are regular
on `A_prin`. -/
theorem mem_aPrinUpperAlgebra {K : Type} [Field K] :
    coord K (Sum.inl 0 : Fin 1 ⊕ Fin 1) ∈ aPrinUpperAlgebra 0 K ∧
      coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) ∈ aPrinUpperAlgebra 0 K ∧
      (coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1))⁻¹ ∈ aPrinUpperAlgebra 0 K ∧
      (coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) + 1) / coord K (Sum.inl 0) ∈
        aPrinUpperAlgebra 0 K := by
  set A := coord K (Sum.inl 0 : Fin 1 ⊕ Fin 1) with hA
  set t := coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) with ht
  have hA0 : A ≠ 0 := coord_ne_zero _
  have ht0 : t ≠ 0 := coord_ne_zero _
  have h1 : t + 1 ≠ 0 := by
    rw [ht, show coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) + 1 =
      algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) K) _ (X (Sum.inr 0) + 1) by
        rw [map_add, map_one]]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) K)
      (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) K)))).2 fun e => ?_
    simpa using congrArg constantCoeff e
  have e0 : ∀ k : Fin 1, matrixMutation id (0 : Matrix (Fin 1) (Fin 1) ℤ) k = 0 := fun k => by
    ext i j
    simp [matrixMutation]
  have main : ∀ (ks : List (Fin 1)) (z : Fin 1 ⊕ Fin 1 → FractionRing _),
      (z (.inr 0) = t ∨ z (.inr 0) = t⁻¹) → (∃ j : ℤ, z (.inl 0) = A * t ^ j ∨
        z (.inl 0) = (t + 1) / A * t ^ j) →
      let y := principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks z
      (y (.inr 0) = t ∨ y (.inr 0) = t⁻¹) ∧ ∃ j : ℤ, y (.inl 0) = A * t ^ j ∨
        y (.inl 0) = (t + 1) / A * t ^ j := by
    intro ks
    induction ks with
    | nil => exact fun z h h' => ⟨h, h'⟩
    | cons k ks ih =>
      intro z h h'
      obtain rfl : k = 0 := Subsingleton.elim _ _
      simp only [principalARun, e0]
      refine ih _ ?_ ?_
      · rcases h with h | h <;> simp [principalAMutation, h]
      · obtain ⟨j, hj⟩ := h'
        rcases h with h | h <;> rcases hj with hj | hj
        · exact ⟨-j, Or.inr (by simp [principalAMutation, h, hj, zpow_neg]; field_simp)⟩
        · exact ⟨-j, Or.inl (by simp [principalAMutation, h, hj, zpow_neg]; field_simp)⟩
        · refine ⟨-j - 1, Or.inr ?_⟩
          simp [principalAMutation, h, hj, zpow_sub₀ ht0, zpow_neg]
          field_simp
          ring
        · refine ⟨-j - 1, Or.inl ?_⟩
          simp [principalAMutation, h, hj, zpow_sub₀ ht0, zpow_neg]
          field_simp
          ring
  have inv : ∀ (ks : List (Fin 1)) (S : Subalgebra K _), S = Algebra.adjoin K
      (Set.range (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K)) ∪
        Set.range fun i => (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K) i)⁻¹) →
      A ∈ S ∧ t ∈ S ∧ t⁻¹ ∈ S ∧ (t + 1) / A ∈ S := by
    rintro ks S rfl
    obtain ⟨h, j, hj⟩ := main ks (coord K) (Or.inl rfl) ⟨0, Or.inl (by simp [hA])⟩
    set S := Algebra.adjoin K
      (Set.range (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K)) ∪
        Set.range fun i => (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K) i)⁻¹)
    have ha : principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K) (.inl 0) ∈ S :=
      Algebra.subset_adjoin (Or.inl ⟨Sum.inl 0, rfl⟩)
    have hai : (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K) (.inl 0))⁻¹ ∈ S :=
      Algebra.subset_adjoin (Or.inr ⟨Sum.inl 0, rfl⟩)
    have hb : principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K) (.inr 0) ∈ S :=
      Algebra.subset_adjoin (Or.inl ⟨Sum.inr 0, rfl⟩)
    have hbi : (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) ks (coord K) (.inr 0))⁻¹ ∈ S :=
      Algebra.subset_adjoin (Or.inr ⟨Sum.inr 0, rfl⟩)
    have htS : t ∈ S ∧ t⁻¹ ∈ S := by
      rcases h with h | h <;> rw [h] at hb hbi
      · exact ⟨hb, hbi⟩
      · exact ⟨by simpa using hbi, hb⟩
    have hz : ∀ n : ℤ, t ^ n ∈ S := by
      rintro (n | n)
      · simpa using pow_mem htS.1 n
      · simpa [← inv_pow] using pow_mem htS.2 (n + 1)
    have hsum : t + 1 ∈ S := add_mem htS.1 (one_mem _)
    rcases hj with hj | hj <;> rw [hj] at ha hai
    · have e : A = A * t ^ j * t ^ (-j) := by
        rw [zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ ht0)]
      have e' : (t + 1) / A = (t + 1) * ((A * t ^ j)⁻¹ * t ^ j) := by
        field_simp
      exact ⟨e ▸ mul_mem ha (hz _), htS.1, htS.2, e' ▸ mul_mem hsum (mul_mem hai (hz _))⟩
    · have e : A = (t + 1) * (((t + 1) / A * t ^ j)⁻¹ * t ^ j) := by
        field_simp
      have e' : (t + 1) / A = (t + 1) / A * t ^ j * t ^ (-j) := by
        rw [zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ ht0)]
      exact ⟨e ▸ mul_mem hsum (mul_mem hai (hz _)), htS.1, htS.2, e' ▸ mul_mem ha (hz _)⟩
  exact ⟨Algebra.mem_iInf.2 fun ks => (inv ks _ rfl).1,
    Algebra.mem_iInf.2 fun ks => (inv ks _ rfl).2.1,
    Algebra.mem_iInf.2 fun ks => (inv ks _ rfl).2.2.1,
    Algebra.mem_iInf.2 fun ks => (inv ks _ rfl).2.2.2⟩

/-- The inverse of a cluster variable is not regular on `A_prin`. -/
theorem inv_notMem_aPrinUpperAlgebra {K : Type} [Field K] :
    (coord K (Sum.inl 0 : Fin 1 ⊕ Fin 1))⁻¹ ∉ aPrinUpperAlgebra 0 K := by
  intro h
  have h' := Algebra.mem_iInf.1 h [0]
  set c : Fin 1 ⊕ Fin 1 → Polynomial K :=
    Sum.elim (fun _ => Polynomial.X) fun _ => -1 + Polynomial.X with hc
  refine not_isFiniteAlong_inv (c := c) (i := .inl 0) rfl (isFiniteAlong_of_mem_adjoin ?_ h')
  have hA : coord K (Sum.inl 0 : Fin 1 ⊕ Fin 1) ≠ 0 := coord_ne_zero _
  have ht : coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) ≠ 0 := coord_ne_zero _
  have h1 : coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) + 1 ≠ 0 := by
    rw [show coord K (Sum.inr 0 : Fin 1 ⊕ Fin 1) + 1 =
      algebraMap (MvPolynomial (Fin 1 ⊕ Fin 1) K) _ (X (Sum.inr 0) + 1) by
        rw [map_add, map_one]]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1 ⊕ Fin 1) K)
      (FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) K)))).2 fun e => ?_
    simpa using congrArg constantCoeff e
  have yA : principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) [0] (coord K) (.inl 0) =
      (coord K (Sum.inr 0) + 1) / coord K (Sum.inl 0) := by
    simp [principalARun, principalAMutation, div_eq_inv_mul]
  have yt : principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) [0] (coord K) (.inr 0) =
      (coord K (Sum.inr 0))⁻¹ := by
    simp [principalARun, principalAMutation]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases i with i | i <;> fin_cases i
  · refine ⟨X (.inr 0) + 1, X (.inl 0), 1, 1, 1, ?_, by simp, by simp [hc], by simp [hc]⟩
    change principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) [0] (coord K) (.inl 0) * _ = _
    rw [yA, map_add, map_one, div_mul_cancel₀ _ hA]
  · refine ⟨1, X (.inr 0), 0, -1 + Polynomial.X, 1, ?_, by simp, by simp [hc], by simp⟩
    change principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) [0] (coord K) (.inr 0) * _ = _
    rw [yt, map_one, inv_mul_cancel₀ ht]
  · refine ⟨X (.inl 0), X (.inr 0) + 1, 1, 1, 1, ?_, by simp, by simp [hc], by simp [hc]⟩
    change (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) [0] (coord K) (.inl 0))⁻¹ * _ = _
    rw [yA, map_add, map_one, inv_div, div_mul_cancel₀ _ h1]
  · refine ⟨X (.inr 0), 1, 0, 1, -1 + Polynomial.X, ?_, by simp, by simp, by simp [hc]⟩
    change (principalARun (0 : Matrix (Fin 1) (Fin 1) ℤ) [0] (coord K) (.inr 0))⁻¹ * _ = _
    rw [yt, inv_inv, map_one, mul_one]

section PrincipalCoefficients

/-- The product `∏ l, T l ^ e l`. -/
def coeffMonomial {I : Type} [Fintype I] {K : Type} [Field K] (T : I → K) (e : I → ℤ) : K :=
  ∏ l, T l ^ e l

/-- The seeds of Fomin and Zelevinsky with principal coefficients, for the exchange matrix
`εᵀ`: the coefficient of `i` is the monomial `∏ l, T l ^ c i l`, its sum with `1` in the tropical
semifield has the exponent `c i ⊓ 0`, and the exchange relation uses the normalised pair. -/
def fzRun {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K] (T : I → K) :
    Matrix I I ℤ → List I → (I → I → ℤ) → (I → K) → I → K
  | _, [], _, x => x
  | ε, k :: ks, c, x =>
    fzRun T (matrixMutation id ε k) ks
      (fun i => if i = k then -c k else c i + ((ε i k).toNat : ℤ) • c k - ε i k • (c k ⊓ 0))
      (Function.update x k ((x k)⁻¹ *
        (coeffMonomial T (c k ⊔ 0) * ∏ j, x j ^ (ε k j).toNat +
          coeffMonomial T (-c k ⊔ 0) * ∏ j, x j ^ (-ε k j).toNat)))

section FominZelevinsky

variable {I : Type} [Fintype I] {K : Type} [Field K] {T : I → K}

theorem coeffMonomial_add (hT : ∀ l, T l ≠ 0) (e f : I → ℤ) :
    coeffMonomial T (e + f) = coeffMonomial T e * coeffMonomial T f := by
  simp [coeffMonomial, ← Finset.prod_mul_distrib, zpow_add₀ (hT _)]

theorem coeffMonomial_neg (e : I → ℤ) : coeffMonomial T (-e) = (coeffMonomial T e)⁻¹ := by
  simp [coeffMonomial, zpow_neg, Finset.prod_inv_distrib]

theorem coeffMonomial_zero : coeffMonomial T 0 = 1 := by
  simp [coeffMonomial]

theorem coeffMonomial_smul (n : ℤ) (e : I → ℤ) :
    coeffMonomial T (n • e) = coeffMonomial T e ^ n := by
  simp [coeffMonomial, ← Finset.prod_zpow, ← zpow_mul, mul_comm n]

theorem prod_mul_coeffMonomial_pow (hT : ∀ l, T l ≠ 0) (x : I → K) (m : I → I → ℤ) (n : I → ℕ)
    (s : Finset I) :
    ∏ j ∈ s, (x j * coeffMonomial T (m j)) ^ n j =
      (∏ j ∈ s, x j ^ n j) * coeffMonomial T (∑ j ∈ s, (n j : ℤ) • m j) := by
  induction s using Finset.cons_induction with
  | empty => simp [coeffMonomial_zero]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, coeffMonomial_add hT,
      coeffMonomial_smul, zpow_natCast, ih, mul_pow]
    ring

theorem zpow_mem_of_inv_mem {F : Type} [Field F] [Algebra K F] {S : Subalgebra K F} {a : F}
    (h : a ∈ S) (h' : a⁻¹ ∈ S) : ∀ n : ℤ, a ^ n ∈ S
  | .ofNat n => by simpa using pow_mem h n
  | .negSucc n => by simpa [← inv_pow] using pow_mem h' (n + 1)

variable [DecidableEq I]

/-- The transformation of `A_prin` gives the variables of Fomin and Zelevinsky times monomials in
the initial coefficients, and monomials as coefficients. -/
theorem principalARun_eq_fzRun (hT : ∀ l, T l ≠ 0) (ks : List I) :
    ∀ (ε : Matrix I I ℤ) (c m : I → I → ℤ) (x : I → K) (z : I ⊕ I → K),
      (∀ i j, ε i j = -ε j i) → (∀ i, z (.inl i) = x i * coeffMonomial T (m i)) →
      (∀ i, z (.inr i) = coeffMonomial T (c i - ∑ j, ε i j • m j)) →
      ∃ m' e' : I → I → ℤ,
        (∀ i, principalARun ε ks z (.inl i) = fzRun T ε ks c x i * coeffMonomial T (m' i)) ∧
          ∀ i, principalARun ε ks z (.inr i) = coeffMonomial T (e' i) := by
  induction ks with
  | nil => exact fun ε c m x z _ hA ht => ⟨m, fun i => c i - ∑ j, ε i j • m j, hA, ht⟩
  | cons k ks ih =>
    intro ε c m x z hε hA ht
    have hd : ∀ i, ε i i = 0 := fun i => by have := hε i i; omega
    have pos : ∀ a b : ℤ,
        (|a| * b + a * |b|) / 2 = a.toNat * b.toNat - (-a).toNat * (-b).toNat := by
      intro a b
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      all_goals
        simp [abs_of_nonneg, abs_of_nonpos, ha, hb, Int.toNat_eq_zero.2, neg_nonpos.2]
      all_goals ring_nf
      all_goals omega
    set Ep : I → ℤ := ∑ j, ((ε k j).toNat : ℤ) • m j with hEp
    set En : I → ℤ := ∑ j, ((-ε k j).toNat : ℤ) • m j with hEn
    have hE : ∑ j, ε k j • m j = Ep - En := by
      rw [hEp, hEn, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← sub_smul, Int.toNat_sub_toNat_neg]
    refine ih _ _ (Function.update m k (-m k + En + (c k ⊓ 0))) _ _ ?_ ?_ ?_
    · intro i j
      simp only [matrixMutation, Matrix.of_apply, id]
      by_cases h : i = k ∨ j = k
      · rw [if_pos h, if_pos h.symm, hε i j]
      · rw [if_neg h, if_neg fun h' => h h'.symm, pos, pos, hε i j, hε i k, hε k j, neg_neg,
          neg_neg]
        ring
    · intro i
      by_cases h : i = k
      · subst h
        simp only [principalAMutation, Sum.elim_inl, Function.update_self]
        have hprod : ∀ n : I → ℕ, ∏ j, z (.inl j) ^ n j =
            (∏ j, x j ^ n j) * coeffMonomial T (∑ j, (n j : ℤ) • m j) := fun n => by
          simp only [hA]
          exact prod_mul_coeffMonomial_pow hT x m n _
        rw [hprod, hprod, ← hEp, ← hEn, hA, ht, hE, mul_inv, ← coeffMonomial_neg]
        have e1 : c i - (Ep - En) + Ep = En + (c i ⊓ 0) + (c i ⊔ 0) := by
          funext l
          simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]
          omega
        have e2 : En = En + (c i ⊓ 0) + (-c i ⊔ 0) := by
          funext l
          simp only [Pi.add_apply, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, Pi.neg_apply]
          omega
        have a1 : coeffMonomial T (c i - (Ep - En)) * coeffMonomial T Ep =
            coeffMonomial T En * coeffMonomial T (c i ⊓ 0) * coeffMonomial T (c i ⊔ 0) := by
          rw [← coeffMonomial_add hT, ← coeffMonomial_add hT, ← coeffMonomial_add hT, e1]
        have a2 : coeffMonomial T En =
            coeffMonomial T En * coeffMonomial T (c i ⊓ 0) * coeffMonomial T (-c i ⊔ 0) := by
          rw [← coeffMonomial_add hT, ← coeffMonomial_add hT, ← e2]
        rw [coeffMonomial_add hT, coeffMonomial_add hT]
        linear_combination
          (x i)⁻¹ * coeffMonomial T (-m i) * (∏ j, x j ^ (ε i j).toNat) * a1 +
          (x i)⁻¹ * coeffMonomial T (-m i) * (∏ j, x j ^ (-ε i j).toNat) * a2
      · simp only [principalAMutation, Sum.elim_inl, Function.update_of_ne h, Function.comp_apply]
        exact hA i
    · intro i
      simp only [principalAMutation, Sum.elim_inr]
      by_cases h : i = k
      · subst h
        rw [if_pos rfl, if_pos rfl, ht, ← coeffMonomial_neg]
        congr 1
        have : ∑ j, matrixMutation id ε i i j • Function.update m i (-m i + En + (c i ⊓ 0)) j =
            -∑ j, ε i j • m j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj
            simp [matrixMutation, hd]
          · simp [matrixMutation, Function.update_of_ne hj]
        rw [this]
        abel
      · rw [if_neg h, if_neg h, ht, ht, ← zpow_natCast, ← coeffMonomial_smul,
          ← coeffMonomial_add hT]
        congr 1
        have row : ∀ j, matrixMutation id ε k i j • Function.update m k
              (-m k + En + (c k ⊓ 0)) j =
            ε i j • m j + ((ε i k).toNat : ℤ) • (((ε k j).toNat : ℤ) • m j) -
              ((-ε i k).toNat : ℤ) • (((-ε k j).toNat : ℤ) • m j) -
              if j = k then ε i k • (En + (c k ⊓ 0)) else 0 := by
          intro j
          by_cases hj : j = k
          · subst hj
            simp [matrixMutation, hd, smul_add]
            abel
          · simp only [matrixMutation, Matrix.of_apply, id, if_neg (not_or.2 ⟨h, hj⟩),
              Function.update_of_ne hj, pos, if_neg hj, sub_zero, add_smul, sub_smul, mul_smul]
            abel
        rw [Finset.sum_congr rfl fun j _ => row j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_ite_eq',
          if_pos (Finset.mem_univ k), ← hEp, ← hEn, hE]
        funext l
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have := Int.toNat_sub_toNat_neg (ε i k)
        linear_combination (En l) * this

/-- The coefficients of a seed and their inverses lie in the Laurent ring of every later seed. -/
theorem coeff_mem_adjoin_run {F : Type} [Field F] [Algebra K F] (ks : List I) :
    ∀ (ε : Matrix I I ℤ) (z : I ⊕ I → F), (∀ i, z (.inr i) ≠ 0) → ∀ i,
      z (.inr i) ∈ Algebra.adjoin K (Set.range (principalARun ε ks z) ∪
          Set.range fun i => (principalARun ε ks z i)⁻¹) ∧
        (z (.inr i))⁻¹ ∈ Algebra.adjoin K (Set.range (principalARun ε ks z) ∪
          Set.range fun i => (principalARun ε ks z i)⁻¹) := by
  induction ks with
  | nil =>
    exact fun ε z _ i => ⟨Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩),
      Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩
  | cons k ks ih =>
    intro ε z hz i
    set w := principalAMutation ε k z with hw
    have hk : w (.inr k) = (z (.inr k))⁻¹ := by
      simp only [hw, principalAMutation, Sum.elim_inr, if_pos]
    have hne : ∀ j, w (.inr j) ≠ 0 := fun j => by
      by_cases h : j = k <;> simp only [hw, principalAMutation, Sum.elim_inr, h, if_true, if_false,
        ne_eq, inv_eq_zero, mul_eq_zero, pow_eq_zero_iff', hz, false_and, or_false, not_false_iff]
    obtain ⟨h1, h2⟩ := ih (matrixMutation id ε k) w hne k
    obtain ⟨h3, h4⟩ := ih (matrixMutation id ε k) w hne i
    rw [hk] at h1 h2
    rw [inv_inv] at h2
    by_cases h : i = k
    · subst h
      exact ⟨h2, h1⟩
    · have hi : w (.inr i) = z (.inr i) * z (.inr k) ^ (ε i k).toNat := by
        simp only [hw, principalAMutation, Sum.elim_inr, h, if_false]
      rw [hi] at h3 h4
      constructor
      · have := mul_mem h3 (pow_mem h1 (ε i k).toNat)
        rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (hz k), one_pow, mul_one] at this
      · have := mul_mem h4 (pow_mem h2 (ε i k).toNat)
        rwa [mul_inv, mul_assoc, ← inv_pow, ← mul_pow, inv_mul_cancel₀ (hz k), one_pow,
          mul_one] at this

end FominZelevinsky

/-- For a quiver the algebra is the upper cluster algebra of Fomin and Zelevinsky with principal
coefficients: the rational functions that are Laurent polynomials in the cluster of each of their
seeds and in the initial coefficients. -/
theorem aPrinUpperAlgebra_eq_fominZelevinsky {I : Type} [Fintype I] [DecidableEq I] {K : Type}
    [Field K] (ε : Matrix I I ℤ) (hε : ∀ i j, ε i j = -ε j i) :
    aPrinUpperAlgebra ε K = ⨅ ks : List I,
      let T := fun i => coord K (Sum.inr i : I ⊕ I)
      let x := fzRun T ε ks (fun i => Pi.single i 1) fun i => coord K (Sum.inl i : I ⊕ I)
      Algebra.adjoin K (Set.range x ∪ (Set.range fun i => (x i)⁻¹) ∪
        (Set.range T ∪ Set.range fun i => (T i)⁻¹)) := by
  refine iInf_congr fun ks => ?_
  let T := fun i => coord K (Sum.inr i : I ⊕ I)
  let x := fzRun T ε ks (fun i => Pi.single i 1) fun i => coord K (Sum.inl i : I ⊕ I)
  change Algebra.adjoin K (Set.range (principalARun ε ks (coord K)) ∪
      Set.range fun i => (principalARun ε ks (coord K) i)⁻¹) =
    Algebra.adjoin K (Set.range x ∪ (Set.range fun i => (x i)⁻¹) ∪
      (Set.range T ∪ Set.range fun i => (T i)⁻¹))
  have hT : ∀ l, T l ≠ 0 := fun l => coord_ne_zero _
  obtain ⟨m, e, hA, ht⟩ := principalARun_eq_fzRun hT ks ε (fun i => Pi.single i 1) 0
    (fun i => coord K (Sum.inl i : I ⊕ I)) (coord K) hε
    (fun i => by simp [coeffMonomial_zero])
    (fun i => by
      simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero, coeffMonomial]
      rw [Finset.prod_eq_single i (fun j _ h => by simp [h]) (by simp)]
      simp [T])
  set y := principalARun ε ks (coord K) with hy
  have mono : ∀ {S : Subalgebra K (FractionRing (MvPolynomial (I ⊕ I) K))},
      (∀ i, T i ∈ S ∧ (T i)⁻¹ ∈ S) → ∀ f, coeffMonomial T f ∈ S := fun hS f =>
    prod_mem fun l _ => zpow_mem_of_inv_mem (hS l).1 (hS l).2 _
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · set S := Algebra.adjoin K (Set.range x ∪ (Set.range fun i => (x i)⁻¹) ∪
      (Set.range T ∪ Set.range fun i => (T i)⁻¹))
    have hS : ∀ f, coeffMonomial T f ∈ S := mono fun i =>
      ⟨Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩)),
        Algebra.subset_adjoin (Or.inr (Or.inr ⟨i, rfl⟩))⟩
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases i with i | i
    · exact (hA i).symm ▸ mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))) (hS _)
    · exact (ht i).symm ▸ hS _
    · show (y (.inl i))⁻¹ ∈ S
      rw [hA, mul_inv, ← coeffMonomial_neg]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))) (hS _)
    · show (y (.inr i))⁻¹ ∈ S
      rw [ht, ← coeffMonomial_neg]
      exact hS _
  · have hc := coeff_mem_adjoin_run (K := K) ks ε (coord K) fun i => coord_ne_zero _
    set S := Algebra.adjoin K (Set.range y ∪ Set.range fun i => (y i)⁻¹)
    have hS : ∀ f, coeffMonomial T f ∈ S := mono hc
    have hx : ∀ i, x i = y (.inl i) * coeffMonomial T (-m i) := fun i => by
      rw [hA, mul_assoc, ← coeffMonomial_add hT, add_neg_cancel, coeffMonomial_zero, mul_one]
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [hx]
      exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)) (hS _)
    · show (x i)⁻¹ ∈ S
      rw [hx, mul_inv, ← coeffMonomial_neg, neg_neg]
      exact mul_mem (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)) (hS _)
    · exact (hc i).1
    · exact (hc i).2

theorem PosAtOne.add {σ : Type} {y z : FractionRing (MvPolynomial σ ℚ)} (hy : PosAtOne y)
    (hz : PosAtOne z) : PosAtOne (y + z) := by
  obtain ⟨p, q, h1, h2, h3⟩ := hy
  obtain ⟨p', q', k1, k2, k3⟩ := hz
  refine ⟨p * q' + p' * q, q * q', ?_, by simp; positivity, by simp; positivity⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h1, ← k1]
  ring

/-- The five cluster variables attached to the cluster `a`, `b` of type `A₂` with the
coefficients `s`, `u`, and the coefficients with their inverses, lie in `S`. -/
def HasVariables {L : Type} [Field L] [Algebra ℚ L] (S : Subalgebra ℚ L) (a b s u : L) : Prop :=
  (a ∈ S ∧ b ∈ S ∧ (s * b + 1) / a ∈ S ∧ (u + a) / b ∈ S ∧
    (s * u * b + u + a) / (a * b) ∈ S) ∧ s ∈ S ∧ s⁻¹ ∈ S ∧ u ∈ S ∧ u⁻¹ ∈ S

/-- Mutation at the source keeps the variables. -/
theorem hasVariables_source {L : Type} [Field L] [Algebra ℚ L] (S : Subalgebra ℚ L)
    (a b s u : L) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (h1 : s * b + 1 ≠ 0)
    (h : HasVariables S b ((s * b + 1) / a) u s⁻¹) : HasVariables S a b s u := by
  obtain ⟨⟨q1, q2, q3, q4, q5⟩, p1, p2, p3, p4⟩ := h
  rw [inv_inv] at p4
  refine ⟨⟨?_, q1, q2, ?_, ?_⟩, p4, p3, p1, p2⟩
  · convert mul_mem p4 q4 using 1
    field_simp
    ring
  · convert mul_mem p4 q5 using 1
    have h1' : 1 + b * s ≠ 0 := by rwa [add_comm, mul_comm]
    field_simp
    linear_combination -(u + a) * mul_inv_cancel₀ h1'
  · convert q3 using 1
    field_simp

/-- Mutation at the sink keeps the variables. -/
theorem hasVariables_sink {L : Type} [Field L] [Algebra ℚ L] (S : Subalgebra ℚ L)
    (a b s u : L) (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (h1 : u + a ≠ 0)
    (h : HasVariables S ((u + a) / b) a u⁻¹ (s * u)) : HasVariables S a b s u := by
  obtain ⟨⟨q1, q2, q3, q4, q5⟩, p1, p2, p3, p4⟩ := h
  rw [inv_inv] at p2
  refine ⟨⟨q2, ?_, ?_, q1, ?_⟩, ?_, ?_, p2, p1⟩
  · convert mul_mem p2 q3 using 1
    field_simp
    ring
  · convert q5 using 1
    field_simp
    ring
  · convert q4 using 1
    field_simp
    ring
  · have h := mul_mem p3 p1
    rwa [mul_assoc, mul_inv_cancel₀ hu, mul_one] at h
  · have h := mul_mem p4 p2
    rwa [mul_inv, mul_assoc, inv_mul_cancel₀ hu, mul_one] at h

/-- In type `A₂` the five cluster variables with principal coefficients, the arrow of the matrix
going from `0` to `1`, and the inverses of the coefficients are regular on `A_prin`. -/
theorem clusterVariables_subset_aPrinUpperAlgebra :
    let a := fun i => coord ℚ (Sum.inl i : Fin 2 ⊕ Fin 2)
    let t := fun i => coord ℚ (Sum.inr i : Fin 2 ⊕ Fin 2)
    ({a 0, a 1, (t 0 * a 1 + 1) / a 0, (t 1 + a 0) / a 1,
        (t 0 * t 1 * a 1 + t 1 + a 0) / (a 0 * a 1), (t 0)⁻¹, (t 1)⁻¹} :
      Set (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ))) ⊆
        (aPrinUpperAlgebra typeATwo ℚ : Set _) := by
  intro a₀ t₀
  have hm : ∀ k, matrixMutation id typeATwo k = -typeATwo ∧
      matrixMutation id (-typeATwo) k = typeATwo := by
    intro k
    constructor <;> ext i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel
  have main : ∀ (ks : List (Fin 2)) 
      (z : Fin 2 ⊕ Fin 2 → FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)), (∀ i, PosAtOne (z i)) →
      HasVariables (Algebra.adjoin ℚ (Set.range (principalARun typeATwo ks z) ∪
          Set.range fun i => (principalARun typeATwo ks z i)⁻¹))
        (z (.inl 0)) (z (.inl 1)) (z (.inr 0)) (z (.inr 1)) ∧
      HasVariables (Algebra.adjoin ℚ (Set.range (principalARun (-typeATwo) ks z) ∪
          Set.range fun i => (principalARun (-typeATwo) ks z i)⁻¹))
        (z (.inl 1)) (z (.inl 0)) (z (.inr 1)) (z (.inr 0)) := by
    intro ks
    induction ks with
    | nil =>
      intro z _
      set S := Algebra.adjoin ℚ (Set.range z ∪ Set.range fun i => (z i)⁻¹)
      have h : ∀ i, z i ∈ S ∧ (z i)⁻¹ ∈ S := fun i =>
        ⟨Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
      have five : ∀ i j : Fin 2,
          HasVariables S (z (.inl i)) (z (.inl j)) (z (.inr i)) (z (.inr j)) := by
        intro i j
        refine ⟨⟨(h _).1, (h _).1, ?_, ?_, ?_⟩, (h _).1, (h _).2, (h _).1, (h _).2⟩ <;>
          simp only [div_eq_mul_inv, mul_inv]
        · exact mul_mem (add_mem (mul_mem (h _).1 (h _).1) (one_mem _)) (h _).2
        · exact mul_mem (add_mem (h _).1 (h _).1) (h _).2
        · exact mul_mem (add_mem (add_mem (mul_mem (mul_mem (h _).1 (h _).1) (h _).1) (h _).1)
            (h _).1) (mul_mem (h _).2 (h _).2)
      exact ⟨five 0 1, five 1 0⟩
    | cons k ks ih =>
      intro z hz
      have one : PosAtOne (1 : FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) :=
        ⟨1, 1, by simp, by simp, by simp⟩
      have n0 : ∀ i, z i ≠ 0 := fun i => (hz i).ne_zero
      have e0 : ∀ i j, z (.inr i) * z (.inl j) + 1 ≠ 0 := fun i j =>
        (((hz _).mul (hz _)).add one).ne_zero
      have e1 : ∀ i j, z (.inr i) + z (.inl j) ≠ 0 := fun i j => ((hz _).add (hz _)).ne_zero
      have pos : ∀ η, η = typeATwo ∨ η = -typeATwo → ∀ i,
          PosAtOne (principalAMutation η k z i) := by
        rintro η (rfl | rfl) (i | i) <;> fin_cases k <;> fin_cases i <;>
          simp [principalAMutation,
            -Sum.update_elim_inl, -Sum.elim_update_left, typeATwo, Fin.prod_univ_two] <;>
          first
          | exact hz _
          | exact (hz _).inv
          | exact (hz _).mul (hz _)
          | exact (hz _).inv.mul (((hz _).mul (hz _)).add one)
          | exact (hz _).inv.mul ((hz _).add (hz _))
      constructor
      · rw [principalARun, (hm k).1]
        have := (ih _ (pos _ (Or.inl rfl))).2
        fin_cases k
        · refine hasVariables_source _ _ _ _ _ (n0 _) (n0 _) (n0 _) (e0 _ _) ?_
          simpa [principalAMutation,
            -Sum.update_elim_inl, -Sum.elim_update_left,
            typeATwo, Fin.prod_univ_two, div_eq_inv_mul] using this
        · refine hasVariables_sink _ _ _ _ _ (n0 _) (n0 _) (n0 _) (e1 _ _) ?_
          simpa [principalAMutation,
            -Sum.update_elim_inl, -Sum.elim_update_left,
            typeATwo, Fin.prod_univ_two, div_eq_inv_mul] using this
      · rw [principalARun, (hm k).2]
        have := (ih _ (pos _ (Or.inr rfl))).1
        fin_cases k
        · refine hasVariables_sink _ _ _ _ _ (n0 _) (n0 _) (n0 _) (e1 _ _) ?_
          simpa [principalAMutation,
            -Sum.update_elim_inl, -Sum.elim_update_left,
            typeATwo, Fin.prod_univ_two, div_eq_inv_mul] using this
        · refine hasVariables_source _ _ _ _ _ (n0 _) (n0 _) (n0 _) (e0 _ _) ?_
          simpa [principalAMutation,
            -Sum.update_elim_inl, -Sum.elim_update_left,
            typeATwo, Fin.prod_univ_two, div_eq_inv_mul] using this
  intro v hv
  refine Algebra.mem_iInf.2 fun ks => ?_
  obtain ⟨⟨q1, q2, q3, q4, q5⟩, p1, p2, p3, p4⟩ :=
    (main ks (coord ℚ) fun i => ⟨X i, 1, by simp, by simp, by simp⟩).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [q1, q2, q3, q4, q5, p2, p4]

/-- The exchange binomial of the reversed arrow does not give a regular function:
`(t 0 + A 1) / A 0` has a pole in the seed after the mutation at `0`, whose coordinate is
`(t 0 * A 1 + 1) / A 0`. -/
theorem reversed_notMem_aPrinUpperAlgebra :
    (coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) + coord ℚ (Sum.inl 1)) / coord ℚ (Sum.inl 0) ∉
      aPrinUpperAlgebra typeATwo ℚ := by
  intro h
  have h' := Algebra.mem_iInf.1 h [0]
  set c : Fin 2 ⊕ Fin 2 → Polynomial ℚ := Sum.elim
    ![Polynomial.X, Polynomial.C (1 / 2) * (-1 + Polynomial.X)] ![2, 1] with hc
  have key : ¬ IsFiniteAlong c
      ((coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) + coord ℚ (Sum.inl 1)) / coord ℚ (Sum.inl 0)) := by
    rintro ⟨p, q, e, u, v, h1, h2, h3, h4⟩
    rw [div_mul_eq_mul_div, div_eq_iff (coord_ne_zero _)] at h1
    have e1 : algebraMap (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)
        (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) ((X (.inr 0) + X (.inl 1)) * q) =
          algebraMap _ _ (p * X (.inl 0)) := by
      rw [map_mul, map_mul, map_add]
      exact h1
    have h5 := congrArg (aeval c) (IsFractionRing.injective (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)) e1)
    simp only [map_mul, map_add, aeval_X, h3, h4] at h5
    simp [hc] at h5
    have h6 : (2 + Polynomial.C (2 : ℚ)⁻¹ * (-1 + Polynomial.X)) * u = v * Polynomial.X :=
      mul_left_cancel₀ (pow_ne_zero e Polynomial.X_ne_zero) (by linear_combination h5)
    have h7 := congrArg (Polynomial.eval 0) h6
    simp at h7
    norm_num at h7
    exact h2 h7
  refine key (isFiniteAlong_of_mem_adjoin ?_ h')
  have hA : coord ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ 0 := coord_ne_zero _
  have pz : ∀ i, PosAtOne (coord ℚ (i : Fin 2 ⊕ Fin 2)) := fun i =>
    ⟨X i, 1, by simp, by simp, by simp⟩
  have hd : coord ℚ (Sum.inr 0 : Fin 2 ⊕ Fin 2) * coord ℚ (Sum.inl 1) + 1 ≠ 0 :=
    (((pz _).mul (pz _)).add ⟨1, 1, by simp, by simp, by simp⟩).ne_zero
  have hY : principalARun typeATwo [0] (coord ℚ) (.inl 0) =
      (coord ℚ (Sum.inr 0) * coord ℚ (Sum.inl 1) + 1) / coord ℚ (Sum.inl 0) := by
    simp [principalARun, principalAMutation,
      -Sum.update_elim_inl, -Sum.elim_update_left, typeATwo, Fin.prod_univ_two, div_eq_inv_mul]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rcases i with i | i <;> fin_cases i
  · refine ⟨X (.inr 0) * X (.inl 1) + 1, X (.inl 0), 1, 1, 1, ?_, by simp, by simp [hc], ?_⟩
    · change principalARun typeATwo [0] (coord ℚ) (.inl 0) * _ = _
      rw [hY, div_mul_cancel₀ _ hA]
      simp
    · simp [hc]
      rw [← mul_assoc, ← Polynomial.C_ofNat, ← map_mul]
      norm_num
  · exact ⟨X (.inl 1), 1, 0, 1, Polynomial.C (1 / 2) * (-1 + Polynomial.X),
      by simp [principalARun, principalAMutation, -Sum.update_elim_inl, -Sum.elim_update_left],
      by simp, by simp, by simp [hc]⟩
  · exact ⟨1, X (.inr 0), 0, 2, 1,
      by simp [principalARun, principalAMutation, -Sum.update_elim_inl, -Sum.elim_update_left],
      by simp, by simp [hc], by simp⟩
  · exact ⟨X (.inr 1), 1, 0, 1, 1,
      by simp [principalARun, principalAMutation,
        -Sum.update_elim_inl, -Sum.elim_update_left, typeATwo], by simp, by simp, by simp [hc]⟩
  · refine ⟨X (.inl 0), X (.inr 0) * X (.inl 1) + 1, 1, 1, 1, ?_, by simp, ?_, by simp [hc]⟩
    · change (principalARun typeATwo [0] (coord ℚ) (.inl 0))⁻¹ * _ = _
      rw [hY, inv_div, map_add, map_mul, map_one, div_mul_cancel₀ _ hd]
    · simp [hc]
      rw [← mul_assoc, ← Polynomial.C_ofNat, ← map_mul]
      norm_num
  · exact ⟨1, X (.inl 1), 0, Polynomial.C (1 / 2) * (-1 + Polynomial.X), 1,
      by simp [principalARun, principalAMutation, -Sum.update_elim_inl, -Sum.elim_update_left],
      by simp, by simp [hc], by simp⟩
  · exact ⟨X (.inr 0), 1, 0, 1, 2,
      by simp [principalARun, principalAMutation,
        -Sum.update_elim_inl, -Sum.elim_update_left], by simp, by simp, by simp [hc]⟩
  · exact ⟨1, X (.inr 1), 0, 1, 1,
      by simp [principalARun, principalAMutation,
        -Sum.update_elim_inl, -Sum.elim_update_left, typeATwo],
      by simp, by simp [hc], by simp⟩

end PrincipalCoefficients

end Cluster.UpperAlgebrasSanity

end

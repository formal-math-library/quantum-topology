import Canon.Cluster.ReachableClusters
import Canon.Cluster.SemifieldSeed
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Tests of cluster variables, cluster monomials and cluster algebras of labelled seeds

The example of type `A₁` with one frozen variable `f`: the seeds are `(x, f)` and `((1 + f) / x, f)`.
With the values `x = 2`, `f = 5` the exchanged variable is `3`.
-/

namespace Cluster.ReachableClustersTest

open SkewSymmetrizableSeed MvPolynomial

/-- The seed of type `A₁` with the frozen variable, at the values `2` and `5`. -/
def seed : (Fin 2 → ℚ) × Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  (![2, 5], Matrix.of fun i _ => ![0, 1] i)

/-- The neighbouring seed, at the values `3` and `5`. -/
def seed' : (Fin 2 → ℚ) × Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  (![3, 5], Matrix.of fun i _ => ![0, -1] i)

/-- The mutations exchange the two seeds. -/
theorem mutationAt_seed (k : ({0} : Finset (Fin 2))) :
    mutationAt k seed.1 seed.2 = seed' ∧ mutationAt k seed'.1 seed'.2 = seed := by
  obtain ⟨k, hk⟩ := k
  obtain rfl := Finset.mem_singleton.1 hk
  constructor <;> refine Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_)
  · fin_cases i <;>
      simp [mutationAt, seed, seed', Fin.prod_univ_two]; norm_num
  · obtain ⟨j, hj⟩ := j
    obtain rfl := Finset.mem_singleton.1 hj
    fin_cases i <;> simp [mutationAt, seed, seed', matrixMutation]
  · fin_cases i <;>
      simp [mutationAt, seed, seed', Fin.prod_univ_two]; norm_num
  · obtain ⟨j, hj⟩ := j
    obtain rfl := Finset.mem_singleton.1 hj
    fin_cases i <;> simp [mutationAt, seed, seed', matrixMutation]

/-- Exactly two labelled seeds are reachable. -/
theorem reachable_seed_iff (T : (Fin 2 → ℚ) × Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ) :
    LabelledReachable seed T ↔ T = seed ∨ T = seed' := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      rcases ih with rfl | rfl
      · exact .inr (mutationAt_seed k).1
      · exact .inl (mutationAt_seed k).2
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single ⟨⟨0, Finset.mem_singleton_self 0⟩, (mutationAt_seed _).1.symm⟩

/-- The cluster variables are the two exchangeable ones and the frozen one. -/
theorem clusterVariables_seed : clusterVariables seed = {2, 3, 5} := by
  ext z
  constructor
  · rintro ⟨T, hT, i, rfl⟩
    rcases (reachable_seed_iff T).1 hT with rfl | rfl <;> fin_cases i <;> simp [seed, seed']
  · rintro (rfl | rfl | rfl)
    · exact ⟨seed, .refl, 0, rfl⟩
    · exact ⟨seed', (reachable_seed_iff _).2 (.inr rfl), 0, rfl⟩
    · exact ⟨seed, .refl, 1, rfl⟩

/-- The cluster monomials are `2^a 5^b` and `3^a 5^b`, the empty one included. -/
theorem clusterMonomials_seed :
    clusterMonomials seed =
      {z | ∃ a b : ℕ, z = 2 ^ a * 5 ^ b ∨ z = 3 ^ a * 5 ^ b} := by
  ext z
  constructor
  · rintro ⟨T, hT, a, rfl⟩
    refine ⟨a 0, a 1, ?_⟩
    rcases (reachable_seed_iff T).1 hT with rfl | rfl <;>
      simp [seed, seed', Fin.prod_univ_two]
  · rintro ⟨a, b, rfl | rfl⟩
    · exact ⟨seed, .refl, ![a, b], by simp [seed, Fin.prod_univ_two]⟩
    · exact ⟨seed', (reachable_seed_iff _).2 (.inr rfl), ![a, b],
        by simp [seed', Fin.prod_univ_two]⟩

/-- Values: `1`, `5` and `45` are cluster monomials; `6`, which takes variables from two clusters,
and `1 / 5`, which inverts a frozen variable, are not. -/
theorem clusterMonomials_values :
    (1 : ℚ) ∈ clusterMonomials seed ∧ (5 : ℚ) ∈ clusterMonomials seed ∧
      (45 : ℚ) ∈ clusterMonomials seed ∧ (6 : ℚ) ∉ clusterMonomials seed ∧
      (1 / 5 : ℚ) ∉ clusterMonomials seed := by
  rw [clusterMonomials_seed]
  refine ⟨⟨0, 0, by norm_num⟩, ⟨0, 1, by norm_num⟩, ⟨2, 1, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨a, b, h | h⟩
    · have h' : 2 * 3 = 2 ^ a * 5 ^ b := by exact_mod_cast (by linarith : (2 * 3 : ℚ) = 2 ^ a * 5 ^ b)
      have h3 : 3 ∣ 2 ^ a * 5 ^ b := h' ▸ dvd_mul_left 3 2
      rcases (Nat.prime_three.dvd_mul).1 h3 with h4 | h4 <;>
        exact absurd (Nat.prime_three.dvd_of_dvd_pow h4) (by norm_num)
    · have h' : 2 * 3 = 3 ^ a * 5 ^ b := by exact_mod_cast (by linarith : (2 * 3 : ℚ) = 3 ^ a * 5 ^ b)
      have h2 : 2 ∣ 3 ^ a * 5 ^ b := h' ▸ dvd_mul_right 2 3
      rcases (Nat.prime_two.dvd_mul).1 h2 with h4 | h4 <;>
        exact absurd (Nat.prime_two.dvd_of_dvd_pow h4) (by norm_num)
  · rintro ⟨a, b, h | h⟩
    · have : (1 : ℚ) ≤ 2 ^ a * 5 ^ b := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      linarith
    · have : (1 : ℚ) ≤ 3 ^ a * 5 ^ b := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      linarith

/-- The cluster algebra is `ℤ`: it has the exchanged variable and no inverse of the frozen one. -/
theorem clusterSubring_seed : clusterSubring seed = (Int.castRingHom ℚ).range := by
  apply le_antisymm
  · rw [clusterSubring, Subring.closure_le, clusterVariables_seed]
    rintro z (rfl | rfl | rfl)
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩
    · exact ⟨5, by simp⟩
  · rintro z ⟨n, rfl⟩
    exact intCast_mem _ n

/-- The inverse of the frozen variable is outside the cluster algebra. -/
theorem inv_frozen_not_mem : (5⁻¹ : ℚ) ∉ clusterSubring seed := by
  rw [clusterSubring_seed]
  rintro ⟨n, hn⟩
  have h1 : ((5 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [show (n : ℚ) = 5⁻¹ from hn]
    norm_num
  have : 5 * n = 1 := Int.cast_injective h1
  omega

/-- With indeterminates `x`, `f`, the exchanged variable `(f + 1) / x` is a cluster variable, and
belongs to the cluster algebra. -/
theorem exchange_mem_indeterminates :
    let x : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ) := fun i =>
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X i)
    let S : (Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ)) ×
      Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ := (x, Matrix.of fun i _ => ![0, 1] i)
    (x 1 + 1) / x 0 ∈ clusterVariables S ∧ (x 1 + 1) / x 0 ∈ clusterSubring S := by
  intro x S
  have h : (x 1 + 1) / x 0 ∈ clusterVariables S := by
    refine ⟨_, .single ⟨⟨0, Finset.mem_singleton_self 0⟩, rfl⟩, 0, ?_⟩
    simp +decide [S, mutationAt, Fin.prod_univ_two]
  exact ⟨h, Subring.subset_closure h⟩

/-- Without exchangeable labels there is one cluster. -/
theorem clusterVariables_all_frozen (B : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ) :
    clusterVariables ((![7] : Fin 1 → ℚ), B) = {7} := by
  ext z
  constructor
  · rintro ⟨T, hT, i, rfl⟩
    cases hT.cases_head with
    | inl h =>
      subst h
      fin_cases i
      rfl
    | inr h =>
      obtain ⟨U, ⟨k, _⟩, -⟩ := h
      exact absurd k.2 (Finset.notMem_empty _)
  · rintro rfl
    exact ⟨_, .refl, 0, rfl⟩

/-- Powers of a frozen variable are cluster monomials. -/
theorem clusterMonomials_all_frozen (B : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ) :
    (49 : ℚ) ∈ clusterMonomials ((![7] : Fin 1 → ℚ), B) :=
  ⟨_, .refl, ![2], by norm_num [Fin.prod_univ_one]⟩

open ClusterAlgebra in
/-- With trivial coefficients and every label exchangeable these are the cluster variables of
seeds with coefficients in a semifield. -/
theorem clusterVariables_eq_semifield {P : Type*} [CoefficientSemifield P] [Subsingleton P]
    {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {m : ℕ}
    (S : SemifieldSeed P F (Fin m)) :
    clusterVariables (ex := (Finset.univ : Finset (Fin m)))
      (S.x, Matrix.of fun i j => S.B i j) = S.clusterVariables := by
  let e : SemifieldSeed P F (Fin m) →
      (Fin m → F) × Matrix (Fin m) (Finset.univ : Finset (Fin m)) ℤ :=
    fun T => (T.x, Matrix.of fun i j => T.B i j)
  have hstep : ∀ (T : SemifieldSeed P F (Fin m)) (k : (Finset.univ : Finset (Fin m))),
      e (T.mutate k) = mutationAt k (e T).1 (e T).2 := by
    intro T k
    have h1 : ∀ p : P, (SemifieldSeed.coeff p : F) = 1 := fun p => by
      rw [Subsingleton.elim p 1, map_one]
    refine Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_)
    · simp [e, mutationAt, SemifieldSeed.mutate, SemifieldSeed.exchangeVariable, h1]
    · simp only [e, mutationAt, SemifieldSeed.mutate, matrixMutation, Matrix.of_apply, id_eq]
      simp only [Subtype.coe_inj]
  ext z
  simp only [SemifieldSeed.clusterVariables, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range,
    exists_prop]
  constructor
  · rintro ⟨T, hT, i, rfl⟩
    have key : ∃ T', S.Reachable T' ∧ e T' = T := by
      induction hT with
      | refl => exact ⟨S, .refl, rfl⟩
      | tail _ h ih =>
        obtain ⟨T', hT', rfl⟩ := ih
        obtain ⟨k, rfl⟩ := h
        exact ⟨T'.mutate k, hT'.tail ⟨k, rfl⟩, hstep T' k⟩
    obtain ⟨T', hT', rfl⟩ := key
    exact ⟨T', hT', i, rfl⟩
  · rintro ⟨T', hT', i, rfl⟩
    refine ⟨e T', ?_, i, rfl⟩
    induction hT' with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      exact ih.tail ⟨⟨k, Finset.mem_univ k⟩, hstep _ ⟨k, Finset.mem_univ k⟩⟩

section Indeterminates

variable {F : Type*} [Field F]

/-- The exchange relation: a member and the member that replaces it multiply to the sum of two
cluster monomials, those of the positive and of the negative entries of the column. -/
theorem exchange_relation {m : ℕ} {ex : Finset (Fin m)}
    (S T : (Fin m → F) × Matrix (Fin m) ex ℤ) (hT : LabelledReachable S T) (k : ex)
    (hk : T.1 k ≠ 0) :
    ∃ a ∈ clusterMonomials S, ∃ b ∈ clusterMonomials S,
      T.1 k * (mutationAt k T.1 T.2).1 k = a + b := by
  refine ⟨_, ⟨T, hT, fun i => (T.2 i k).toNat, rfl⟩,
    _, ⟨T, hT, fun i => (-T.2 i k).toNat, rfl⟩, ?_⟩
  simp only [mutationAt, Function.update_self]
  field_simp

/-- The rational functions in `n` indeterminates. -/
abbrev RatFun (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) ℚ)

/-- The indeterminates. -/
noncomputable abbrev var {n : ℕ} (i : Fin n) : RatFun n :=
  algebraMap (MvPolynomial (Fin n) ℚ) _ (X i)

theorem var_ne_zero {n : ℕ} (i : Fin n) : var i ≠ 0 := fun h =>
  X_ne_zero i (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (RatFun n) (h.trans (map_zero _).symm))

/-- A polynomial that is nonzero at some point is nonzero as a rational function. -/
theorem algebraMap_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℚ} (v : Fin n → ℚ)
    (h : eval v p ≠ 0) : algebraMap (MvPolynomial (Fin n) ℚ) (RatFun n) p ≠ 0 := fun h0 =>
  h (by rw [IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (RatFun n)
    (h0.trans (map_zero _).symm), map_zero])

/-- The seed of rank one with one frozen indeterminate. -/
noncomputable def seedOne : (Fin 2 → RatFun 2) × Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  (var, Matrix.of fun i _ => ![0, 1] i)

/-- Its neighbour. -/
noncomputable def seedOne' : (Fin 2 → RatFun 2) × Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  (![(var 1 + 1) / var 0, var 1], Matrix.of fun i _ => ![0, -1] i)

/-- In rank one with one frozen indeterminate exactly two labelled seeds are reachable. -/
theorem reachable_seedOne_iff (T : (Fin 2 → RatFun 2) × Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ) :
    LabelledReachable seedOne T ↔ T = seedOne ∨ T = seedOne' := by
  have hx := var_ne_zero (n := 2) 0
  have hne : var (n := 2) 1 + 1 ≠ 0 := by
    have := algebraMap_ne_zero (p := (X 1 + 1 : MvPolynomial (Fin 2) ℚ)) (fun _ => 1) (by norm_num)
    simpa using this
  have step : ∀ k, mutationAt k seedOne.1 seedOne.2 = seedOne' ∧
      mutationAt k seedOne'.1 seedOne'.2 = seedOne := by
    rintro ⟨k, hk⟩
    obtain rfl := Finset.mem_singleton.1 hk
    constructor <;> refine Prod.ext (funext fun i => ?_) (Matrix.ext fun i ⟨j, hj⟩ => ?_)
    · fin_cases i <;> simp [mutationAt, seedOne, seedOne', Fin.prod_univ_two]
    · obtain rfl := Finset.mem_singleton.1 hj
      fin_cases i <;> simp [mutationAt, seedOne, seedOne', matrixMutation]
    · fin_cases i <;> simp [mutationAt, seedOne, seedOne', Fin.prod_univ_two]
      field_simp
      ring
    · obtain rfl := Finset.mem_singleton.1 hj
      fin_cases i <;> simp [mutationAt, seedOne, seedOne', matrixMutation]
  constructor
  · intro hT
    induction hT with
    | refl => exact .inl rfl
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      rcases ih with rfl | rfl
      · exact .inr (step k).1
      · exact .inl (step k).2
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single ⟨⟨0, Finset.mem_singleton_self 0⟩, (step _).1.symm⟩

/-- In rank one with one frozen indeterminate the cluster variables are `x`, `f` and
`(f + 1) / x`. -/
theorem clusterVariables_seedOne :
    clusterVariables seedOne = {var 0, var 1, (var 1 + 1) / var 0} := by
  ext z
  constructor
  · rintro ⟨T, hT, i, rfl⟩
    rcases (reachable_seedOne_iff T).1 hT with rfl | rfl <;> fin_cases i <;>
      simp [seedOne, seedOne']
  · rintro (rfl | rfl | rfl)
    · exact ⟨seedOne, .refl, 0, rfl⟩
    · exact ⟨seedOne, .refl, 1, rfl⟩
    · exact ⟨seedOne', (reachable_seedOne_iff _).2 (.inr rfl), 0, rfl⟩

/-- In rank one with one frozen indeterminate the cluster monomials are `x ^ a f ^ b` and
`((f + 1) / x) ^ a f ^ b`; the product `f + 1` of the exchanged pair, which takes variables from
two clusters, is none of them, though it lies in the cluster algebra. -/
theorem clusterMonomials_seedOne :
    clusterMonomials seedOne =
        {z | ∃ a b : ℕ, z = var 0 ^ a * var 1 ^ b ∨ z = ((var 1 + 1) / var 0) ^ a * var 1 ^ b} ∧
      var 0 * ((var 1 + 1) / var 0) ∉ clusterMonomials seedOne ∧
      var 0 * ((var 1 + 1) / var 0) ∈ clusterSubring seedOne := by
  have hx := var_ne_zero (n := 2) 0
  have hset : clusterMonomials seedOne =
      {z | ∃ a b : ℕ, z = var 0 ^ a * var 1 ^ b ∨ z = ((var 1 + 1) / var 0) ^ a * var 1 ^ b} := by
    ext z
    constructor
    · rintro ⟨T, hT, a, rfl⟩
      refine ⟨a 0, a 1, ?_⟩
      rcases (reachable_seedOne_iff T).1 hT with rfl | rfl <;>
        simp [seedOne, seedOne', Fin.prod_univ_two]
    · rintro ⟨a, b, rfl | rfl⟩
      · exact ⟨seedOne, .refl, ![a, b], by simp [seedOne, Fin.prod_univ_two]⟩
      · exact ⟨seedOne', (reachable_seedOne_iff _).2 (.inr rfl), ![a, b],
          by simp [seedOne', Fin.prod_univ_two]⟩
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFun 2)
  refine ⟨hset, fun hmem => ?_, ?_⟩
  · rw [hset] at hmem
    rw [mul_div_cancel₀ _ hx] at hmem
    obtain ⟨a, b, h | h⟩ := hmem
    · have hp : (X 1 + 1 : MvPolynomial (Fin 2) ℚ) = X 0 ^ a * X 1 ^ b :=
        hinj (by simpa using h)
      have := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) hp
      norm_num at this
    · rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hx)] at h
      have hp : (X 1 + 1 : MvPolynomial (Fin 2) ℚ) * X 0 ^ a = (X 1 + 1) ^ a * X 1 ^ b :=
        hinj (by simpa using h)
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) hp
        norm_num at this
      · have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) hp
        norm_num [zero_pow ha.ne'] at this
        first
        | exact pow_ne_zero a (two_ne_zero (α := ℚ)) this
        | exact pow_ne_zero a (two_ne_zero (α := ℚ)) this.symm
  · have h : ∀ v ∈ clusterVariables seedOne, v ∈ clusterSubring seedOne := fun v hv =>
      Subring.subset_closure hv
    rw [clusterVariables_seedOne] at h
    exact mul_mem (h _ (.inl rfl)) (h _ (.inr (.inr rfl)))

/-- The cluster algebra of rank one with one frozen indeterminate is the polynomial ring in `x`
and `(f + 1) / x`. -/
theorem clusterSubring_seedOne :
    clusterSubring seedOne = Subring.closure {var 0, (var 1 + 1) / var 0} ∧
      AlgebraicIndependent ℚ ![var (n := 2) 0, (var 1 + 1) / var 0] := by
  have hx := var_ne_zero (n := 2) 0
  constructor
  · rw [clusterSubring, clusterVariables_seedOne]
    refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_mono ?_)
    · rintro z (rfl | rfl | rfl)
      · exact Subring.subset_closure (.inl rfl)
      · have h : var (n := 2) 0 * ((var 1 + 1) / var 0) - 1 = var 1 := by field_simp; ring
        refine (congrArg (· ∈ Subring.closure _) h).mp ?_
        exact sub_mem (mul_mem (Subring.subset_closure (.inl rfl))
          (Subring.subset_closure (.inr rfl))) (one_mem _)
      · exact Subring.subset_closure (.inr rfl)
    · rintro z (rfl | rfl)
      · exact .inl rfl
      · exact .inr (.inr rfl)
  · let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFun 2 := aeval ![var 0, (var 1 + 1) / var 0]
    let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      aeval ![X 0, X 0 * X 1 - 1]
    have h : φ.comp ψ = IsScalarTower.toAlgHom ℚ _ _ := by
      refine algHom_ext fun i => ?_
      fin_cases i <;> simp [φ, ψ]
      field_simp
      ring
    have hψ : Function.Injective ψ := fun p q e =>
      IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFun 2) <| by
        have := congrArg φ e
        simpa [← AlgHom.comp_apply, h] using this
    let g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFun 2 := (IsScalarTower.toAlgHom ℚ _ _).comp ψ
    have hg : Function.Injective g :=
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFun 2)).comp hψ
    have h' : (IsFractionRing.liftAlgHom hg).comp φ = IsScalarTower.toAlgHom ℚ _ _ := by
      refine algHom_ext fun i => ?_
      fin_cases i <;>
        simp [φ, g, ψ, map_div₀, IsFractionRing.lift_algebraMap]
    intro p q e
    have := congrArg (IsFractionRing.liftAlgHom hg) e
    exact IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) (RatFun 2) <| by
      have h1 := DFunLike.congr_fun h' p
      have h2 := DFunLike.congr_fun h' q
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] at h1 h2
      exact h1.symm.trans (this.trans h2)

/-- A frozen indeterminate belongs to the cluster algebra even if nothing is exchangeable. -/
theorem frozen_mem_clusterSubring (B : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ) :
    var 0 ∈ clusterSubring ((var : Fin 1 → RatFun 1), B) :=
  Subring.subset_closure ⟨_, .refl, 0, rfl⟩

/-- The exchange matrix of type `A₂`, with every label exchangeable. -/
def matrixA2 : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, 1; -1, 0] i j

/-- Type `A₂`: the cluster variables of a family that continues to a sequence of period five
with `z (k - 1) * z (k + 1) = z k + 1` are the members of that sequence. -/
theorem clusterVariables_A2 (z : Fin 5 → F) (h0 : ∀ k, z k ≠ 0)
    (h : ∀ k, z k * z (k + 2) = z (k + 1) + 1) :
    clusterVariables (![z 0, z 1], matrixA2) = Set.range z := by
  let A : Fin 5 → (Fin 2 → F) × Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ := fun k =>
    (![z k, z (k + 1)], matrixA2)
  let C : Fin 5 → (Fin 2 → F) × Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ := fun k =>
    (![z (k + 1), z k], -matrixA2)
  let k₀ : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
  let k₁ : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
  have e4 : ∀ k : Fin 5, k + 4 + 1 = k := by decide
  have e1 : ∀ k : Fin 5, k + 1 + 1 = k + 2 := by decide
  have e2 : ∀ k : Fin 5, k + 4 + 2 = k + 1 := by decide
  have up : ∀ k, (1 + z (k + 1)) / z k = z (k + 2) := fun k => by
    rw [div_eq_iff (h0 k), add_comm, ← h k, mul_comm]
  have down : ∀ k, (1 + z k) / z (k + 1) = z (k + 4) := fun k => by
    have := h (k + 4)
    rw [e4 k, e2 k] at this
    rw [div_eq_iff (h0 (k + 1)), add_comm, this]
  have hm : ∀ k : (Finset.univ : Finset (Fin 2)),
      matrixMutation (fun j : (Finset.univ : Finset (Fin 2)) => (j : Fin 2)) matrixA2 k = -matrixA2 ∧
        matrixMutation (fun j : (Finset.univ : Finset (Fin 2)) => (j : Fin 2)) (-matrixA2) k =
          matrixA2 := by
    intro ⟨k, _⟩
    constructor <;> refine Matrix.ext fun i ⟨j, _⟩ => ?_ <;>
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [matrixMutation, matrixA2]
  have a0 : ∀ k, mutationAt k₀ (A k).1 (A k).2 = C (k + 1) := fun k => by
    refine Prod.ext (funext fun i => ?_) (hm _).1
    fin_cases i <;> simp [mutationAt, A, C, k₀, matrixA2, Fin.prod_univ_two, up, e1]
  have a1 : ∀ k, mutationAt k₁ (A k).1 (A k).2 = C (k + 4) := fun k => by
    refine Prod.ext (funext fun i => ?_) (hm _).1
    fin_cases i <;>
      simp [mutationAt, A, C, k₁, matrixA2, Fin.prod_univ_two, add_comm (z k), down, e4]
  have c0 : ∀ k, mutationAt k₀ (C k).1 (C k).2 = A (k + 4) := fun k => by
    refine Prod.ext (funext fun i => ?_) (hm _).2
    fin_cases i <;>
      simp [mutationAt, A, C, k₀, matrixA2, Fin.prod_univ_two, add_comm (z k), down, e4]
  have c1 : ∀ k, mutationAt k₁ (C k).1 (C k).2 = A (k + 1) := fun k => by
    refine Prod.ext (funext fun i => ?_) (hm _).2
    fin_cases i <;> simp [mutationAt, A, C, k₁, matrixA2, Fin.prod_univ_two, up, e1]
  have hA : ∀ k, LabelledReachable (A 0) (A k) := by
    have two : ∀ k, LabelledReachable (A 0) (A k) → LabelledReachable (A 0) (A (k + 2)) :=
      fun k hk => by
        rw [← e1 k]
        exact (hk.tail ⟨k₀, (a0 k).symm⟩).tail ⟨k₁, (c1 (k + 1)).symm⟩
    intro k
    have h2 := two 0 .refl
    have h4 := two _ h2
    have h1 := two _ h4
    have h3 := two _ h1
    fin_cases k
    · exact .refl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  ext w
  constructor
  · rintro ⟨T, hT, i, rfl⟩
    have : ∃ k, T = A k ∨ T = C k := by
      induction hT with
      | refl => exact ⟨0, .inl rfl⟩
      | tail _ hs ih =>
        obtain ⟨⟨j, hj⟩, rfl⟩ := hs
        obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases j
        · exact ⟨_, .inr (a0 k)⟩
        · exact ⟨_, .inr (a1 k)⟩
        · exact ⟨_, .inl (c0 k)⟩
        · exact ⟨_, .inl (c1 k)⟩
    obtain ⟨k, rfl | rfl⟩ := this <;> fin_cases i <;> exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨A k, hA k, 0, rfl⟩

/-- Type `A₂` in two indeterminates: there are five cluster variables. -/
theorem clusterVariables_A2_indeterminates :
    clusterVariables ((var : Fin 2 → RatFun 2), matrixA2) =
      {var 0, var 1, (var 1 + 1) / var 0, (var 0 + var 1 + 1) / (var 0 * var 1),
        (var 0 + 1) / var 1} := by
  let x : RatFun 2 := var 0
  let y : RatFun 2 := var 1
  have hx : x ≠ 0 := var_ne_zero 0
  have hy : y ≠ 0 := var_ne_zero 1
  have hy1 : y + 1 ≠ 0 := by
    have h := algebraMap_ne_zero (p := (X 1 + 1 : MvPolynomial (Fin 2) ℚ)) (fun _ => 1) (by norm_num)
    rwa [map_add, map_one] at h
  have hx1 : x + 1 ≠ 0 := by
    have h := algebraMap_ne_zero (p := (X 0 + 1 : MvPolynomial (Fin 2) ℚ)) (fun _ => 1) (by norm_num)
    rwa [map_add, map_one] at h
  have hxy : x + y + 1 ≠ 0 := by
    have h := algebraMap_ne_zero (p := (X 0 + X 1 + 1 : MvPolynomial (Fin 2) ℚ)) (fun _ => 1)
      (by norm_num)
    rwa [map_add, map_add, map_one] at h
  let z : Fin 5 → RatFun 2 := ![x, y, (y + 1) / x, (x + y + 1) / (x * y), (x + 1) / y]
  have hz : ![z 0, z 1] = (var : Fin 2 → RatFun 2) := funext fun i => by fin_cases i <;> rfl
  have h0 : ∀ k, z k ≠ 0 := Fin.forall_fin_succ.2 ⟨hx, Fin.forall_fin_succ.2 ⟨hy,
    Fin.forall_fin_succ.2 ⟨div_ne_zero hy1 hx, Fin.forall_fin_succ.2
      ⟨div_ne_zero hxy (mul_ne_zero hx hy), Fin.forall_fin_succ.2
        ⟨div_ne_zero hx1 hy, fun i => i.elim0⟩⟩⟩⟩⟩
  have g0 : x * ((y + 1) / x) = y + 1 := by field_simp
  have g1 : y * ((x + y + 1) / (x * y)) = (y + 1) / x + 1 := by field_simp; ring
  have g2 : (y + 1) / x * ((x + 1) / y) = (x + y + 1) / (x * y) + 1 := by field_simp; ring
  have g3 : (x + y + 1) / (x * y) * x = (x + 1) / y + 1 := by field_simp; ring
  have g4 : (x + 1) / y * y = x + 1 := by field_simp
  have hr : ∀ k, z k * z (k + 2) = z (k + 1) + 1 := Fin.forall_fin_succ.2 ⟨g0,
    Fin.forall_fin_succ.2 ⟨g1, Fin.forall_fin_succ.2 ⟨g2, Fin.forall_fin_succ.2 ⟨g3,
      Fin.forall_fin_succ.2 ⟨g4, fun i => i.elim0⟩⟩⟩⟩⟩
  have hv := clusterVariables_A2 z h0 hr
  rw [hz] at hv
  rw [hv]
  simp only [z, x, y, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

/-- The exchange matrix of type `A₃` of Hernandez and Leclerc, with three frozen labels. -/
def matrixA3 : Matrix (Fin 6) ({0, 1, 2} : Finset (Fin 6)) ℤ :=
  Matrix.of fun i j =>
    ![![0, -1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0]] i j

/-- Example 9 of Hernandez and Leclerc: the six further cluster variables of type `A₃`, for every
family with nonzero members. -/
theorem clusterVariables_A3 (x : Fin 6 → F) (hx : ∀ i, x i ≠ 0) :
    let S := (x, matrixA3)
    let V := clusterVariables S
    (x 1 + x 3) / x 0 ∈ V ∧ (x 0 * x 2 + x 4) / x 1 ∈ V ∧ (x 1 + x 5) / x 2 ∈ V ∧
      (x 4 * x 1 + x 3 * x 0 * x 2 + x 3 * x 4) / (x 0 * x 1) ∈ V ∧
      (x 4 * x 1 + x 5 * x 0 * x 2 + x 4 * x 5) / (x 1 * x 2) ∈ V ∧
      (x 4 * x 1 ^ 2 + x 3 * x 5 * x 0 * x 2 + x 3 * x 4 * x 1 + x 4 * x 5 * x 1 +
        x 3 * x 4 * x 5) / (x 0 * x 1 * x 2) ∈ V := by
  intro S V
  let k₀ : ({0, 1, 2} : Finset (Fin 6)) := ⟨0, by decide⟩
  let k₁ : ({0, 1, 2} : Finset (Fin 6)) := ⟨1, by decide⟩
  let k₂ : ({0, 1, 2} : Finset (Fin 6)) := ⟨2, by decide⟩
  let μ : ({0, 1, 2} : Finset (Fin 6)) → (Fin 6 → F) × Matrix (Fin 6) ({0, 1, 2} : Finset (Fin 6)) ℤ →
      (Fin 6 → F) × Matrix (Fin 6) ({0, 1, 2} : Finset (Fin 6)) ℤ := fun k T => mutationAt k T.1 T.2
  have r1 : ∀ k, LabelledReachable S (μ k S) := fun k => .single ⟨k, rfl⟩
  have r2 : ∀ k l, LabelledReachable S (μ l (μ k S)) := fun k l => (r1 k).tail ⟨l, rfl⟩
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  refine ⟨⟨_, r1 k₀, 0, ?_⟩, ⟨_, r1 k₁, 1, ?_⟩, ⟨_, r1 k₂, 2, ?_⟩, ⟨_, r2 k₀ k₁, 1, ?_⟩,
    ⟨_, r2 k₂ k₁, 1, ?_⟩, ⟨_, (r2 k₀ k₂).tail ⟨k₁, rfl⟩, 1, ?_⟩⟩ <;>
    simp +decide [μ, S, k₀, k₁, k₂, mutationAt, matrixMutation, matrixA3, Fin.prod_univ_six,
      Function.update] <;>
    field_simp <;> ring

/-- Example 10 of Hernandez and Leclerc: the frozen variables and the three longer cluster
variables of type `A₃` are polynomials in the initial ones and the first exchanged ones. -/
theorem generators_A3 (x : Fin 6 → F) (hx : ∀ i, x i ≠ 0) :
    let a := (x 1 + x 3) / x 0
    let b := (x 0 * x 2 + x 4) / x 1
    let c := (x 1 + x 5) / x 2
    x 3 = x 0 * a - x 1 ∧ x 4 = x 1 * b - x 0 * x 2 ∧ x 5 = x 2 * c - x 1 ∧
      (x 4 * x 1 + x 3 * x 0 * x 2 + x 3 * x 4) / (x 0 * x 1) = a * b - x 2 ∧
      (x 4 * x 1 + x 5 * x 0 * x 2 + x 4 * x 5) / (x 1 * x 2) = b * c - x 0 ∧
      (x 4 * x 1 ^ 2 + x 3 * x 5 * x 0 * x 2 + x 3 * x 4 * x 1 + x 4 * x 5 * x 1 +
        x 3 * x 4 * x 5) / (x 0 * x 1 * x 2) = a * b * c - x 0 * a - x 2 * c + x 1 := by
  intro a b c
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a, b, c] <;> field_simp <;> ring

/-- Lemma 10 of Hernandez and Leclerc for Example 9: the cluster algebra of type `A₃` contains
the subring generated by the initial variables `x i` and the three first exchanged ones, and the
six further cluster variables and the frozen ones lie in both. -/
theorem clusterSubring_A3 (x : Fin 6 → F) (hx : ∀ i, x i ≠ 0) :
    let a := (x 1 + x 3) / x 0
    let b := (x 0 * x 2 + x 4) / x 1
    let c := (x 1 + x 5) / x 2
    let R := Subring.closure {x 0, x 1, x 2, a, b, c}
    R ≤ clusterSubring (x, matrixA3) ∧
      ∀ v ∈ ({x 3, x 4, x 5, a, b, c,
          (x 4 * x 1 + x 3 * x 0 * x 2 + x 3 * x 4) / (x 0 * x 1),
          (x 4 * x 1 + x 5 * x 0 * x 2 + x 4 * x 5) / (x 1 * x 2),
          (x 4 * x 1 ^ 2 + x 3 * x 5 * x 0 * x 2 + x 3 * x 4 * x 1 + x 4 * x 5 * x 1 +
            x 3 * x 4 * x 5) / (x 0 * x 1 * x 2)} : Set F),
        v ∈ R ∧ v ∈ clusterSubring (x, matrixA3) := by
  intro a b c R
  obtain ⟨ha, hb, hc, -⟩ := clusterVariables_A3 x hx
  have hR : R ≤ clusterSubring (x, matrixA3) := by
    refine Subring.closure_le.2 ?_
    rintro v (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Subring.subset_closure ⟨_, .refl, 0, rfl⟩
    · exact Subring.subset_closure ⟨_, .refl, 1, rfl⟩
    · exact Subring.subset_closure ⟨_, .refl, 2, rfl⟩
    · exact Subring.subset_closure ha
    · exact Subring.subset_closure hb
    · exact Subring.subset_closure hc
  have m : ∀ v ∈ ({x 0, x 1, x 2, a, b, c} : Set F), v ∈ R := fun v hv => Subring.subset_closure hv
  have m0 : x 0 ∈ R := m _ (by simp)
  have m1 : x 1 ∈ R := m _ (by simp)
  have m2 : x 2 ∈ R := m _ (by simp)
  have ma : a ∈ R := m _ (by simp)
  have mb : b ∈ R := m _ (by simp)
  have mc : c ∈ R := m _ (by simp)
  obtain ⟨e3, e4, e5, e6, e7, e8⟩ := generators_A3 x hx
  refine ⟨hR, fun v hv => ?_⟩
  suffices hv' : v ∈ R from ⟨hv', hR hv'⟩
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e3 ▸ sub_mem (mul_mem m0 ma) m1
  · exact e4 ▸ sub_mem (mul_mem m1 mb) (mul_mem m0 m2)
  · exact e5 ▸ sub_mem (mul_mem m2 mc) m1
  · exact ma
  · exact mb
  · exact mc
  · exact e6 ▸ sub_mem (mul_mem ma mb) m2
  · exact e7 ▸ sub_mem (mul_mem mb mc) m0
  · exact e8 ▸ add_mem (sub_mem (sub_mem (mul_mem (mul_mem ma mb) mc) (mul_mem m0 ma))
      (mul_mem m2 mc)) m1

end Indeterminates

end Cluster.ReachableClustersTest

/-
The seed of type A₂ with trivial coefficients, and the five mutations that exchange its labels.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The pentagon recurrence as a walk of seeds

Five alternate mutations of the seed `(x₀, x₁)` with exchange matrix `!![0, 1; -1, 0]` give the
same seed with its two labels exchanged. The seeds on this walk are all the seeds that mutations
reach: their variables are five, `PentagonSeedExample.var`, and each seed holds two neighbours.
-/

namespace Cluster.SemifieldSeed

noncomputable section

open ClusterAlgebra MvPolynomial

namespace PentagonSeedExample

attribute [local instance] RankOneExample.isDomain

/-- The trivial semifield. -/
abbrev P := RankOneExample.P

/-- The field of rational functions in two variables over `ℤP`. -/
abbrev F := FractionRing (MvPolynomial (Fin 2) (MonoidAlgebra ℤ P))

/-- The seed with exchange matrix `!![0, 1; -1, 0]`. -/
def seed : SemifieldSeed P F (Fin 2) where
  x i := algebraMap (MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)) F (X i)
  y := 1
  B := !![0, 1; -1, 0]
  algebraicIndependent := (algebraicIndependent_X (Fin 2) (MonoidAlgebra ℤ P)).map'
    (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) _ F) (IsFractionRing.injective _ F)
  generates := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A :=
      MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)) z
    have h : ∀ a : MvPolynomial (Fin 2) (MonoidAlgebra ℤ P), algebraMap _ F a ∈
        Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range fun i =>
          algebraMap (MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)) F (X i)) := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r =>
        exact Subfield.subset_closure (Or.inl ⟨r, IsScalarTower.algebraMap_apply _ _ _ r⟩)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul]
        exact mul_mem ha (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    exact div_mem (h a) (h b)
  skewSymmetrizable := ⟨1, fun _ => one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

/-- All coefficients of the trivial semifield are one. -/
theorem coeff_eq_one (p : P) : (coeff p : F) = 1 := by
  rw [Subsingleton.elim p 1, map_one]

/-- A polynomial of value other than zero somewhere gives a non-zero element. -/
theorem aeval_ne_zero {a : MvPolynomial (Fin 2) (MonoidAlgebra ℤ P)} (v : Fin 2 → MonoidAlgebra ℤ P)
    (h : MvPolynomial.eval v a ≠ 0) : aeval seed.x a ≠ 0 := fun h' => h (by
  rw [seed.algebraicIndependent (h'.trans (map_zero _).symm), map_zero])

/-- The two variables of the initial seed differ. -/
theorem x_zero_ne_x_one : seed.x 0 ≠ seed.x 1 := fun h => by
  simpa using seed.algebraicIndependent.injective h

/-- Five alternate mutations. -/
def turned : SemifieldSeed P F (Fin 2) :=
  ((((seed.mutate 0).mutate 1).mutate 0).mutate 1).mutate 0

/-- The seed after five alternate mutations is reachable. -/
theorem reachable_turned : seed.Reachable turned :=
  ((((Relation.ReflTransGen.single ⟨0, rfl⟩).tail ⟨1, rfl⟩).tail ⟨0, rfl⟩).tail ⟨1, rfl⟩).tail
    ⟨0, rfl⟩

/-- The two mutations send the exchange matrix to its negative and back. -/
theorem matrix_turn : matrixMutation id (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 =
      !![0, -1; 1, 0] ∧
    matrixMutation id (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 = !![0, 1; -1, 0] := by
  decide

/-- The five mutations exchange the two labels. -/
theorem turned_eq : turned.x = seed.x ∘ Equiv.swap (0 : Fin 2) 1 ∧
    turned.y = seed.y ∘ Equiv.swap (0 : Fin 2) 1 ∧
    turned.B = seed.B.submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
  obtain ⟨hM0, hM1⟩ := matrix_turn
  refine ⟨?_, Subsingleton.elim _ _, ?_⟩
  swap
  · simp only [turned, mutate, seed, hM0, hM1]
    decide
  have h0 : seed.x 0 ≠ 0 := seed.algebraicIndependent.ne_zero 0
  have h1 : seed.x 1 ≠ 0 := seed.algebraicIndependent.ne_zero 1
  have g0 : 1 + seed.x 0 ≠ 0 := by
    have := aeval_ne_zero (a := 1 + X 0) (fun _ => 0) (by simp)
    rwa [map_add, map_one, aeval_X] at this
  have g1 : 1 + seed.x 1 ≠ 0 := by
    have := aeval_ne_zero (a := 1 + X 1) (fun _ => 0) (by simp)
    rwa [map_add, map_one, aeval_X] at this
  have g01 : 1 + seed.x 0 + seed.x 1 ≠ 0 := by
    have := aeval_ne_zero (a := 1 + X 0 + X 1) (fun _ => 0) (by simp)
    rwa [map_add, map_add, map_one, aeval_X, aeval_X] at this
  have step : ∀ (T : SemifieldSeed P F (Fin 2)) (k : Fin 2), (T.mutate k).x k =
      ((∏ i, T.x i ^ (T.B i k).toNat) + ∏ i, T.x i ^ (-T.B i k).toNat) / T.x k := fun T k => by
    simp [mutate, exchangeVariable, coeff_eq_one]
  have keep : ∀ (T : SemifieldSeed P F (Fin 2)) (k i : Fin 2), i ≠ k → (T.mutate k).x i = T.x i :=
    fun T k i h => Function.update_of_ne h _ _
  have hB : ∀ (T : SemifieldSeed P F (Fin 2)) (k : Fin 2),
      (T.mutate k).B = matrixMutation id T.B k := fun _ _ => rfl
  have b1 : (seed.mutate 0).B = !![0, -1; 1, 0] := hM0
  have b2 : ((seed.mutate 0).mutate 1).B = !![0, 1; -1, 0] := by rw [hB, b1, hM1]
  have b3 : (((seed.mutate 0).mutate 1).mutate 0).B = !![0, -1; 1, 0] := by rw [hB, b2, hM0]
  have b4 : ((((seed.mutate 0).mutate 1).mutate 0).mutate 1).B = !![0, 1; -1, 0] := by
    rw [hB, b3, hM1]
  have a1 : (seed.mutate 0).x 0 = (1 + seed.x 1) / seed.x 0 := by
    simp [step, Fin.prod_univ_two, show seed.B = !![0, 1; -1, 0] from rfl]
  have a2 : ((seed.mutate 0).mutate 1).x 1 =
      (1 + seed.x 0 + seed.x 1) / (seed.x 0 * seed.x 1) := by
    rw [step, keep seed 0 1 (by decide)]
    simp [Fin.prod_univ_two, b1, a1]
    field_simp
    ring
  have a3 : (((seed.mutate 0).mutate 1).mutate 0).x 0 = (1 + seed.x 0) / seed.x 1 := by
    rw [step, keep _ 1 0 (by decide)]
    simp [Fin.prod_univ_two, b2, a1, a2]
    field_simp
    ring
  have a4 : ((((seed.mutate 0).mutate 1).mutate 0).mutate 1).x 1 = seed.x 0 := by
    rw [step, keep _ 0 1 (by decide)]
    simp [Fin.prod_univ_two, b3, a2, a3]
    field_simp
    ring
  have a5 : turned.x 0 = seed.x 1 := by
    rw [turned, step, keep _ 1 0 (by decide)]
    simp [Fin.prod_univ_two, b4, a3, a4]
    field_simp
  funext i
  fin_cases i
  · simpa using a5
  · simpa [turned, keep _ (0 : Fin 2) 1 (by decide)] using a4

/-- The five cluster variables in their cyclic order. -/
def var : Fin 5 → F :=
  ![seed.x 0, seed.x 1, (1 + seed.x 1) / seed.x 0,
    (1 + seed.x 0 + seed.x 1) / (seed.x 0 * seed.x 1), (1 + seed.x 0) / seed.x 1]

/-- Numerators of the five variables. -/
def num : Fin 5 → MvPolynomial (Fin 2) (MonoidAlgebra ℤ P) :=
  ![X 0, X 1, 1 + X 1, 1 + X 0 + X 1, 1 + X 0]

/-- Denominators of the five variables. -/
def den : Fin 5 → MvPolynomial (Fin 2) (MonoidAlgebra ℤ P) := ![1, 1, X 0, X 0 * X 1, X 1]

/-- None of the five denominators vanishes in the field. -/
theorem den_ne_zero (i : Fin 5) : aeval seed.x (den i) ≠ 0 := by
  have h0 : seed.x 0 ≠ 0 := seed.algebraicIndependent.ne_zero 0
  have h1 : seed.x 1 ≠ 0 := seed.algebraicIndependent.ne_zero 1
  fin_cases i <;> simp [den, h0, h1]

/-- Each of the five variables is the fraction of its numerator and denominator. -/
theorem var_eq_div (i : Fin 5) : var i = aeval seed.x (num i) / aeval seed.x (den i) := by
  fin_cases i <;> simp [var, num, den]

/-- The five variables are distinct. -/
theorem var_injective : Function.Injective var := by
  intro i j h
  rw [var_eq_div, var_eq_div, div_eq_div_iff (den_ne_zero i) (den_ne_zero j), ← map_mul,
    ← map_mul] at h
  have h2 := congrArg (fun a => MonoidAlgebra.uniqueRingEquiv P (MvPolynomial.eval
    (fun k : Fin 2 => if k = 0 then (2 : MonoidAlgebra ℤ P) else 5) a))
    (seed.algebraicIndependent h)
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [num, den, map_ofNat] at h2)

/-- The exchange relations of the pentagon. -/
theorem var_exchange (i : Fin 5) : (1 + var (i + 1)) / var i = var (i + 2) ∧
    (1 + var i) / var (i + 1) = var (i + 4) := by
  have h0 : seed.x 0 ≠ 0 := seed.algebraicIndependent.ne_zero 0
  have h1 : seed.x 1 ≠ 0 := seed.algebraicIndependent.ne_zero 1
  have g : ∀ i, 2 ≤ i → aeval seed.x (num i) ≠ 0 := fun i hi =>
    aeval_ne_zero (fun _ => 0) (a := num i) <| by
      fin_cases i <;> first | exact absurd hi (by decide) | simp [num]
  have g2 := g 2 le_rfl
  have g3 := g 3 (by decide)
  have g4 := g 4 (by decide)
  simp [num] at g2 g3 g4
  constructor <;> fin_cases i <;> simp [var] <;> field_simp <;> ring

/-- The seed holds the variables `i`, `i + 1` in this order and has the first matrix, or holds
them in the other order and has its negative. -/
def IsAt (S : SemifieldSeed P F (Fin 2)) (i : Fin 5) : Prop :=
  S.x = ![var i, var (i + 1)] ∧ S.B = seed.B ∨ S.x = ![var (i + 1), var i] ∧ S.B = -seed.B

/-- The exchange relation of the pentagon: the mutated variable is one plus the other over the old
one. -/
theorem mutate_x_self (T : SemifieldSeed P F (Fin 2)) (hB : T.B = seed.B ∨ T.B = -seed.B)
    (k : Fin 2) : (T.mutate k).x k = (1 + T.x (k + 1)) / T.x k := by
  rcases hB with hB | hB <;> fin_cases k <;>
    simp [mutate, exchangeVariable, coeff_eq_one, hB, seed, Fin.prod_univ_two, add_comm]

/-- The initial seed holds the variables zero and one. -/
theorem isAt_seed : IsAt seed 0 :=
  Or.inl ⟨funext fun k => by fin_cases k <;> rfl, rfl⟩

/-- A mutation moves to one of the two neighbouring pairs. -/
theorem IsAt.mutate {S : SemifieldSeed P F (Fin 2)} {i : Fin 5} (h : IsAt S i) (k : Fin 2) :
    IsAt (S.mutate k) (i + 1) ∨ IsAt (S.mutate k) (i + 4) := by
  obtain ⟨e2, e4⟩ := var_exchange i
  have i12 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have i41 : i + 4 + 1 = i := by rw [add_assoc]; exact add_zero i
  have hM : ∀ k, matrixMutation id seed.B k = -seed.B ∧
      matrixMutation id (-seed.B) k = seed.B := by
    intro k
    simp only [seed]
    revert k
    decide
  have keep : ∀ k i : Fin 2, i ≠ k → (S.mutate k).x i = S.x i :=
    fun k i h => Function.update_of_ne h _ _
  rcases h with ⟨hx, hB⟩ | ⟨hx, hB⟩ <;> fin_cases k
  · refine Or.inl (Or.inr ⟨funext fun j => ?_, (congrArg (matrixMutation id · 0) hB).trans (hM 0).1⟩)
    fin_cases j <;> simp [mutate_x_self S (Or.inl hB), keep, hx, i12, e2]
  · refine Or.inr (Or.inr ⟨funext fun j => ?_, (congrArg (matrixMutation id · 1) hB).trans (hM 1).1⟩)
    fin_cases j <;> simp [mutate_x_self S (Or.inl hB), keep, hx, i41, e4]
  · refine Or.inr (Or.inl ⟨funext fun j => ?_, (congrArg (matrixMutation id · 0) hB).trans (hM 0).2⟩)
    fin_cases j <;> simp [mutate_x_self S (Or.inr hB), keep, hx, i41, e4]
  · refine Or.inl (Or.inl ⟨funext fun j => ?_, (congrArg (matrixMutation id · 1) hB).trans (hM 1).2⟩)
    fin_cases j <;> simp [mutate_x_self S (Or.inr hB), keep, hx, i12, e2]

/-- Every reached seed holds two neighbours among the five variables. -/
theorem exists_isAt {S : SemifieldSeed P F (Fin 2)} (h : seed.Reachable S) : ∃ i, IsAt S i := by
  induction h with
  | refl => exact ⟨0, isAt_seed⟩
  | tail _ hk ih =>
    obtain ⟨k, rfl⟩ := hk
    obtain ⟨i, hi⟩ := ih
    exact (hi.mutate k).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

/-- A seed at `i` has the variables `i` and `i + 1`. -/
theorem IsAt.range_eq {S : SemifieldSeed P F (Fin 2)} {i : Fin 5} (h : IsAt S i) :
    Set.range S.x = {var i, var (i + 1)} := by
  rcases h with ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp [hx, Set.pair_comm]

/-- Some mutation moves a seed at `i` to one at `i + 1`. -/
theorem IsAt.exists_mutate {S : SemifieldSeed P F (Fin 2)} {i : Fin 5} (h : IsAt S i) :
    ∃ k, IsAt (S.mutate k) (i + 1) := by
  obtain ⟨e2, -⟩ := var_exchange i
  have i12 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have key : ∀ k, var i ∉ Set.range (S.mutate k).x → IsAt (S.mutate k) (i + 1) := fun k hk =>
    (h.mutate k).resolve_right fun h' => hk <| by
      rw [h'.range_eq, show i + 4 + 1 = i by rw [add_assoc]; exact add_zero i]
      exact Or.inr rfl
  have hne : ∀ d : Fin 5, d ≠ 0 → var i ≠ var (i + d) := fun d hd e =>
    hd (by simpa using var_injective e)
  have hB : S.B = seed.B ∨ S.B = -seed.B := h.imp And.right And.right
  rcases h with ⟨hx, -⟩ | ⟨hx, -⟩
  · refine ⟨0, key 0 ?_⟩
    rintro ⟨j, hj⟩
    fin_cases j
    · exact hne 2 (by decide) (by simpa [mutate_x_self S hB, hx, e2] using hj.symm)
    · exact hne 1 (by decide) (by simpa [SemifieldSeed.mutate, hx] using hj.symm)
  · refine ⟨1, key 1 ?_⟩
    rintro ⟨j, hj⟩
    fin_cases j
    · exact hne 1 (by decide) (by simpa [SemifieldSeed.mutate, hx] using hj.symm)
    · exact hne 2 (by decide) (by simpa [mutate_x_self S hB, hx, e2] using hj.symm)

/-- Each of the five pairs is reached. -/
theorem exists_reachable_isAt (i : Fin 5) : ∃ S, seed.Reachable S ∧ IsAt S i := by
  have step : ∀ i, (∃ S, seed.Reachable S ∧ IsAt S i) →
      ∃ S, seed.Reachable S ∧ IsAt S (i + 1) := by
    rintro i ⟨S, hS, h⟩
    obtain ⟨k, hk⟩ := h.exists_mutate
    exact ⟨_, hS.tail ⟨k, rfl⟩, hk⟩
  have h0 : ∃ S, seed.Reachable S ∧ IsAt S 0 := ⟨seed, .refl, isAt_seed⟩
  have h1 := step 0 h0
  have h2 := step 1 h1
  have h3 := step 2 h2
  have h4 := step 3 h3
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

end PentagonSeedExample

end

end Cluster.SemifieldSeed

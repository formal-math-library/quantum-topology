/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ClusterType
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Free seeds of rank two

In the field `ℚ(x, y)` the seed `(x, y)` of the quiver `A₂` has five cluster variables and finite
type `A₂`, while that of the Kronecker quiver has infinitely many and no finite type.

## Main statements

* `Cluster.hasFiniteClusterType_free_A_two`.
* `Cluster.infinite_clusterVariables_free_kronecker`.
-/

noncomputable section

namespace Cluster

open SkewSymmetrizableSeed MvPolynomial

/-- The exchange matrix of rank two with entries `±b` off the diagonal. -/
abbrev rankTwoMatrix (b : ℤ) : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  Matrix.of fun i j => !![0, b; -b, 0] i j

/-- The seed of two indeterminates over `ℚ` with the matrix `rankTwoMatrix b`. -/
abbrev freeRankTwo (b : ℤ) : (Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ)) ×
    Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  (fun i => algebraMap (MvPolynomial (Fin 2) ℚ) _ (X i), rankTwoMatrix b)

/-- The initial variables are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_freeRankTwo (b : ℤ) :
    AlgebraicIndependent ℚ (freeRankTwo b).1 :=
  (algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ))) (IsFractionRing.injective _ _)

/-- The initial variables are algebraically independent over `ℤ`. -/
theorem algebraicIndependent_int_freeRankTwo (b : ℤ) :
    ∀ alg : Algebra ℤ (FractionRing (MvPolynomial (Fin 2) ℚ)),
      @AlgebraicIndependent (Fin 2) ℤ _ (freeRankTwo b).1 _ _ alg := fun alg => by
  rw [algebraicIndependent_iff_injective_aeval]
  have h := algebraicIndependent_freeRankTwo b
  rw [algebraicIndependent_iff_injective_aeval] at h
  have e : (aeval (freeRankTwo b).1 : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] _).toRingHom =
      (aeval (freeRankTwo b).1 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] _).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_ <;> simp
  intro x y hxy
  refine map_injective (Int.castRingHom ℚ) Int.cast_injective (h ?_)
  simpa using (RingHom.congr_fun e x).symm.trans (hxy.trans (RingHom.congr_fun e y))

/-- The Cartan matrix of type `A₂` is of finite type. -/
theorem isFiniteTypeCartan_A_two : (CartanMatrix.A 2).IsFiniteTypeCartan := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    first
    | decide
    | (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- Mutation in rank two reverses the matrix and replaces one variable. -/
theorem mutationAt_rankTwoMatrix {F : Type*} [Field F] {b : ℕ} (k : (Finset.univ : Finset (Fin 2)))
    (x : Fin 2 → F) {B : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ}
    (hB : B = rankTwoMatrix b ∨ B = rankTwoMatrix (-b)) :
    ((mutationAt k x B).2 = rankTwoMatrix b ∨ (mutationAt k x B).2 = rankTwoMatrix (-b)) ∧
      (mutationAt k x B).1 k = (1 + x (1 - k) ^ b) / x k ∧
      (mutationAt k x B).1 (1 - k) = x (1 - k) := by
  obtain ⟨k, hk⟩ := k
  refine ⟨?_, ?_, ?_⟩
  · rcases hB with rfl | rfl
    · right
      ext u ⟨v, hv⟩
      fin_cases k <;> fin_cases u <;> fin_cases v <;>
        simp [mutationAt, matrixMutation]
    · left
      ext u ⟨v, hv⟩
      fin_cases k <;> fin_cases u <;> fin_cases v <;>
        simp [mutationAt, matrixMutation]
  · rcases hB with rfl | rfl <;> fin_cases k <;>
      simp [mutationAt, Fin.prod_univ_two, add_comm]
  · fin_cases k <;> simp [mutationAt]

/-- **The free seed of `A₂` has finite type `A₂`.** -/
theorem hasFiniteClusterType_free_A_two :
    HasFiniteClusterType (freeRankTwo 1) (CartanMatrix.A 2) := by
  let ι := algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
  let x := ι (X 0)
  let y := ι (X 1)
  have hne : ∀ p : MvPolynomial (Fin 2) ℚ, eval 1 p ≠ 0 → ι p ≠ 0 := fun p hp h =>
    hp (by rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) _ (h.trans (map_zero ι).symm),
      map_zero])
  have hx : x ≠ 0 := hne _ (by simp)
  have hy : y ≠ 0 := hne _ (by simp)
  have hx1 : 1 + x ≠ 0 := by
    have h := hne (1 + X 0) (by norm_num)
    rwa [map_add, map_one] at h
  have hy1 : 1 + y ≠ 0 := by
    have h := hne (1 + X 1) (by norm_num)
    rwa [map_add, map_one] at h
  have hxy : 1 + x + y ≠ 0 := by
    have h := hne (1 + X 0 + X 1) (by norm_num)
    rwa [map_add, map_add, map_one] at h
  let u : Fin 5 → FractionRing (MvPolynomial (Fin 2) ℚ) :=
    ![x, y, (1 + y) / x, (1 + x + y) / (x * y), (1 + x) / y]
  have hrec : ∀ n : Fin 5, (1 + u (n + 1)) / u n = u (n + 2) ∧
      (1 + u n) / u (n + 1) = u (n + 4) := by
    intro n
    fin_cases n <;> simp [u] <;> constructor <;> field_simp <;> ring
  have key : ∀ T, LabelledReachable (freeRankTwo 1) T →
      (T.2 = rankTwoMatrix 1 ∨ T.2 = rankTwoMatrix (-1)) ∧
        ∃ n : Fin 5, (T.1 0 = u n ∧ T.1 1 = u (n + 1)) ∨ (T.1 1 = u n ∧ T.1 0 = u (n + 1)) := by
    intro T hT
    induction hT with
    | refl => exact ⟨.inl rfl, 0, .inl ⟨rfl, rfl⟩⟩
    | @tail T T' _ h ih =>
      obtain ⟨k, rfl⟩ := h
      obtain ⟨hB, n, hn⟩ := ih
      obtain ⟨h1, h2, h3⟩ := mutationAt_rankTwoMatrix (b := 1) k T.1 hB
      refine ⟨h1, ?_⟩
      obtain ⟨k, hk⟩ := k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, sub_zero, sub_self, pow_one] at h2 h3 ⊢
      · rcases hn with ⟨e, e'⟩ | ⟨e, e'⟩
        · exact ⟨n + 1, .inr ⟨by rw [h3, e'],
            by rw [h2, e, e', (hrec n).1, add_assoc]; rfl⟩⟩
        · exact ⟨n + 4, .inl ⟨by rw [h2, e, e', (hrec n).2],
            by rw [h3, e, add_assoc, show (4 : Fin 5) + 1 = 0 from rfl, add_zero]⟩⟩
      · rcases hn with ⟨e, e'⟩ | ⟨e, e'⟩
        · exact ⟨n + 4, .inr ⟨by rw [h2, e, e', (hrec n).2],
            by rw [h3, e, add_assoc, show (4 : Fin 5) + 1 = 0 from rfl, add_zero]⟩⟩
        · exact ⟨n + 1, .inl ⟨by rw [h3, e'],
            by rw [h2, e, e', (hrec n).1, add_assoc]; rfl⟩⟩
  refine ⟨algebraicIndependent_int_freeRankTwo 1 _, ⟨fun _ => 1, fun _ => Int.one_pos, ?_⟩,
    isFiniteTypeCartan_A_two, (Set.finite_range u).subset ?_, freeRankTwo 1, .refl,
    Equiv.subtypeUnivEquiv Finset.mem_univ, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp [Cluster.principalPart]
  · rintro z ⟨T, hT, i, rfl⟩
    obtain ⟨-, n, ⟨e, e'⟩ | ⟨e, e'⟩⟩ := key T hT <;> fin_cases i
    exacts [⟨n, e.symm⟩, ⟨n + 1, e'.symm⟩, ⟨n + 1, e'.symm⟩, ⟨n, e.symm⟩]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cluster.principalPart, Matrix.cartanCounterpart, CartanMatrix.A]

/-- `z` takes the value `r` at `(1, 1)`, as a fraction with positive numerator and denominator. -/
def HasPosValue (z : FractionRing (MvPolynomial (Fin 2) ℚ)) (r : ℚ) : Prop :=
  ∃ a b : MvPolynomial (Fin 2) ℚ, 0 < eval 1 a ∧ 0 < eval 1 b ∧ eval 1 a = r * eval 1 b ∧
    z * algebraMap _ _ b = algebraMap _ _ a

namespace HasPosValue

variable {z w : FractionRing (MvPolynomial (Fin 2) ℚ)} {r s : ℚ}

/-- An indeterminate has value `1`. -/
theorem X_one (i : Fin 2) : HasPosValue (algebraMap _ _ (X i : MvPolynomial (Fin 2) ℚ)) 1 :=
  ⟨X i, 1, by simp, by simp, by simp, by simp⟩

/-- Only one value. -/
theorem eq (h : HasPosValue z r) (h' : HasPosValue z s) : r = s := by
  obtain ⟨a, b, -, hb, hab, he⟩ := h
  obtain ⟨a', b', -, hb', hab', he'⟩ := h'
  have h1 : a * b' = a' * b := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ)) (by rw [map_mul, map_mul, ← he, ← he']; ring)
  have h2 := congrArg (eval (1 : Fin 2 → ℚ)) h1
  rw [map_mul, map_mul, hab, hab'] at h2
  have h3 : r * (eval 1 b * eval 1 b') = s * (eval 1 b * eval 1 b') := by linear_combination h2
  exact mul_right_cancel₀ (mul_pos hb hb').ne' h3

/-- Values pass through `(1 + w ^ 2) / z`. -/
theorem exchange (hz : HasPosValue z r) (hw : HasPosValue w s) :
    HasPosValue ((1 + w ^ 2) / z) ((1 + s ^ 2) / r) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hz
  obtain ⟨a', b', ha', hb', hab', he'⟩ := hw
  have hr : r ≠ 0 := fun h => ha.ne' (by rw [hab, h, zero_mul])
  have hbz : algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) a ≠ 0 :=
    fun h => ha.ne' (by rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) _
      (h.trans (map_zero _).symm), map_zero])
  have hz0 : z ≠ 0 := fun h => hbz (by rw [← he, h, zero_mul])
  refine ⟨(b' ^ 2 + a' ^ 2) * b, b' ^ 2 * a, ?_, ?_, ?_, ?_⟩
  · simp only [map_mul, map_add, map_pow]; positivity
  · simp only [map_mul, map_pow]; positivity
  · simp only [map_mul, map_add, map_pow, hab', hab]
    field_simp
  · simp only [map_mul, map_add, map_pow, ← he, ← he']
    field_simp

end HasPosValue

/-- **The free Kronecker seed has infinitely many cluster variables.** -/
theorem infinite_clusterVariables_free_kronecker :
    (clusterVariables (freeRankTwo 2)).Infinite := by
  suffices h : ∀ N : ℕ, ∃ T, LabelledReachable (freeRankTwo 2) T ∧
      (T.2 = rankTwoMatrix 2 ∨ T.2 = rankTwoMatrix (-2)) ∧
      ∃ (k : (Finset.univ : Finset (Fin 2))) (r s : ℚ), HasPosValue (T.1 k) r ∧
        HasPosValue (T.1 (1 - (k : Fin 2))) s ∧
        1 ≤ r ∧ r ≤ s ∧ (N : ℚ) ≤ s ∧ r ^ 2 + s ^ 2 + 1 = 3 * r * s by
    intro hfin
    choose T hT _ k r s _ hs _ _ hN _ using h
    have hval : {v : ℚ | ∃ z ∈ clusterVariables (freeRankTwo 2), HasPosValue z v}.Finite := by
      refine (hfin.biUnion fun z _ => Set.Subsingleton.finite
        (s := {v | HasPosValue z v}) fun a ha b hb => ha.eq hb).subset ?_
      rintro v ⟨z, hz, hv⟩
      exact Set.mem_biUnion hz hv
    obtain ⟨M, hM⟩ := hval.bddAbove
    obtain ⟨N, hNM⟩ := exists_nat_gt M
    linarith [hN N, hM ⟨_, ⟨T N, hT N, _, rfl⟩, hs N⟩]
  intro N
  induction N with
  | zero =>
    exact ⟨freeRankTwo 2, .refl, .inl rfl, ⟨0, Finset.mem_univ _⟩, 1, 1, HasPosValue.X_one 0,
      HasPosValue.X_one _, le_rfl, le_rfl, by simp, by norm_num⟩
  | succ N ih =>
    obtain ⟨T, hT, hB, k, r, s, hr, hs, h1, hle, hN, hinv⟩ := ih
    obtain ⟨hB', h2, h3⟩ := mutationAt_rankTwoMatrix (b := 2) k T.1 hB
    have hd : (1 + s ^ 2) / r = 3 * s - r := by
      rw [div_eq_iff (by linarith : (0 : ℚ) < r).ne']; linear_combination hinv
    refine ⟨mutationAt k T.1 T.2, hT.tail ⟨k, rfl⟩, hB', ⟨1 - (k : Fin 2), Finset.mem_univ _⟩,
      s, (1 + s ^ 2) / r, ?_, ?_, h1.trans hle, ?_, ?_, ?_⟩
    · rw [h3]; exact hs
    · rw [sub_sub_cancel, h2]; exact hr.exchange hs
    · linarith
    · push_cast; linarith
    · rw [hd]; linear_combination hinv

/-- The free Kronecker seed has no finite type. -/
theorem not_hasFiniteClusterType_free_kronecker {J : Type*} [Finite J] [DecidableEq J]
    (A : Matrix J J ℤ) : ¬ HasFiniteClusterType (freeRankTwo 2) A :=
  fun h => infinite_clusterVariables_free_kronecker h.2.2.2.1

end Cluster

end

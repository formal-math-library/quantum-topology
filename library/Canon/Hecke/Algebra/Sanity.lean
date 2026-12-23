import Canon.Hecke.Algebra
import Canon.Hecke.Tower
import Canon.Hecke.LevelBraidQuotient
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.ConjAnti
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Reflection
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Tests for the type A Hecke algebra

The defining relations and the universal property, the small cases `n ≤ 2`, the
one-dimensional representations, invertibility of the generators, freeness of rank `n!` with
the basis of `n!` products of descending words, the isomorphism with the group algebra of the
symmetric group at `a = 0`, `b = 1`, the Burau matrices as a representation, non-commutativity
for three strands, the isomorphism with the group algebra of the braid group modulo the skein
relation, the isomorphisms between the normalisations of the quadratic relation, and the
idempotent generators `(q - T i) / (1 + q)`: their relations, that they generate, and the star
operation fixing them.
-/

namespace HeckeAlgebraB.AlgebraSanity

open Matrix Equiv

section Relations

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The quadratic relation holds for every generator. -/
theorem quadratic (i : Fin (n - 1)) :
    T a b i * T a b i = a • T a b i + algebraMap R (HeckeAlgebraB R a b n) b :=
  T_mul_self a b i

/-- In the one-parameter normalisation `a = t - 1`, `b = t` the quadratic relation reads
`x ^ 2 = (t - 1) x + t`. -/
theorem quadratic_one_parameter (t : R) (i : Fin (n - 1)) :
    T (t - 1) t i ^ 2 = (t - 1) • T (t - 1) t i + t • (1 : HeckeAlgebraB R (t - 1) t n) := by
  rw [pow_two, T_mul_self, Algebra.algebraMap_eq_smul_one]

/-- Neighbouring generators satisfy the braid relation. -/
theorem braid (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    T a b i * T a b j * T a b i = T a b j * T a b i * T a b j :=
  T_braid a b i j h

/-- Generators at distance at least two commute. -/
theorem far_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    T a b i * T a b j = T a b j * T a b i :=
  T_comm a b i j h

/-- The generators generate the algebra. -/
theorem generated : Algebra.adjoin R (Set.range (T a b (n := n))) = ⊤ :=
  adjoin_range_T a b

/-- The universal property of the presentation: elements of an algebra that satisfy the three
relations are the images of the generators under exactly one algebra map. -/
theorem universal_property {A : Type*} [Ring A] [Algebra R A] (f : Fin (n - 1) → A)
    (hq : ∀ i, f i * f i = a • f i + algebraMap R A b)
    (hb : ∀ i j : Fin (n - 1), j.val = i.val + 1 → f i * f j * f i = f j * f i * f j)
    (hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i) :
    ∃! φ : HeckeAlgebraB R a b n →ₐ[R] A, ∀ i, φ (T a b i) = f i :=
  ⟨lift a b f hq hb hc, lift_T a b f hq hb hc,
    fun φ hφ => algHom_ext a b fun i => by rw [hφ, lift_T]⟩

/-- When `b` is invertible every generator is a unit, with inverse `b⁻¹ (T i - a)`. -/
theorem generator_inverse [Invertible b] (i : Fin (n - 1)) :
    T a b i * (⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n))) = 1 ∧
      (⅟b • (T a b i - a • (1 : HeckeAlgebraB R a b n))) * T a b i = 1 :=
  ⟨T_mul_inv a b i, inv_mul_T a b i⟩

/-- In the one-parameter normalisation over a field, for `t ≠ 0`, the inverse of a generator
`x` is `t⁻¹ x + (t⁻¹ - 1)`. -/
theorem generator_inverse_one_parameter {k : Type*} [Field k] (t : k) (ht : t ≠ 0)
    (i : Fin (n - 1)) :
    T (t - 1) t i * (t⁻¹ • T (t - 1) t i + (t⁻¹ - 1) • (1 : HeckeAlgebraB k (t - 1) t n)) = 1 := by
  have h := T_mul_self (t - 1) t i
  rw [Algebra.algebraMap_eq_smul_one] at h
  have h0 : t⁻¹ * (t - 1) + (t⁻¹ - 1) = 0 := by
    field_simp
    ring
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, h, smul_add, smul_smul, smul_smul,
    add_right_comm, ← add_smul, h0, zero_smul, zero_add, inv_mul_cancel₀ ht, one_smul]

/-- Every root `r` of `x ^ 2 = a x + b` gives a one-dimensional representation sending all
generators to `r`. -/
theorem exists_character (r : R) (hr : r * r = a * r + b) :
    ∃ χ : HeckeAlgebraB R a b n →ₐ[R] R, ∀ i, χ (T a b i) = r :=
  ⟨lift a b (fun _ => r) (fun _ => by simpa using hr) (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    fun i => lift_T a b _ _ _ _ i⟩

/-- A one-dimensional representation sends each generator to a root of `x ^ 2 = a x + b`. -/
theorem character_root (χ : HeckeAlgebraB R a b n →ₐ[R] R) (i : Fin (n - 1)) :
    χ (T a b i) * χ (T a b i) = a * χ (T a b i) + b := by
  have h := congrArg χ (T_mul_self a b i)
  simpa using h

/-- Over a domain and for `b ≠ 0`, a one-dimensional representation takes the same value on all
generators: there is one such representation for each root of `x ^ 2 = a x + b` and no other. -/
theorem character_eq [IsDomain R] (hb : b ≠ 0) (χ : HeckeAlgebraB R a b n →ₐ[R] R)
    (i j : Fin (n - 1)) : χ (T a b i) = χ (T a b j) := by
  have hne : ∀ k : Fin (n - 1), χ (T a b k) ≠ 0 := fun k h0 =>
    hb (by simpa [h0] using (character_root a b χ k).symm)
  have hadj : ∀ k l : Fin (n - 1), l.val = k.val + 1 → χ (T a b k) = χ (T a b l) := by
    intro k l hkl
    have h := congrArg χ (T_braid a b k l hkl)
    simp only [map_mul] at h
    have h' : χ (T a b k) * χ (T a b l) * (χ (T a b k) - χ (T a b l)) = 0 := by
      rw [mul_sub, h]
      ring
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact absurd h1 (mul_ne_zero (hne k) (hne l))
    · exact sub_eq_zero.1 h1
  have h0 : ∀ (m : ℕ) (hm : m < n - 1),
      χ (T a b ⟨m, hm⟩) = χ (T a b ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩) := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [← ih (Nat.lt_of_succ_lt hm)]
      exact (hadj ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ rfl).symm
  exact (h0 i.val i.2).trans (h0 j.val j.2).symm

/-- The one-parameter algebra `H_n(t)` is given back: for `x₁, …, x_(n-1)` in an algebra, with
`x_i x_k = x_k x_i` for `|i - k| ≥ 2`, `x_i x_(i+1) x_i = x_(i+1) x_i x_(i+1)` and
`x_i ^ 2 = (t - 1) x_i + t`, there is exactly one algebra map from the algebra with parameters
`(t - 1, t)` sending `T (i - 1)` to `x_i`, and the generators satisfy these relations. -/
theorem one_parameter_presentation {A : Type*} [Ring A] [Algebra R A] (t : R) (x : ℕ → A) :
    ((∀ i k, 1 ≤ i → i ≤ n - 1 → 1 ≤ k → k ≤ n - 1 → 2 ≤ |(i : ℤ) - k| → x i * x k = x k * x i) ∧
        (∀ i, 1 ≤ i → i + 1 ≤ n - 1 → x i * x (i + 1) * x i = x (i + 1) * x i * x (i + 1)) ∧
        ∀ i, 1 ≤ i → i ≤ n - 1 → x i ^ 2 = (t - 1) • x i + t • (1 : A)) ↔
      ∃! φ : HeckeAlgebraB R (t - 1) t n →ₐ[R] A,
        ∀ i : Fin (n - 1), φ (T (t - 1) t i) = x (i.val + 1) := by
  constructor
  · rintro ⟨hc, hb, hq⟩
    refine universal_property (t - 1) t (fun i : Fin (n - 1) => x (i.val + 1)) (fun i => ?_)
      (fun i j h => ?_) fun i j h => ?_
    · simpa [pow_two, Algebra.algebraMap_eq_smul_one] using hq (i.val + 1) (by omega) (by omega)
    · simpa [h] using hb (i.val + 1) (by omega) (by omega)
    · exact hc _ _ (by omega) (by omega) (by omega) (by omega)
        (by rw [le_abs]; right; push_cast; omega)
  · rintro ⟨φ, hφ, -⟩
    have hx : ∀ i, (h0 : 1 ≤ i) → (h : i ≤ n - 1) → x i = φ (T (t - 1) t ⟨i - 1, by omega⟩) :=
      fun i h1 h2 => by rw [hφ]; simp [Nat.sub_add_cancel h1]
    refine ⟨fun i k hi hi' hk hk' h => ?_, fun i hi hi' => ?_, fun i hi hi' => ?_⟩
    · rw [hx i hi hi', hx k hk hk', ← map_mul, ← map_mul]
      rcases le_abs.1 h with h | h
      · rw [T_comm (t - 1) t ⟨k - 1, _⟩ ⟨i - 1, _⟩ (by simp; omega)]
      · rw [T_comm (t - 1) t ⟨i - 1, _⟩ ⟨k - 1, _⟩ (by simp; omega)]
    · rw [hx i hi (by omega), hx (i + 1) (by omega) hi', ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, T_braid (t - 1) t ⟨i - 1, _⟩ ⟨i + 1 - 1, _⟩ (by simp; omega)]
    · rw [hx i hi hi', pow_two, ← map_mul, T_mul_self, map_add, map_smul, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one]

/-- For a unit `x` of the ground ring and an invertible element `u`, the framed skein relation
`x⁻¹ u - x u⁻¹ = z` is the quadratic relation `u ^ 2 = x z u + x ^ 2`. -/
theorem framed_relation_iff {A : Type*} [Ring A] [Algebra R A] (x : Rˣ) (z : R) (u : Aˣ) :
    (↑x⁻¹ : R) • (u : A) - (x : R) • ((u⁻¹ : Aˣ) : A) = algebraMap R A z ↔
      (u : A) * u = ((x : R) * z) • (u : A) + algebraMap R A ((x : R) ^ 2) := by
  rw [← u.mul_left_inj, sub_mul, smul_mul_assoc, smul_mul_assoc, u.inv_mul,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    sub_eq_iff_eq_add]
  constructor <;> intro h
  · have h' := congrArg ((x : R) • ·) h
    simp only [smul_smul, smul_add, Units.mul_inv, one_smul, ← pow_two] at h'
    rw [pow_two (x : R)]
    simpa [pow_two] using h'
  · rw [h, smul_add, smul_smul, smul_smul, ← mul_assoc, Units.inv_mul, one_mul, pow_two,
      ← mul_assoc, Units.inv_mul, one_mul]

/-- The framed algebra of Aiston and Morton is given back: for a unit `x` and an element `z` of
the ground ring, invertible elements `σ₁, …, σ_(n-1)` of an algebra satisfy the far commutation,
the braid relation and `x⁻¹ σᵢ - x σᵢ⁻¹ = z` exactly when one and only one algebra map from
the algebra with parameters `(x z, x ^ 2)` sends `T (i - 1)` to `σᵢ`; and these generators are
themselves invertible and satisfy the relation. -/
theorem framed_presentation {A : Type*} [Ring A] [Algebra R A] (x : Rˣ) (z : R) (u : ℕ → Aˣ) :
    (((∀ i k, 1 ≤ i → i ≤ n - 1 → 1 ≤ k → k ≤ n - 1 → 1 < |(i : ℤ) - k| →
            u i * u k = u k * u i) ∧
          (∀ i, 1 ≤ i → i + 1 ≤ n - 1 → u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1)) ∧
          ∀ i, 1 ≤ i → i ≤ n - 1 →
            (↑x⁻¹ : R) • (u i : A) - (x : R) • (((u i)⁻¹ : Aˣ) : A) = algebraMap R A z) ↔
        ∃! φ : HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) n →ₐ[R] A,
          ∀ i : Fin (n - 1), φ (T ((x : R) * z) ((x : R) ^ 2) i) = u (i.val + 1)) ∧
      ∀ i : Fin (n - 1), ∃ v : (HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) n)ˣ,
        ↑v = T ((x : R) * z) ((x : R) ^ 2) i ∧
          (↑x⁻¹ : R) • (v : HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) n) -
              (x : R) • ((v⁻¹ : (HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) n)ˣ) :
                HeckeAlgebraB R ((x : R) * z) ((x : R) ^ 2) n) = algebraMap R _ z := by
  refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
  · rintro ⟨hc, hb, hq⟩
    refine universal_property _ _ (fun i : Fin (n - 1) => (u (i.val + 1) : A)) (fun i => ?_)
      (fun i j h => ?_) fun i j h => ?_
    · exact (framed_relation_iff x z _).1 (hq _ (by omega) (by omega))
    · simpa [h] using congrArg Units.val (hb (i.val + 1) (by omega) (by omega))
    · exact congrArg Units.val (hc _ _ (by omega) (by omega) (by omega) (by omega)
        (by rw [lt_abs]; right; push_cast; omega))
  · rintro ⟨φ, hφ, -⟩
    have hu : ∀ i, (h0 : 1 ≤ i) → (h : i ≤ n - 1) →
        (u i : A) = φ (T ((x : R) * z) ((x : R) ^ 2) ⟨i - 1, by omega⟩) :=
      fun i h1 h2 => by rw [hφ]; simp [Nat.sub_add_cancel h1]
    refine ⟨fun i k hi hi' hk hk' h => Units.ext ?_, fun i hi hi' => Units.ext ?_,
      fun i hi hi' => (framed_relation_iff x z _).2 ?_⟩
    · rw [Units.val_mul, Units.val_mul, hu i hi hi', hu k hk hk', ← map_mul, ← map_mul]
      rcases lt_abs.1 h with h | h
      · rw [T_comm _ _ ⟨k - 1, _⟩ ⟨i - 1, _⟩ (by simp; omega)]
      · rw [T_comm _ _ ⟨i - 1, _⟩ ⟨k - 1, _⟩ (by simp; omega)]
    · simp only [Units.val_mul]
      rw [hu i hi (by omega), hu (i + 1) (by omega) hi', ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, T_braid _ _ ⟨i - 1, _⟩ ⟨i + 1 - 1, _⟩ (by simp; omega)]
    · rw [hu i hi hi', ← map_mul, T_mul_self, map_add, map_smul, AlgHom.commutes]
  · have : Invertible ((x : R) ^ 2) := (x ^ 2).invertible.copy _ (by simp)
    refine ⟨⟨T _ _ i, _, T_mul_inv _ _ i, inv_mul_T _ _ i⟩, rfl, ?_⟩
    exact (framed_relation_iff x z _).2 (T_mul_self _ _ i)

/-- At the parameters `(0, 0)` the algebra is the nilCoxeter algebra: the generators square to
zero, and they are nonzero over a nonzero ring. -/
theorem nilCoxeter_two_strands [Nontrivial R] :
    (T (0 : R) 0 (0 : Fin (2 - 1))) ^ 2 = 0 ∧ T (0 : R) 0 (0 : Fin (2 - 1)) ≠ 0 := by
  refine ⟨by rw [pow_two, T_mul_self, zero_smul, map_zero, add_zero], fun h => ?_⟩
  let M : Fin (2 - 1) → Matrix (Fin 2) (Fin 2) R := fun _ => !![0, 0; 1, 0]
  have hq : ∀ i, M i * M i = (0 : R) • M i + algebraMap R (Matrix (Fin 2) (Fin 2) R) 0 := by
    intro i
    ext j k
    fin_cases j <;> fin_cases k <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have h' := congrArg (lift 0 0 M hq (fun i j h => absurd h (by omega))
    (fun i j h => absurd h (by omega))) h
  rw [lift_T, map_zero] at h'
  simpa [M] using congrFun (congrFun h' 1) 0

end Relations

section SmallCases

variable {R : Type*} [CommRing R] (a b : R)

/-- On at most one strand there is no generator, and the algebra is the ground ring. -/
theorem bijective_algebraMap_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (algebraMap R (HeckeAlgebraB R a b n)) := by
  have hempty : IsEmpty (Fin (n - 1)) := by
    have : n - 1 = 0 := by omega
    rw [this]
    infer_instance
  let ε : HeckeAlgebraB R a b n →ₐ[R] R :=
    lift a b isEmptyElim (fun i => isEmptyElim i) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  refine ⟨fun r s h => ?_, fun x => ?_⟩
  · simpa using congrArg ε h
  · induction x using induction_on a b with
    | scalar r => exact ⟨r, rfl⟩
    | gen i => exact isEmptyElim i
    | add x y hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      exact ⟨r + s, map_add _ r s⟩
    | mul x y hx hy =>
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := hy
      exact ⟨r * s, map_mul _ r s⟩

/-- The companion matrix of `x ^ 2 - a x - b` satisfies the quadratic relation. -/
theorem companion_sq : (!![0, b; 1, a] : Matrix (Fin 2) (Fin 2) R) * !![0, b; 1, a] =
    a • !![0, b; 1, a] + algebraMap R (Matrix (Fin 2) (Fin 2) R) b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;> ring

/-- On two strands the algebra is free of rank two with basis `1`, `T 0`: every element is
`r + s • T 0` for exactly one pair `(r, s)`. -/
theorem existsUnique_two_strands (x : HeckeAlgebraB R a b 2) :
    ∃! p : R × R, x = algebraMap R (HeckeAlgebraB R a b 2) p.1 + p.2 • T a b 0 := by
  have hex : ∃ p : R × R, x = algebraMap R (HeckeAlgebraB R a b 2) p.1 + p.2 • T a b 0 := by
    induction x using induction_on a b with
    | scalar r => exact ⟨(r, 0), by simp⟩
    | gen i =>
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      exact ⟨(0, 1), by simp⟩
    | add x y hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨p', rfl⟩ := hy
      exact ⟨(p.1 + p'.1, p.2 + p'.2), by simp only [map_add, add_smul]; abel⟩
    | mul x y hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨p', rfl⟩ := hy
      refine ⟨(p.1 * p'.1 + p.2 * p'.2 * b, p.1 * p'.2 + p.2 * p'.1 + p.2 * p'.2 * a), ?_⟩
      have hT := T_mul_self a b (0 : Fin (2 - 1))
      simp only [Algebra.algebraMap_eq_smul_one] at hT ⊢
      calc (p.1 • (1 : HeckeAlgebraB R a b 2) + p.2 • T a b 0) * (p'.1 • 1 + p'.2 • T a b 0)
          = (p.1 * p'.1) • 1 + (p.1 * p'.2 + p.2 * p'.1) • T a b 0
            + (p.2 * p'.2) • (T a b 0 * T a b 0) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
            module
        _ = _ := by
            rw [hT]
            module
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun p' hp' => ?_⟩
  let φ : HeckeAlgebraB R a b 2 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
    lift a b (fun _ => !![0, b; 1, a]) (fun _ => companion_sq a b)
      (fun i j h => absurd h (by omega)) (fun i j h => absurd h (by omega))
  have hφ : ∀ r s : R, φ (algebraMap R (HeckeAlgebraB R a b 2) r + s • T a b 0) =
      !![r, s * b; s, r + s * a] := by
    intro r s
    rw [map_add, map_smul, AlgHom.commutes, lift_T]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  have h := congrArg φ (hp.symm.trans hp')
  rw [hφ, hφ] at h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  simp at h0 h1
  exact Prod.ext h0.symm h1.symm

/-- On two strands the generator is not a scalar, over a nonzero ring. -/
theorem generator_ne_scalar [Nontrivial R] (r : R) :
    T a b (0 : Fin (2 - 1)) ≠ algebraMap R (HeckeAlgebraB R a b 2) r := by
  intro h
  obtain ⟨p, -, hp⟩ := existsUnique_two_strands a b (T a b (0 : Fin (2 - 1)))
  have h1 : ((0 : R), (1 : R)) = p := hp (0, 1) (by simp)
  have h2 : (r, (0 : R)) = p := hp (r, 0) (by simpa using h)
  have := congrArg Prod.snd (h1.trans h2.symm)
  exact one_ne_zero this

/-- On three strands the two generators do not commute (here for the integers, `a = 0` and
`b = 1`), as the reflection representation of the symmetric group on three letters shows. -/
theorem not_comm_three_strands :
    T (0 : ℤ) 1 (0 : Fin (3 - 1)) * T 0 1 1 ≠ T 0 1 1 * T 0 1 0 := by
  let M : Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => if i = 0 then !![-1, 1; 0, 1] else !![1, 0; 1, -1]
  have hq : ∀ i, M i * M i = (0 : ℤ) • M i + algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) 1 := by
    decide
  have hb : ∀ i j : Fin (3 - 1), j.val = Nat.succ i.val → M i * M j * M i = M j * M i * M j := by
    decide
  have hc : ∀ i j : Fin (3 - 1), i.val + 2 ≤ j.val → M i * M j = M j * M i := by
    decide
  intro h
  have h' := congrArg (lift 0 1 M hq hb hc) h
  rw [map_mul, map_mul, lift_T, lift_T] at h'
  revert h'
  decide

/-- The Burau matrices of the two generators of the braid group on three strands, with the sign
changed, satisfy the relations of the Hecke algebra with `a = t - 1`, `b = t`: the Burau
representation gives a representation of this Hecke algebra. -/
theorem exists_burau_three_strands (t : R) :
    ∃ φ : HeckeAlgebraB R (t - 1) t 3 →ₐ[R] Matrix (Fin 3) (Fin 3) R,
      φ (T (t - 1) t 0) = -!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] ∧
        φ (T (t - 1) t 1) = -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] := by
  have hq0 : (-!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) R) *
      -!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] =
        (t - 1) • -!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] +
          algebraMap R (Matrix (Fin 3) (Fin 3) R) t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply]
  have hq1 : (-!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] : Matrix (Fin 3) (Fin 3) R) *
      -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] =
        (t - 1) • -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] +
          algebraMap R (Matrix (Fin 3) (Fin 3) R) t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.algebraMap_matrix_apply]
  have hbr : (-!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) R) *
      -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] * -!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] =
        -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] * -!![1 - t, t, 0; 1, 0, 0; 0, 0, 1] *
          -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  let M : Fin (3 - 1) → Matrix (Fin 3) (Fin 3) R :=
    ![-!![1 - t, t, 0; 1, 0, 0; 0, 0, 1], -!![1, 0, 0; 0, 1 - t, t; 0, 1, 0]]
  have hq : ∀ i, M i * M i = (t - 1) • M i + algebraMap R (Matrix (Fin 3) (Fin 3) R) t := by
    intro i
    fin_cases i
    · exact hq0
    · exact hq1
  have hb : ∀ i j : Fin (3 - 1), j.val = Nat.succ i.val → M i * M j * M i = M j * M i * M j := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd h (by decide)
    · exact hbr
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hc : ∀ i j : Fin (3 - 1), i.val + 2 ≤ j.val → M i * M j = M j * M i := by
    intro i j h
    have := j.2
    omega
  exact ⟨lift (t - 1) t M hq hb hc, lift_T (t - 1) t M hq hb hc 0, lift_T (t - 1) t M hq hb hc 1⟩

end SmallCases

section SymmetricGroup

variable {R : Type*} [CommRing R]

/-- For `a = 0` and `b = 1` the Hecke algebra on `n + 1` strands maps onto the group algebra of
the symmetric group on `n + 1` letters, each generator going to the transposition of two
neighbours. -/
theorem exists_surjective_to_perm (n : ℕ) :
    ∃ φ : HeckeAlgebraB R 0 1 (n + 1) →ₐ[R] MonoidAlgebra R (Perm (Fin (n + 1))),
      (∀ i : Fin n, φ (T 0 1 (n := n + 1) i) = MonoidAlgebra.of R _ (swap i.castSucc i.succ)) ∧
        Function.Surjective φ := by
  let s : Fin (n + 1 - 1) → Perm (Fin (n + 1)) := fun i =>
    swap (Fin.castSucc (n := n) i) (Fin.succ (n := n) i)
  have hq : ∀ i : Fin (n + 1 - 1),
      MonoidAlgebra.of R _ (s i) * MonoidAlgebra.of R _ (s i) =
        (0 : R) • MonoidAlgebra.of R _ (s i) +
          algebraMap R (MonoidAlgebra R (Perm (Fin (n + 1)))) 1 := by
    intro i
    rw [← map_mul, swap_mul_self, zero_smul, zero_add, map_one, map_one]
  have hb : ∀ i j : Fin (n + 1 - 1), j.val = Nat.succ i.val →
      MonoidAlgebra.of R _ (s i) * MonoidAlgebra.of R _ (s j) * MonoidAlgebra.of R _ (s i) =
        MonoidAlgebra.of R _ (s j) * MonoidAlgebra.of R _ (s i) * MonoidAlgebra.of R _ (s j) := by
    intro i j h
    have h1 : Fin.succ (n := n) i = Fin.castSucc (n := n) j := Fin.ext (by simp [h])
    have hxy : Fin.castSucc (n := n) i ≠ Fin.succ (n := n) i := by
      intro h'
      have := congrArg Fin.val h'
      simp at this
    have hxz : Fin.castSucc (n := n) i ≠ Fin.succ (n := n) j := by
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega
    have hyz : Fin.succ (n := n) i ≠ Fin.succ (n := n) j := by
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    change swap (Fin.castSucc (n := n) i) (Fin.succ (n := n) i) *
        swap (Fin.castSucc (n := n) j) (Fin.succ (n := n) j) *
        swap (Fin.castSucc (n := n) i) (Fin.succ (n := n) i) =
      swap (Fin.castSucc (n := n) j) (Fin.succ (n := n) j) *
        swap (Fin.castSucc (n := n) i) (Fin.succ (n := n) i) *
        swap (Fin.castSucc (n := n) j) (Fin.succ (n := n) j)
    have hbraid : ∀ {x y z : Fin (n + 1)}, x ≠ y → x ≠ z → y ≠ z →
        swap x y * swap y z * swap x y = swap y z * swap x y * swap y z := by
      intro x y z hxy hxz hyz
      rw [swap_mul_swap_mul_swap hxy hxz, swap_comm x y, swap_comm y z,
        swap_mul_swap_mul_swap hyz.symm hxz.symm, swap_comm]
    rw [← h1]
    exact hbraid hxy hxz hyz
  have hc : ∀ i j : Fin (n + 1 - 1), i.val + 2 ≤ j.val →
      MonoidAlgebra.of R _ (s i) * MonoidAlgebra.of R _ (s j) =
        MonoidAlgebra.of R _ (s j) * MonoidAlgebra.of R _ (s i) := by
    intro i j h
    rw [← map_mul, ← map_mul]
    congr 1
    apply Perm.Disjoint.commute
    apply Perm.disjoint_swap_swap
    simp [Fin.ext_iff]
    omega
  refine ⟨lift 0 1 _ hq hb hc, fun i => lift_T 0 1 _ hq hb hc i, ?_⟩
  have hgen : ∀ g : Perm (Fin (n + 1)), ∃ x : HeckeAlgebraB R 0 1 (n + 1),
      lift 0 1 _ hq hb hc x = MonoidAlgebra.of R _ g := by
    intro g
    have hg : g ∈ Submonoid.closure (Set.range s) := by
      have := Perm.mclosure_swap_castSucc_succ n
      rw [show Set.range s = Set.range fun i : Fin n => swap i.castSucc i.succ from rfl, this]
      exact Submonoid.mem_top g
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨T 0 1 i, lift_T 0 1 _ hq hb hc i⟩
    | one => exact ⟨1, by rw [map_one, map_one]⟩
    | mul g h _ _ hg hh =>
      obtain ⟨x, hx⟩ := hg
      obtain ⟨y, hy⟩ := hh
      exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of g => exact hgen g
  | add f g hf hg =>
    obtain ⟨x, rfl⟩ := hf
    obtain ⟨y, rfl⟩ := hg
    exact ⟨x + y, map_add _ x y⟩
  | smul r f hf =>
    obtain ⟨x, rfl⟩ := hf
    exact ⟨r • x, map_smul _ r x⟩

/-- For `a = 0` and `b = 1` the Hecke algebra on `n + 1` strands is isomorphic to the group
algebra of the symmetric group on `n + 1` letters, each generator corresponding to the
transposition of two neighbours. -/
theorem exists_algEquiv_perm (n : ℕ) :
    ∃ φ : HeckeAlgebraB R 0 1 (n + 1) ≃ₐ[R] MonoidAlgebra R (Perm (Fin (n + 1))),
      ∀ i : Fin n, φ (T 0 1 (n := n + 1) i) = MonoidAlgebra.of R _ (swap i.castSucc i.succ) := by
  obtain ⟨φ, hφ, hsurj⟩ := exists_surjective_to_perm (R := R) n
  have hfree : Module.Free R (HeckeAlgebraB R 0 1 (n + 1)) := free R 0 1 (n + 1)
  have hfin : Module.Finite R (HeckeAlgebraB R 0 1 (n + 1)) := finite R 0 1 (n + 1)
  have hfree' : Module.Free R (MonoidAlgebra R (Perm (Fin (n + 1)))) :=
    Module.Free.of_basis (MonoidAlgebra.basis (Perm (Fin (n + 1))) R)
  have hfin' : Module.Finite R (MonoidAlgebra R (Perm (Fin (n + 1)))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Perm (Fin (n + 1))) R)
  have hbij : Function.Bijective φ := by
    rcases subsingleton_or_nontrivial R with h | h
    · have := Module.subsingleton R (HeckeAlgebraB R 0 1 (n + 1))
      exact ⟨Function.injective_of_subsingleton _, hsurj⟩
    · refine OrzechProperty.bijective_of_surjective_of_finrank_le φ.toLinearMap hsurj ?_
      rw [finrank_eq_factorial,
        Module.finrank_eq_card_basis (MonoidAlgebra.basis (Perm (Fin (n + 1))) R),
        Fintype.card_perm, Fintype.card_fin]
  exact ⟨AlgEquiv.ofBijective φ hbij, hφ⟩

end SymmetricGroup

section BraidGroupAlgebra

variable {K : Type*} [Field K]

/-- The Hecke algebra over a field is the group algebra of the braid group modulo the skein
relation `t σ_i - t⁻¹ σ_i⁻¹ = x`: when `c ≠ 0`, `a t = c x` and `b t² = c²`, there is an
isomorphism onto that quotient sending the generator `T i` to `c σ_i`. -/
theorem exists_algEquiv_skeinAlgebra (t x : K) (ht : t ≠ 0) (c : K) (hc : c ≠ 0) (a b : K)
    (ha : a * t = c * x) (hb : b * (t * t) = c * c) (n : ℕ) :
    ∃ φ : HeckeAlgebraB K a b n ≃ₐ[K] Homfly.SkeinAlgebra K t x n,
      ∀ i, φ (T a b i) = c • Homfly.SkeinAlgebra.ofBraid t x (Braid.BraidGroup.σ i) :=
  ⟨Homfly.SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb n,
    fun i => Homfly.SkeinAlgebra.heckeEquiv_T t x ht c hc a b ha hb i⟩

/-- In the one-parameter normalisation: for nonzero `u` and `v`, the Hecke algebra with relation
`T ^ 2 = (v ^ 2 - 1) T + v ^ 2` is the group algebra of the braid group modulo
`u σ_i - u⁻¹ σ_i⁻¹ = v - v⁻¹`, the generator `T i` corresponding to `u v σ_i`. -/
theorem exists_algEquiv_skeinAlgebra_one_parameter (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) (n : ℕ) :
    ∃ φ : HeckeAlgebraB K (v * v - 1) (v * v) n ≃ₐ[K] Homfly.SkeinAlgebra K u (v - v⁻¹) n,
      ∀ i, φ (T (v * v - 1) (v * v) i) =
        (u * v) • Homfly.SkeinAlgebra.ofBraid u (v - v⁻¹) (Braid.BraidGroup.σ i) := by
  refine exists_algEquiv_skeinAlgebra u (v - v⁻¹) hu (u * v) (mul_ne_zero hu hv) _ _ ?_ ?_ n
  · rw [mul_sub, mul_assoc u v v⁻¹, mul_inv_cancel₀ hv]
    ring
  · ring

/-- For invertible `b` the Hecke algebra over a field is the group algebra of the braid group
modulo `σ_i ^ 2 = a σ_i + b`, the generator `T i` corresponding to the class of `σ_i`. -/
theorem exists_algEquiv_braidQuotient (a b : K) (hb : b ≠ 0) (n : ℕ) :
    let r : MonoidAlgebra K (Braid.BraidGroup n) → MonoidAlgebra K (Braid.BraidGroup n) → Prop :=
      fun u v => ∃ i : Fin (n - 1),
        u = MonoidAlgebra.of K _ (Braid.BraidGroup.σ i) *
            MonoidAlgebra.of K _ (Braid.BraidGroup.σ i) ∧
        v = a • MonoidAlgebra.of K _ (Braid.BraidGroup.σ i) + algebraMap K _ b
    ∃ φ : HeckeAlgebraB K a b n ≃ₐ[K] RingQuot r,
      ∀ i, φ (T a b i) =
        RingQuot.mkAlgHom K r (MonoidAlgebra.of K _ (Braid.BraidGroup.σ i)) := by
  intro r
  have h2 : ∀ i : Fin (n - 1),
      ((1 : K) • Homfly.braidClass r (Braid.BraidGroup.σ i)) *
          ((1 : K) • Homfly.braidClass r (Braid.BraidGroup.σ i)) =
        a • ((1 : K) • Homfly.braidClass r (Braid.BraidGroup.σ i)) +
          algebraMap K (RingQuot r) b := by
    intro i
    have h := RingQuot.mkAlgHom_rel (S := K) (s := r) ⟨i, rfl, rfl⟩
    simp only [map_mul, map_add, map_smul, AlgHom.commutes] at h
    simp only [one_smul]
    exact h
  have h1 : ∀ u v, r u v → Homfly.heckeBraidAlgHom a b hb 1 one_ne_zero u =
      Homfly.heckeBraidAlgHom a b hb 1 one_ne_zero v := by
    rintro u v ⟨i, rfl, rfl⟩
    simp only [map_mul, map_add, map_smul, AlgHom.commutes, Homfly.heckeBraidAlgHom_of,
      Homfly.heckeBraidHom_σ, inv_one, one_smul]
    exact T_mul_self a b i
  exact ⟨Homfly.heckeEquivQuot a b hb 1 one_ne_zero r h1 h2, fun i => by
    rw [Homfly.heckeEquivQuot_T, one_smul]
    rfl⟩

/-- At `a = v⁻¹ (s - s⁻¹)` and `b = v⁻²`, where `v = e^{2πi/(2N(K+N))}` is the root `q^{1/2N}`
and `s = e^{2πi/(2(K+N))}` the root `q^{1/2}` of `q = e^{2πi/(K+N)}`, the Hecke algebra is the
complex group algebra of the braid group modulo `v σ_i - v⁻¹ σ_i⁻¹ = s - s⁻¹`, the generator
`T i` corresponding to the class of `σ_i`. -/
theorem exists_algEquiv_levelBraidQuotient (N L n : ℕ) :
    let v : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * N * (L + N)))
    let s : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 * (L + N)))
    ∃ φ : HeckeAlgebraB ℂ (v⁻¹ * (s - s⁻¹)) (v⁻¹ ^ 2) n ≃ₐ[ℂ] Hecke.LevelBraidQuotient N L n,
      ∀ i, φ (T _ _ i) = Hecke.LevelBraidQuotient.ofBraid N L (Braid.BraidGroup.σ i) := by
  intro v s
  have hv : v ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨φ, hφ⟩ := exists_algEquiv_skeinAlgebra v (s - s⁻¹) hv 1 one_ne_zero
    (v⁻¹ * (s - s⁻¹)) (v⁻¹ ^ 2) (by field_simp) (by field_simp) n
  exact ⟨φ, fun i => (hφ i).trans (one_smul ℂ _)⟩

end BraidGroupAlgebra

section Normalisations

/-- The two-parameter family covers every normalisation of the quadratic relation by rescaling
the generators: for a unit `c` the Hecke algebra with parameters `a`, `b` is isomorphic to the
one with parameters `c a`, `c² b`, the generator `T i` corresponding to `c⁻¹ T i`. -/
theorem exists_algEquiv_rescale {R : Type*} [CommRing R] (c : Rˣ) (a b : R) (n : ℕ) :
    ∃ φ : HeckeAlgebraB R a b n ≃ₐ[R] HeckeAlgebraB R (c * a) (c ^ 2 * b) n,
      ∀ i, φ (T a b i) = (↑c⁻¹ : R) • T (c * a) (c ^ 2 * b) i :=
  ⟨rescale n c a b, fun i => rescaleHom_T n c a b i⟩

/-- The presentations with quadratic relations `ρ ^ 2 = z ρ + 1` and `τ ^ 2 = (q - 1) τ + q` are
isomorphic when `z = s - s⁻¹` and `q = s ^ 2`, the generator `ρ_i` corresponding to
`s⁻¹ τ_i`. -/
theorem exists_algEquiv_one_parameter {K : Type*} [Field K] (s : K) (hs : s ≠ 0) (n : ℕ) :
    ∃ φ : HeckeAlgebraB K (s - s⁻¹) 1 n ≃ₐ[K] HeckeAlgebraB K (s ^ 2 - 1) (s ^ 2) n,
      ∀ i, φ (T (s - s⁻¹) 1 i) = s⁻¹ • T (s ^ 2 - 1) (s ^ 2) i := by
  have h := exists_algEquiv_rescale (Units.mk0 s hs) (s - s⁻¹) 1 n
  have h1 : s * (s - s⁻¹) = s ^ 2 - 1 := by
    rw [mul_sub, mul_inv_cancel₀ hs, pow_two]
  rw [Units.val_mk0, h1, mul_one] at h
  exact h

/-- The general quadratic relation is the one-parameter relation up to rescaling: if
`x ^ 2 = a x + b` has an invertible root `r`, then for `t = 1 - a / r` there is an isomorphism
with `H_n(t)` that sends each `T i` to `-r` times its generator, so that the root `r` becomes the
eigenvalue `-1`. -/
theorem exists_algEquiv_one_parameter_of_root {R : Type*} [CommRing R] (a b : R) (r : Rˣ)
    (hr : (r : R) * r = a * r + b) (n : ℕ) :
    let t : R := 1 - (↑r⁻¹ : R) * a
    ∃ φ : HeckeAlgebraB R a b n ≃ₐ[R] HeckeAlgebraB R (t - 1) t n,
      ∀ i, φ (T a b i) = (-(r : R)) • T (t - 1) t i := by
  intro t
  have h := exists_algEquiv_rescale (-r⁻¹) a b n
  have h1 : (↑(-r⁻¹) : R) * a = t - 1 := by
    simp only [t, Units.val_neg]
    ring
  have h2 : (↑(-r⁻¹) : R) ^ 2 * b = t := by
    simp only [t, Units.val_neg]
    linear_combination (-(↑r⁻¹ : R) ^ 2) * hr
      + ((r : R) * ↑r⁻¹ + 1 - (↑r⁻¹ : R) * a) * r.inv_mul
  rw [h1, h2, inv_neg, inv_inv, Units.val_neg] at h
  exact h

end Normalisations

section IdempotentGenerators

variable {k : Type*} [Field k]

/-- For `1 + q ≠ 0` the elements `e_i = (q - T i) / (1 + q)` of the Hecke algebra with `a = q - 1`
and `b = q` are idempotents. -/
theorem idem_mul_self (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    (idem q i : HeckeAlgebraB k (q - 1) q n) * idem q i = idem q i :=
  Quadratic.idemOf_mul_self hq (T_mul_self (q - 1) q i)

/-- The idempotents of generators at distance at least two commute. -/
theorem idem_far_comm (q : k) {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (idem q i : HeckeAlgebraB k (q - 1) q n) * idem q j = idem q j * idem q i :=
  Quadratic.idemOf_comm (T_comm (q - 1) q i j h)

/-- The idempotents of neighbouring generators satisfy
`e_i e_j e_i - q / (1 + q)² e_i = e_j e_i e_j - q / (1 + q)² e_j`. -/
theorem idem_braid (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i j : Fin (n - 1))
    (h : j.val = i.val + 1) :
    (idem q i : HeckeAlgebraB k (q - 1) q n) * idem q j * idem q i -
        (q / (1 + q) ^ 2) • idem q i =
      idem q j * idem q i * idem q j - (q / (1 + q) ^ 2) • idem q j :=
  Quadratic.idemOf_braid hq (T_mul_self (q - 1) q i) (T_mul_self (q - 1) q j)
    (T_braid (q - 1) q i j h)

/-- For `1 + q ≠ 0` the idempotents `e_i` generate the Hecke algebra. -/
theorem adjoin_range_idem (q : k) (hq : 1 + q ≠ 0) (n : ℕ) :
    Algebra.adjoin k (Set.range (idem q : Fin (n - 1) → HeckeAlgebraB k (q - 1) q n)) = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_T (q - 1) q]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  rw [T_eq_sub_smul_idem q hq i]
  exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) q)
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) (1 + q))

/-- For a complex parameter `q ≠ -1` that is real or of modulus one, the complex Hecke algebra
has a star operation fixing every idempotent `e_i`: a conjugate-linear involution that reverses
products. -/
theorem exists_star_fixing_idem (q : ℂ) (hq : 1 + q ≠ 0)
    (hq' : (starRingEnd ℂ) q = q ∨ q * (starRingEnd ℂ) q = 1) (n : ℕ) :
    ∃ s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
      (∀ x y, s (x + y) = s x + s y) ∧ (∀ (c : ℂ) x, s (c • x) = (starRingEnd ℂ) c • s x) ∧
        (∀ x y, s (x * y) = s y * s x) ∧ (∀ x, s (s x) = x) ∧ ∀ i, s (idem q i) = idem q i :=
  ⟨starAnti q hq hq' n, starAnti_add hq hq', starAnti_smul hq hq', starAnti_mul hq hq',
    starAnti_starAnti hq hq', starAnti_idem hq hq'⟩

end IdempotentGenerators

section Rank

variable {R : Type*} [CommRing R] (a b : R)

/-- The Hecke algebra on `n` strands is a finitely generated free module over the ground
ring. -/
theorem free_and_finite (n : ℕ) :
    Module.Free R (HeckeAlgebraB R a b n) ∧ Module.Finite R (HeckeAlgebraB R a b n) :=
  ⟨free R a b n, finite R a b n⟩

/-- Over a nonzero ring the Hecke algebra on `n` strands has rank `n!`, whatever the
parameters. -/
theorem finrank_eq_factorial' [Nontrivial R] (n : ℕ) :
    Module.finrank R (HeckeAlgebraB R a b n) = n.factorial :=
  finrank_eq_factorial R a b n

/-- Over a nonzero ring the Hecke algebra on three strands has rank six. -/
theorem finrank_three_strands [Nontrivial R] : Module.finrank R (HeckeAlgebraB R a b 3) = 6 :=
  finrank_eq_factorial R a b 3

/-- The spanning set of reduced words: the products `w_0 * w_1 * ⋯ * w_(n-2)`, where `w_i` is the
descending word `T i * T (i - 1) * ⋯` with `c i ≤ i + 1` letters (so `w_i = 1` when `c i = 0`),
span the Hecke algebra on `n` strands. -/
theorem span_reduced_words (n : ℕ) :
    Submodule.span R (Set.range fun c : (i : Fin (n - 1)) → Fin (i.val + 2) =>
      ((List.finRange (n - 1)).map fun i => ((List.range (c i).val).map fun j =>
        T a b (⟨i.val - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin (n - 1))).prod).prod) =
      ⊤ :=
  span_range_descending_words a b n

/-- There are `n!` such products of descending words. -/
theorem card_reduced_words (n : ℕ) :
    Fintype.card ((i : Fin (n - 1)) → Fin (i.val + 2)) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 2) (n - 1)]
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel]
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1), mul_comm]

/-- Over a nonzero ring the `n!` products of descending words form a basis of the Hecke algebra
on `n` strands. -/
theorem exists_basis_reduced_words [Nontrivial R] (n : ℕ) :
    ∃ B : Module.Basis ((i : Fin (n - 1)) → Fin (i.val + 2)) R (HeckeAlgebraB R a b n),
      ∀ c, B c = ((List.finRange (n - 1)).map fun i => ((List.range (c i).val).map fun j =>
        T a b (⟨i.val - j, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin (n - 1))).prod).prod := by
  have := finite R a b n
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ (span_reduced_words a b n).ge
    ((card_reduced_words n).trans (finrank_eq_factorial R a b n).symm), fun c => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

/-- On three strands the six products are `1`, `T 0`, `T 1`, `T 1 * T 0`, `T 0 * T 1` and
`T 0 * T 1 * T 0`: they span the algebra. -/
theorem span_three_strands :
    Submodule.span R ({1, T a b (0 : Fin 2), T a b 1, T a b 1 * T a b 0, T a b 0 * T a b 1,
      T a b 0 * T a b 1 * T a b 0} : Set (HeckeAlgebraB R a b 3)) = ⊤ := by
  rw [eq_top_iff, ← span_reduced_words a b 3]
  refine Submodule.span_mono ?_
  rintro _ ⟨c, rfl⟩
  have h0 : (c 0).val = 0 ∨ (c 0).val = 1 := by
    have h : (c 0).val < 0 + 2 := (c 0).2
    omega
  have h1 : (c 1).val = 0 ∨ (c 1).val = 1 ∨ (c 1).val = 2 := by
    have h : (c 1).val < 1 + 2 := (c 1).2
    omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    simp [List.finRange_succ, List.range_succ, h0, h1, mul_assoc]

end Rank

end HeckeAlgebraB.AlgebraSanity

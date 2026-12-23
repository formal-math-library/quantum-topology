/-
Domains of polynomial growth are Ore domains.
-/
import Canon.RingTheory.OreDomain
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Ore domains

* `Checks.OreDomains.isOreDomain_of_polynomialGrowth`: a domain with a filtration by subspaces
  whose dimensions are bounded by a polynomial is an Ore domain.
-/

open Filter Module Polynomial

namespace Checks.OreDomains

/-- A domain that is the union of an increasing sequence of finite-dimensional subspaces, with
products in the sum of the degrees and dimensions bounded by a polynomial, is an Ore domain. -/
theorem isOreDomain_of_polynomialGrowth {k R : Type*} [Field k] [Ring R] [IsDomain R] [Algebra k R]
    (V : ℕ → Submodule k R) (hmono : Monotone V) (hfin : ∀ n, Module.Finite k (V n))
    (hone : 1 ∈ V 0) (hmul : ∀ i j, ∀ x ∈ V i, ∀ y ∈ V j, x * y ∈ V (i + j))
    (hunion : ∀ x, ∃ n, x ∈ V n) (P : ℝ[X]) (hP : ∀ n, (finrank k (V n) : ℝ) ≤ P.eval (n : ℝ)) :
    IsOreDomain R := by
  refine ⟨inferInstance, fun a b ha hb => ?_⟩
  by_contra! hno
  obtain ⟨i₁, hi₁⟩ := hunion a
  obtain ⟨i₂, hi₂⟩ := hunion b
  obtain ⟨i, hai, hbi⟩ : ∃ i, a ∈ V i ∧ b ∈ V i :=
    ⟨max i₁ i₂, hmono (le_max_left _ _) hi₁, hmono (le_max_right _ _) hi₂⟩
  -- the subspaces `a V n` and `b V n` are disjoint
  have hdouble : ∀ n, 2 * finrank k (V n) ≤ finrank k (V (i + n)) := fun n => by
    let f : (V n × V n) →ₗ[k] V (i + n) :=
      { toFun := fun x => ⟨a * x.1 + b * x.2,
          add_mem (hmul i n a hai _ x.1.2) (hmul i n b hbi _ x.2.2)⟩
        map_add' := fun x y => Subtype.ext (by simp [mul_add]; abel)
        map_smul' := fun c x => Subtype.ext (by simp [smul_add]) }
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
      have h1 : a * (x.1 : R) + b * (x.2 : R) = 0 := congrArg Subtype.val hx
      have h2 : a * (x.1 : R) = b * (-(x.2 : R)) := by
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_left h1
      have h3 := hno _ _ h2
      rw [h3, zero_add] at h1
      exact Prod.ext (Subtype.ext ((mul_eq_zero.1 h3).resolve_left ha))
        (Subtype.ext ((mul_eq_zero.1 h1).resolve_left hb))
    have := LinearMap.finrank_le_finrank_of_injective hf
    rwa [finrank_prod, ← two_mul] at this
  have hpow : ∀ m : ℕ, 2 ^ m ≤ finrank k (V (m * i)) := fun m => by
    induction m with
    | zero =>
      rw [pow_zero, zero_mul]
      exact finrank_pos_iff_exists_ne_zero.2
        ⟨⟨1, hone⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
    | succ m ih =>
      rw [pow_succ', show (m + 1) * i = i + m * i by ring]
      exact (Nat.mul_le_mul_left 2 ih).trans (hdouble _)
  -- a polynomial grows more slowly than the powers of two
  set Q : ℝ[X] := P.comp (C (i : ℝ) * X)
  have hQ : ∀ m : ℕ, (2 : ℝ) ^ m ≤ Q.eval (m : ℝ) := fun m => by
    have h1 : ((2 ^ m : ℕ) : ℝ) ≤ finrank k (V (m * i)) := by exact_mod_cast hpow m
    have h2 := h1.trans (hP (m * i))
    simpa [Q, mul_comm] using h2
  have hO : (fun m : ℕ => Q.eval (m : ℝ)) =o[atTop] fun m : ℕ => (2 : ℝ) ^ m := by
    have h1 : (fun x : ℝ => Q.eval x) =O[atTop] fun x : ℝ => (X ^ Q.natDegree : ℝ[X]).eval x :=
      Q.isBigO_atTop_of_degree_le _ (by rw [degree_X_pow]; exact degree_le_natDegree)
    have h2 := h1.comp_tendsto tendsto_natCast_atTop_atTop
    refine h2.trans_isLittleO ?_
    simpa [Function.comp_def] using
      isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) Q.natDegree (one_lt_two (α := ℝ))
  obtain ⟨m, hm⟩ := (hO.bound (half_pos one_pos)).exists
  have h3 := hQ m
  have h4 : (0 : ℝ) < 2 ^ m := by positivity
  rw [Real.norm_of_nonneg (h4.le.trans h3), Real.norm_of_nonneg h4.le] at hm
  linarith

end Checks.OreDomains

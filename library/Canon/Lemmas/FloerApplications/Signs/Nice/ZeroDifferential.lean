/-
The rank over the integers of the nice model leaves no differential on as many generators.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelRank
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Zero differential over the integers next to a nice model

Let a differential on the generators of the nice model reduce to its matrix and let the cycles
modulo two of the core lift to cycles.  With the boundaries of two generators at each position of
the thin pairs these are independent modulo two, so the cycles have rank at least `6 * 2 ^ n` and
the homology rank at least `2 ^ (n + 2)`.  A complex on no more generators with the same group
therefore has zero differential, and its top generator is a cycle.

## Main results

* `FarFloer.Signs.linearIndependent_of_cast`: independence modulo two gives independence.
* `FarFloer.Signs.eq_zero_of_niceGroup`: zero differential next to a nice model.
-/

open Finsupp FloerAnalysis.NiceModel

namespace FarFloer.Signs

/-- Integral vectors that are independent modulo two are independent. -/
theorem linearIndependent_of_cast {P X : Type*} [Fintype P] {v : P → (X →₀ ℤ)}
    (h : LinearIndependent (ZMod 2) fun p (x : X) => ((v p x : ℤ) : ZMod 2)) :
    LinearIndependent ℤ v := by
  classical
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc p
  by_contra hp
  obtain ⟨g, hg, hg1⟩ := Finset.univ.extract_gcd c ⟨p, Finset.mem_univ p⟩
  have hne : Finset.univ.gcd c ≠ 0 := fun h0 =>
    hp (Finset.gcd_eq_zero_iff.1 h0 p (Finset.mem_univ p))
  have hsum : ∑ q, g q • v q = 0 := by
    have e : Finset.univ.gcd c • ∑ q, g q • v q = 0 := by
      rw [Finset.smul_sum, ← hc]
      exact Finset.sum_congr rfl fun q hq => by rw [smul_smul, ← hg q hq]
    exact (smul_eq_zero.1 e).resolve_left hne
  have heven : ∀ q, (2 : ℤ) ∣ g q := fun q => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (h (fun q => (g q : ZMod 2)) ?_ q)
    funext x
    simpa [Finset.sum_apply] using congrArg (fun w : X →₀ ℤ => ((w x : ℤ) : ZMod 2)) hsum
  have := Finset.dvd_gcd fun q (_ : q ∈ Finset.univ) => heven q
  rw [hg1] at this
  norm_num at this

/-- The boundaries of the two top rows of the core are independent modulo two. -/
theorem matrix_top : matrix (genPF true true) (genQE true true) = 1 ∧
    matrix (genPF true false) (genQE true true) = 0 ∧
    matrix (genPF true true) (genPF false false) = 0 ∧
    matrix (genPF true false) (genPF false false) = 1 := by
  simp only [ncard_indexOne]
  decide +kernel

variable {ι : Type*} [Fintype ι]
  {D : (Gen × (ι → Bool) →₀ ℤ) →ₗ[ℤ] (Gen × (ι → Bool) →₀ ℤ)}
  (hmat : ∀ x y, (D (single x 1) y : ZMod 2) = if x.2 = y.2 then matrix x.1 y.1 else 0)
  (hcycle : ∀ (r : ι → Bool) (i : Fin 4), ∃ co : Gen → ℤ,
    (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
      D (∑ g, single (g, r) (co g)) = 0)
  (hsq : D ∘ₗ D = 0)
include hmat hcycle hsq

/-- The cycles of the model have rank at least `6 * 2 ^ n`. -/
theorem le_finrank_ker : 6 * 2 ^ Fintype.card ι ≤ Module.finrank ℤ (LinearMap.ker D) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hcyc, hdual, hpair⟩ := cycle_dual_spec
  choose co hco hzero using hcycle
  let top : Bool → Gen := fun b => genPF true b
  let Z : Fin 4 × (ι → Bool) ⊕ Bool × (ι → Bool) → (Gen × (ι → Bool) →₀ ℤ) :=
    Sum.elim (fun p => ∑ g, single (g, p.2) (co p.2 p.1 g)) fun q => D (single (top q.1, q.2) 1)
  have hker : ∀ p, Z p ∈ LinearMap.ker D := by
    rintro (p | q)
    · exact LinearMap.mem_ker.2 (hzero p.2 p.1)
    · exact LinearMap.mem_ker.2 (LinearMap.congr_fun hsq _)
  have hind : LinearIndependent ℤ Z := by
    refine linearIndependent_of_cast (Fintype.linearIndependent_iff.2 fun c hc => ?_)
    have hlift : ∀ a s e t, (Z (.inl (a, s)) (e, t) : ZMod 2) =
        if s = t then (if e ∈ cycleSupport a then 1 else 0) else 0 := by
      intro a s e t
      simp only [Z, Sum.elim_inl, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
      rcases eq_or_ne s t with rfl | hst
      · simp [hco, Finset.sum_ite_eq']
      · simp [hst]
    have hcoord : ∀ e t, (∑ a, c (.inl (a, t)) * if e ∈ cycleSupport a then 1 else 0) +
        ∑ b, c (.inr (b, t)) * matrix (top b) e = 0 := by
      intro e t
      have h := congrFun hc (e, t)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      simp only [hlift, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      simpa [Z, hmat, Finset.sum_ite_eq'] using h
    -- the functionals dual to the cycles kill the boundaries
    have hc₁ : ∀ a t, c (.inl (a, t)) = 0 := by
      intro a t
      have h := Finset.sum_eq_zero fun e (_ : e ∈ dualSupport a) => hcoord e t
      rw [Finset.sum_add_distrib, Finset.sum_comm,
        Finset.sum_comm (f := fun e b => c (.inr (b, t)) * matrix (top b) e)] at h
      simp only [← Finset.mul_sum, hdual, mul_zero, Finset.sum_const_zero, add_zero,
        Finset.sum_boole] at h
      have hi : ∀ i : Fin 4,
          (((dualSupport a).filter (· ∈ cycleSupport i)).card : ZMod 2) = if i = a then 1 else 0 :=
        fun i => by rw [Finset.filter_mem_eq_inter, Finset.inter_comm]; exact hpair i a
      simpa [hi] using h
    have hc₂ : ∀ t, c (.inr (true, t)) = 0 ∧ c (.inr (false, t)) = 0 := by
      intro t
      have h₁ := hcoord (genQE true true) t
      have h₂ := hcoord (genPF false false) t
      simp only [hc₁, zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_bool] at h₁ h₂
      have m₁ := matrix_top
      simp only [top] at h₁ h₂
      rw [m₁.1, m₁.2.1] at h₁
      rw [m₁.2.2.1, m₁.2.2.2] at h₂
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    rintro (⟨a, t⟩ | ⟨b, t⟩)
    · exact hc₁ a t
    · cases b
      exacts [(hc₂ t).2, (hc₂ t).1]
  have h := LinearIndependent.fintype_card_le_finrank
    (LinearIndependent.of_comp (v := fun p => (⟨Z p, hker p⟩ : LinearMap.ker D))
      (LinearMap.ker D).subtype (by exact hind))
  simpa [Fintype.card_sum, Fintype.card_prod, ← add_mul] using h

/-- **Zero differential over the integers next to a nice model.**  The differential of the model
reduces to its matrix, squares to zero and lifts its cycles; a complex on at most `2 ^ (n + 2)`
generators with the same homology has none. -/
theorem eq_zero_of_niceGroup {G : Type*} [Fintype G]
    (hcard : Fintype.card G ≤ 2 ^ (Fintype.card ι + 2)) {d : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)}
    (e : (LinearMap.ker D ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) ≃+
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))) : d = 0 := by
  classical
  have hk := le_finrank_ker hmat hcycle hsq
  have hD := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
  rw [(LinearMap.quotKerEquivRange D).finrank_eq, Module.finrank_finsupp_self] at hD
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun] at hD
  have hH := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range D).submoduleOf (LinearMap.ker D))
  rw [(Submodule.submoduleOfEquivOfLe (LinearMap.range_le_ker_iff.2 hsq)).finrank_eq,
    e.toIntLinearEquiv.finrank_eq] at hH
  have hq := Submodule.finrank_quotient_le ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  have hd := Submodule.finrank_quotient_add_finrank (LinearMap.ker d)
  rw [(LinearMap.quotKerEquivRange d).finrank_eq, Module.finrank_finsupp_self] at hd
  have hr : Module.finrank ℤ (LinearMap.range d) = 0 := by
    have : (2 : ℕ) ^ (Fintype.card ι + 2) = 4 * 2 ^ Fintype.card ι := by ring
    omega
  exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 hr)

end FarFloer.Signs

/-
Homotopies of loops given piece by piece.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.UnitInterval

/-!
# Maps of the circle from pieces

A homotopy on each of equally many intervals of the circle, agreeing at the common ends, is a
homotopy of maps of the circle.

## Main results

* `SpineCalculus.exists_circlePieces`: the map on the cylinder.
-/

noncomputable section

open Topology
open scoped unitInterval

namespace SpineCalculus

variable {X : Type*} [TopologicalSpace X] {N : ℕ}

/-- **Gluing along the circle**: pieces that agree at the ends of the intervals make one map of
the cylinder. -/
theorem exists_circlePieces (G : Fin (N + 1) → C(I × I, X))
    (hG : ∀ k τ, G k (1, τ) = G (k + 1) (0, τ)) :
    ∃ H : C(I × Circle, X), ∀ (k : Fin (N + 1)) (s τ : I),
      H (τ, Circle.exp (2 * Real.pi * (((k : ℕ) + (s : ℝ)) / (N + 1)))) = G k (s, τ) := by
  let q : (Fin (N + 1) × I) × I → I × Circle := fun w =>
    (w.2, Circle.exp (2 * Real.pi * (((w.1.1 : ℕ) + (w.1.2 : ℝ)) / (N + 1))))
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hqc : Continuous q := by
    refine continuous_snd.prodMk (Circle.exp.continuous.comp ?_)
    refine continuous_const.mul ((Continuous.add ?_ (by fun_prop)).div_const _)
    exact (continuous_of_discreteTopology (f := fun i : Fin (N + 1) => ((i : ℕ) : ℝ))).comp
      (continuous_fst.comp continuous_fst)
  have hsurj : Function.Surjective q := by
    rintro ⟨τ, θ⟩
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = θ := ⟨_, Circle.exp_arg θ⟩
    set r := Int.fract (a / (2 * Real.pi))
    have hr0 : 0 ≤ r * (N + 1) := mul_nonneg (Int.fract_nonneg _) hN.le
    have hr1 : r * (N + 1) < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_lt_of_lt_one_left hN (Int.fract_lt_one _)
    refine ⟨((⟨⌊r * (N + 1)⌋₊, (Nat.floor_lt hr0).2 hr1⟩,
      ⟨r * (N + 1) - ⌊r * (N + 1)⌋₊, sub_nonneg.2 (Nat.floor_le hr0),
        by linarith [Nat.lt_floor_add_one (r * ((N : ℝ) + 1))]⟩), τ), Prod.ext rfl ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊a / (2 * Real.pi)⌋, ?_⟩
    simp only [add_sub_cancel, r, Int.fract]
    push_cast
    field_simp
    ring
  have hstep : ∀ (k k' : Fin (N + 1)) (s s' τ : I), k ≤ k' →
      ((k : ℕ) : ℝ) + (s : ℝ) = ((k' : ℕ) : ℝ) + (s' : ℝ) → G k (s, τ) = G k' (s', τ) := by
    intro k k' s s' τ hle e
    rcases hle.eq_or_lt with rfl | hlt
    · rw [Subtype.ext (add_left_cancel e)]
    · have h : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hs : (s : ℝ) = 1 := by linarith [s'.2.1, s.2.2]
      have hs' : (s' : ℝ) = 0 := by linarith [s'.2.1, s.2.2]
      have hk : k' = k + 1 := Fin.ext (by
        rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))]
        exact_mod_cast (show ((k' : ℕ) : ℝ) = ((k : ℕ) : ℝ) + 1 by linarith))
      rw [hk, show s = 1 from Subtype.ext hs, show s' = 0 from Subtype.ext hs', hG]
  have heq : ∀ (k k' : Fin (N + 1)) (s s' τ : I),
      ((k : ℕ) : ℝ) + (s : ℝ) = ((k' : ℕ) : ℝ) + (s' : ℝ) → G k (s, τ) = G k' (s', τ) :=
    fun k k' s s' τ e => (le_total k k').elim (fun h => hstep k k' s s' τ h e)
      fun h => (hstep k' k s' s τ h e.symm).symm
  have hend : ∀ (k k' : Fin (N + 1)) (s s' τ : I),
      ((k : ℕ) : ℝ) + (s : ℝ) = ((k' : ℕ) : ℝ) + (s' : ℝ) + (N + 1) →
        G k (s, τ) = G k' (s', τ) := by
    intro k k' s s' τ e
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    have hk' : (0 : ℝ) ≤ ((k' : ℕ) : ℝ) := Nat.cast_nonneg _
    have := s.2.2
    have := s'.2.1
    have hs : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith)
    have hs' : s' = 0 := Subtype.ext (show (s' : ℝ) = 0 by linarith)
    have hkl : k = Fin.last N := Fin.ext (show (k : ℕ) = N by
      exact_mod_cast (show ((k : ℕ) : ℝ) = N by linarith))
    have hk0 : k' = 0 := Fin.ext (show (k' : ℕ) = 0 by
      exact_mod_cast (show ((k' : ℕ) : ℝ) = 0 by linarith))
    rw [hs, hs', hkl, hk0, hG, Fin.last_add_one]
  have hfactor : Function.FactorsThrough
      (fun w : (Fin (N + 1) × I) × I => G w.1.1 (w.1.2, w.2)) q := by
    rintro ⟨⟨k, s⟩, τ⟩ ⟨⟨k', s'⟩, τ'⟩ h
    obtain ⟨rfl, hexp⟩ := Prod.mk.inj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
    have e : ((k : ℕ) : ℝ) + (s : ℝ) = ((k' : ℕ) : ℝ) + (s' : ℝ) + m * (N + 1) := by
      field_simp at hm
      linear_combination hm
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    have hk' : ((k' : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 k'.2
    have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ ((k' : ℕ) : ℝ) := Nat.cast_nonneg _
    have := s.2.1
    have := s.2.2
    have := s'.2.1
    have := s'.2.2
    have hm1 : -1 ≤ m := by
      by_contra hc
      have : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      nlinarith
    have hm2 : m ≤ 1 := by
      by_contra hc
      have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith
    interval_cases m
    · exact (hend k' k s' s τ (by push_cast at e; linarith)).symm
    · exact heq k k' s s' τ (by push_cast at e; linarith)
    · exact hend k k' s s' τ (by push_cast at e; linarith)
  have hcont : Continuous fun w : (Fin (N + 1) × I) × I => G w.1.1 (w.1.2, w.2) := by
    refine Continuous.comp (g := fun p : Fin (N + 1) × (I × I) => G p.1 p.2) ?_ (by fun_prop :
      Continuous fun w : (Fin (N + 1) × I) × I => (w.1.1, (w.1.2, w.2)))
    exact continuous_prod_of_discrete_left.2 fun k => (G k).continuous
  have hquot : IsQuotientMap (⟨q, hqc⟩ : C(_, _)) :=
    hqc.isClosedMap.isQuotientMap hqc hsurj
  exact ⟨hquot.lift ⟨_, hcont⟩ hfactor, fun k s τ =>
    DFunLike.congr_fun (hquot.lift_comp ⟨_, hcont⟩ hfactor) ((k, s), τ)⟩

end SpineCalculus

end

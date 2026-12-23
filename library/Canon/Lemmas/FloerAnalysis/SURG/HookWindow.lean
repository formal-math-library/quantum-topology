/-
The sum of the hook ranks over the window of a large slope.
-/
import Canon.Lemmas.Algebra.FinrankAdditive
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# The window of labels of a large slope

The labels of a surgery of slope `p` are the integers `s` with `-p/2 < s ≤ p/2`.  A family of
ranks that is one constant outside a bounded interval has, for large `p`, the same sum over the
window after a shift of the labels; so only relative Alexander gradings enter the large surgery
isomorphism, which holds once the dimensions agree.

## Main results

* `FloerAnalysis.Surgery.mem_slopeWindow`, `FloerAnalysis.Surgery.card_slopeWindow`.
* `FloerAnalysis.Surgery.sum_slopeWindow_shift`.
* `FloerAnalysis.Surgery.nonempty_linearEquiv_directSum_window`.
-/

open Module

open scoped DirectSum

namespace FloerAnalysis.Surgery

/-- The integers `s` with `-p/2 < s ≤ p/2`. -/
def slopeWindow (p : ℤ) : Finset ℤ :=
  Finset.Icc (-((p - 1) / 2)) (p / 2)

/-- Membership in the window. -/
theorem mem_slopeWindow {p s : ℤ} : s ∈ slopeWindow p ↔ -p < 2 * s ∧ 2 * s ≤ p := by
  rw [slopeWindow, Finset.mem_Icc]
  omega

/-- The window of a positive slope has as many labels as the slope. -/
theorem card_slopeWindow {p : ℤ} (hp : 0 < p) : ((slopeWindow p).card : ℤ) = p := by
  rw [slopeWindow, Int.card_Icc_of_le _ _ (by omega)]
  omega

/-- A family that is `c` outside `[lo, hi]` has the same sum over the window after a shift by `k`
when the window contains the interval and its shift. -/
theorem sum_slopeWindow_shift {f : ℤ → ℕ} {c : ℕ} {lo hi p k : ℤ}
    (hout : ∀ s, s < lo ∨ hi < s → f s = c)
    (hp : 2 * |lo| + 2 * |hi| + 2 * |k| + 2 ≤ p) :
    ∑ s ∈ slopeWindow p, f (s + k) = ∑ s ∈ slopeWindow p, f s := by
  classical
  have e : ∑ s ∈ slopeWindow p, f (s + k) =
      ∑ s ∈ (slopeWindow p).map (addRightEmbedding k), f s := by
    rw [Finset.sum_map]
    rfl
  rw [e, ← Finset.sum_inter_add_sum_sdiff ((slopeWindow p).map (addRightEmbedding k))
    (slopeWindow p), ← Finset.sum_inter_add_sum_sdiff (slopeWindow p)
    ((slopeWindow p).map (addRightEmbedding k)), Finset.inter_comm]
  have hbig : ∀ s, lo ≤ s → s ≤ hi → s ∈ slopeWindow p ∧
      s ∈ (slopeWindow p).map (addRightEmbedding k) := fun s h1 h2 => by
    have := le_abs_self lo; have := neg_abs_le lo; have := le_abs_self hi; have := neg_abs_le hi
    have := le_abs_self k; have := neg_abs_le k
    refine ⟨mem_slopeWindow.2 (by omega), Finset.mem_map.2
      ⟨s - k, mem_slopeWindow.2 (by omega), sub_add_cancel s k⟩⟩
  have hc : ∀ (U V : Finset ℤ), (∀ s, lo ≤ s → s ≤ hi → s ∈ V) →
      ∑ s ∈ U \ V, f s = (U \ V).card * c := fun U V h => by
    rw [Finset.sum_congr rfl fun s hs => hout s ?_, Finset.sum_const, smul_eq_mul]
    by_contra h'
    push Not at h'
    exact (Finset.mem_sdiff.1 hs).2 (h s h'.1 h'.2)
  congr 1
  rw [hc _ _ fun s h1 h2 => (hbig s h1 h2).1, hc _ _ fun s h1 h2 => (hbig s h1 h2).2]
  congr 1
  exact Finset.card_sdiff_comm (Finset.card_map _)

/-- A space of dimension the sum over the window of the dimensions of a family is isomorphic to
the direct sum over the labels of the window. -/
theorem nonempty_linearEquiv_directSum_window {p : ℤ} (A : ModuleCat.{0} (ZMod 2))
    (V : ℤ → ModuleCat.{0} (ZMod 2)) [Module.Finite (ZMod 2) A]
    [∀ s, Module.Finite (ZMod 2) (V s)]
    (h : finrank (ZMod 2) A = ∑ s ∈ slopeWindow p, finrank (ZMod 2) (V s)) :
    Nonempty (A ≃ₗ[ZMod 2] ⨁ s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p}, V (s : ℤ)) := by
  let _ : Fintype {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p} :=
    Fintype.subtype (slopeWindow p) fun s => mem_slopeWindow
  have : Module.Finite (ZMod 2) (⨁ s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p}, V (s : ℤ)) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype (ZMod 2) _
      fun s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p} => V (s : ℤ)).symm
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [h, finrank_directSum_of_subsingleton _ Finset.univ fun s hs => absurd (Finset.mem_univ s) hs]
  exact Finset.sum_subtype (slopeWindow p) (fun s => mem_slopeWindow)
    fun s => finrank (ZMod 2) (V s)

end FloerAnalysis.Surgery

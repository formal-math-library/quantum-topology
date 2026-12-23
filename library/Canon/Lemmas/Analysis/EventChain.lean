/-
A relation between the two ends of an interval of parameters of a family, from the relation
inside the gaps between finitely many windows and across each window.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Basic

/-!
# Chains through the events of a family

A quantity attached to the members of a family over an interval `[a, b]` of parameters is
compared across the finitely many events of the family as follows. Around every event time `t`
there is a window `[t - ρ t, t + ρ t]`; the windows are pairwise disjoint. Between two parameters
that have no window between them the comparison is made by a deformation; across a window it is
made by an argument proper to the event. The comparisons are composed through the ends of the
windows.

## Main results

* `RibbonGraphB.rel_of_windows`: a relation `R` that is transitive through the parameters of a
  set `G` holds between `a` and `b` if it holds between any two parameters with no window
  between them and between the two ends of every window, the ends of the windows being in `G`.
-/

open Set

namespace RibbonGraphB

/-- **Chain through the events of a family.** Let `T` be a finite set of times in an interval
`[a, b]` with pairwise disjoint windows `[t - ρ t, t + ρ t]` in the interval, whose ends are in
a set `G` of parameters, and let `R` be a relation between parameters that is transitive through
the parameters of `G`. If `R` holds between the two ends of every window, and between any two
parameters `s ≤ s'` of the interval such that every window lies on the left of `s` or on the
right of `s'`, then `R a b`. -/
theorem rel_of_windows {a b : ℝ} {G : Set ℝ} {R : ℝ → ℝ → Prop} (T : Finset ℝ) (ρ : ℝ → ℝ)
    (htrans : ∀ x y z, y ∈ G → R x y → R y z → R x z) (hρ : ∀ t ∈ T, 0 ≤ ρ t)
    (hT : ∀ t ∈ T, a ≤ t - ρ t ∧ t + ρ t ≤ b)
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + ρ t ≤ t' - ρ t')
    (hG : ∀ t ∈ T, t - ρ t ∈ G ∧ t + ρ t ∈ G) (hwin : ∀ t ∈ T, R (t - ρ t) (t + ρ t))
    (hgap : ∀ s s', a ≤ s → s ≤ s' → s' ≤ b → (∀ t ∈ T, s' ≤ t - ρ t ∨ t + ρ t ≤ s) → R s s')
    (hab : a ≤ b) : R a b := by
  induction T using Finset.induction_on_min generalizing a with
  | empty => exact hgap a b le_rfl hab le_rfl fun t ht => absurd ht (Finset.notMem_empty t)
  | insert t₀ T hlt ih =>
    have h0 : t₀ ∈ insert t₀ T := Finset.mem_insert_self _ _
    have hsub : ∀ t ∈ T, t ∈ insert t₀ T := fun t ht => Finset.mem_insert_of_mem ht
    have hle : t₀ - ρ t₀ ≤ t₀ + ρ t₀ := by linarith [hρ t₀ h0]
    -- from `a` to the window of the first time
    have h1 : R a (t₀ - ρ t₀) := by
      refine hgap a _ le_rfl (hT t₀ h0).1 (hle.trans (hT t₀ h0).2) fun t ht => ?_
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact Or.inl le_rfl
      · exact Or.inl (hle.trans (hdisj t₀ h0 t ht (hlt t ht')))
    -- from the window of the first time to `b`
    have h2 : R (t₀ + ρ t₀) b := by
      refine ih (fun t ht => hρ t (hsub t ht))
        (fun t ht => ⟨hdisj t₀ h0 t (hsub t ht) (hlt t ht), (hT t (hsub t ht)).2⟩)
        (fun t ht t' ht' => hdisj t (hsub t ht) t' (hsub t' ht'))
        (fun t ht => hG t (hsub t ht)) (fun t ht => hwin t (hsub t ht))
        (fun s s' hs hss' hs' h => ?_) (hT t₀ h0).2
      refine hgap s s' (((hT t₀ h0).1.trans hle).trans hs) hss' hs' fun t ht => ?_
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact Or.inr hs
      · exact h t ht'
    exact htrans _ _ _ (hG t₀ h0).2 (htrans _ _ _ (hG t₀ h0).1 h1 (hwin t₀ h0)) h2

end RibbonGraphB

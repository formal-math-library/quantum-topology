/-
The summands of a connected sum of codes inherit alternation and directions.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.ConnectSum

/-!
# What the summands of a connected sum of codes inherit

A marking of the darts of a code by two values that changes across every arc but perhaps one, and
is balanced, changes across that arc as well.  Applied to the overcrossings and to the directions
of the two sides of a connected sum, this shows that the summands of an alternating sum are
alternating and that every direction of the sum comes from directions of the summands.

## Main results

* `Diagram.PD.apply_edge_eq_not`: the counting argument.
* `Diagram.PD.IsAlternating.of_connectSum`: the summands of an alternating connected sum are
  alternating.
* `Diagram.PD.exists_orientation_connectSum_eq`: a direction of a connected sum is the sum of
  directions of the summands.
-/

namespace Diagram

namespace PD

open Finset

variable {D D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- A marking that is turned into its opposite by a bijection of the darts, and changes across
every arc other than the arc through `a`, changes across that arc too. -/
theorem apply_edge_eq_not (f : D.Dart → Bool) (π : Equiv.Perm D.Dart)
    (hπ : ∀ d, f (π d) = !f d) (a : D.Dart)
    (h : ∀ d, d ≠ a → d ≠ D.edge a → f (D.edge d) = !f d) : ∀ d, f (D.edge d) = !f d := by
  -- the signs of the marking add up to zero
  let g : D.Dart → ℤ := fun d => if f d then 1 else -1
  have hzero : ∑ d, g d = 0 := by
    have h1 : ∑ d, g d = ∑ d, -g d := by
      conv_lhs => rw [← Equiv.sum_comp π]
      refine sum_congr rfl fun d _ => ?_
      simp only [g, hπ]
      cases f d <;> simp
    rw [sum_neg_distrib] at h1
    omega
  -- all arcs but one cancel, so the two ends of the last one do
  have hpair : ∑ d ∈ univ \ {a, D.edge a}, g d = 0 := by
    refine sum_involution (fun d _ => D.edge d) ?_ (fun d _ _ => D.edge_ne d) ?_
      (fun d _ => D.edge_edge d)
    · intro d hd
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hd
      simp only [g, h d hd.1 hd.2]
      cases f d <;> simp
    · intro d hd
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hd ⊢
      exact ⟨fun e => hd.2 (by rw [← e, D.edge_edge]), fun e => hd.1 (by rw [← D.edge_edge d, e, D.edge_edge])⟩
  rw [← sum_sdiff (subset_univ {a, D.edge a}), hpair, zero_add,
    sum_pair (D.edge_ne a).symm] at hzero
  have hkey : f (D.edge a) = !f a := by
    simp only [g] at hzero
    cases ha : f a <;> cases hb : f (D.edge a) <;> simp [ha, hb] at hzero ⊢
  intro d
  by_cases h1 : d = a
  · rw [h1]; exact hkey
  by_cases h2 : d = D.edge a
  · rw [h2, D.edge_edge, hkey, Bool.not_not]
  exact h d h1 h2

/-- **The summands of an alternating connected sum are alternating.** -/
theorem IsAlternating.of_connectSum (h : (D₁.connectSum a D₂ b).IsAlternating) :
    D₁.IsAlternating ∧ D₂.IsAlternating := by
  refine ⟨apply_edge_eq_not D₁.isOver D₁.rotPerm (fun d => D₁.isOver_rot d.1 d.2) a
    fun d h1 h2 => ?_,
    apply_edge_eq_not D₂.isOver D₂.rotPerm (fun d => D₂.isOver_rot d.1 d.2) b fun d h1 h2 => ?_⟩
  · have := h (sumInl a b d)
    rwa [connectSum_edge_sumInl_of_ne h1 h2, connectSum_isOver_sumInl,
      connectSum_isOver_sumInl] at this
  · have := h (sumInr a b d)
    rwa [connectSum_edge_sumInr_of_ne h1 h2, connectSum_isOver_sumInr,
      connectSum_isOver_sumInr] at this

/-- **A direction of a connected sum is the connected sum of directions of the summands.** -/
theorem exists_orientation_connectSum_eq (o : (D₁.connectSum a D₂ b).Orientation) :
    ∃ (o₁ : D₁.Orientation) (o₂ : D₂.Orientation) (h : o₁.out a = o₂.out b),
      o₁.connectSum o₂ h = o := by
  have h1 := apply_edge_eq_not (fun d => o.out (sumInl a b d)) D₁.oppPerm
    (fun d => by
      show o.out (sumInl a b (D₁.opp d)) = _
      rw [← opp_sumInl, o.out_opp]) a
    fun d h1 h2 => by
      show o.out (sumInl a b (D₁.edge d)) = _
      rw [← connectSum_edge_sumInl_of_ne h1 h2, o.out_edge]
  have h2 := apply_edge_eq_not (fun d => o.out (sumInr a b d)) D₂.oppPerm
    (fun d => by
      show o.out (sumInr a b (D₂.opp d)) = _
      rw [← opp_sumInr, o.out_opp]) b
    fun d h1 h2 => by
      show o.out (sumInr a b (D₂.edge d)) = _
      rw [← connectSum_edge_sumInr_of_ne h1 h2, o.out_edge]
  have hab : o.out (sumInl a b a) = o.out (sumInr a b b) := by
    have e := o.out_edge (sumInl a b a)
    rw [connectSum_edge_sumInl_self] at e
    have e' : o.out (sumInr a b (D₂.edge b)) = !o.out (sumInr a b b) := h2 b
    rw [e'] at e
    exact (Bool.not_inj e).symm
  refine ⟨⟨fun d => o.out (sumInl a b d), h1,
      fun d => by rw [← opp_sumInl, o.out_opp],
      fun l => o.loopDir (Fin.castAdd D₂.loops l)⟩,
    ⟨fun d => o.out (sumInr a b d), h2,
      fun d => by rw [← opp_sumInr, o.out_opp],
      fun l => o.loopDir (Fin.natAdd D₁.loops l)⟩, hab, ?_⟩
  have key : ∀ o' : (D₁.connectSum a D₂ b).Orientation, o'.out = o.out →
      o'.loopDir = o.loopDir → o' = o := by
    rintro ⟨_, _, _, _⟩ h h'
    cases o
    cases h
    cases h'
    rfl
  refine key _ ?_ ?_
  · funext d
    rcases exists_sumInl_or_sumInr d with ⟨d', rfl⟩ | ⟨d', rfl⟩
    · rw [Orientation.connectSum_out_sumInl]
    · rw [Orientation.connectSum_out_sumInr]
  · funext l
    show Fin.addCases _ _ l = o.loopDir l
    induction l using Fin.addCases with
    | left i => exact Fin.addCases_left (motive := fun _ => Bool) i
    | right i => exact Fin.addCases_right (motive := fun _ => Bool) i

end PD

end Diagram

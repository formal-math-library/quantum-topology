/-
The boundary of a tangle with matched ends, its surface of revolution, and monotone strands.
-/
import Canon.Knot.BalancedTangle.Sanity
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Complex.Circle

/-!
# The ends and the strands of balanced tangles

Grigsby, Licata and Wehrli take tangles `T` in `D × I` with boundary `P × {0, 1}` for one set `P`
of points of the open disc.  Turned around the circle, such a tangle becomes a surface that joins a
cable of a knot to itself.  Both properties say that the ends of `T` match.  Goodman and Hauschild
call a tangle a braid if each of its strands descends monotonically from the top to the bottom, and
this is `Knot.BalancedTangle.IsBraid`.

## Main results

* `Checks.BalancedTangleEnds.hasMatchedEnds_iff_boundary`: the boundary of a tangle.
* `Checks.BalancedTangleEnds.hasMatchedEnds_iff_cable`: the surface of revolution of a tangle.
* `Checks.BalancedTangleEnds.isBraid_iff_monotone`: monotone strands.
-/

open Set Metric Knot
open Knot.BalancedTangle.BalancedTangleSanity

namespace Checks.BalancedTangleEnds

variable {n c : ℕ}

/-- **The boundary of a tangle with matched ends** is `P × {0, 1}` for a set `P` of `n` points of
the open disc, and no other tangle has a boundary of this form. -/
theorem hasMatchedEnds_iff_boundary (T : BalancedTangle n c) :
    T.HasMatchedEnds ↔ ∃ P ⊆ ball (0 : ℂ) 1, P.ncard = n ∧
      T.carrier ∩ frontier cylinder = P ×ˢ {0, 1} := by
  have hmem : ∀ (z : ℂ) (u : ℝ), (z, u) ∈ T.carrier ∩ frontier cylinder ↔
      (z, u) ∈ T.carrier ∧ (u = 0 ∨ u = 1) := fun z u => and_congr_right fun hz => by
    have h := norm_lt_one T hz
    rw [cylinder, frontier_prod_eq, frontier_Icc zero_le_one, frontier_closedBall _ one_ne_zero]
    simp [h.ne, h.le]
  constructor
  · intro h
    refine ⟨{z | (z, (0 : ℝ)) ∈ T.carrier}, fun z hz => mem_ball_zero_iff.2 (norm_lt_one T hz), ?_,
      ?_⟩
    · have h0 : (fun z : ℂ => (z, (0 : ℝ))) '' {z | (z, (0 : ℝ)) ∈ T.carrier} =
          {p ∈ T.carrier | p.2 = 0} := by
        ext ⟨z, u⟩
        simp +contextual [eq_comm, and_comm]
      exact (ncard_image_of_injective _ (Prod.mk_left_injective (0 : ℝ))).symm.trans
        ((congrArg ncard h0).trans (ncard_levels T).1)
    · ext ⟨z, u⟩
      rw [hmem]
      constructor <;> rintro ⟨hz, rfl | rfl⟩
      exacts [⟨hz, Or.inl rfl⟩, ⟨(h z).2 hz, Or.inr rfl⟩, ⟨hz, Or.inl rfl⟩,
        ⟨(h z).1 hz, Or.inr rfl⟩]
  · rintro ⟨P, -, -, h⟩ z
    have h0 := hmem z 0
    have h1 := hmem z 1
    rw [h] at h0 h1
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, true_or, or_true, and_true] at h0 h1
    exact h0.symm.trans h1

/-- The surface that a tangle `T` sweeps out when it is turned around the circle: for a solid torus
`ι : S¹ × D → M` in `M`, it lies in `M × I` and consists of the points `(ι (θ, z), t)` with
`(z, t)` in `T`. -/
def cableSurface {M : Type*} (ι : Circle × ℂ → M) (T : BalancedTangle n c) : Set (M × ℝ) :=
  {q | ∃ θ z, ι (θ, z) = q.1 ∧ (z, q.2) ∈ T.carrier}

/-- **The surface of revolution of a tangle with matched ends** joins a cable to itself: it has the
same points at the bottom and at the top, and this happens for no other tangle. -/
theorem hasMatchedEnds_iff_cable {M : Type*} {ι : Circle × ℂ → M}
    (hι : InjOn ι (univ ×ˢ closedBall 0 1)) (T : BalancedTangle n c) :
    T.HasMatchedEnds ↔ ∀ x, (x, 0) ∈ cableSurface ι T ↔ (x, 1) ∈ cableSurface ι T := by
  refine ⟨fun h x => exists₂_congr fun θ z => and_congr_right fun _ => h z, fun h z => ?_⟩
  have key : ∀ u v : ℝ, (z, v) ∈ T.carrier → (ι (1, z), u) ∈ cableSurface ι T →
      (z, u) ∈ T.carrier := by
    rintro u v hz ⟨θ, z', he, h'⟩
    have := hι ⟨mem_univ _, (carrier_subset T h').1⟩ ⟨mem_univ _, (carrier_subset T hz).1⟩ he
    rwa [← (Prod.mk.inj this).2]
  exact ⟨fun hz => key 1 0 hz ((h _).1 ⟨1, z, rfl, hz⟩),
    fun hz => key 0 1 hz ((h _).2 ⟨1, z, rfl, hz⟩)⟩

/-- **A braid is a tangle of monotone strands**: it has no closed components, and each strand
descends without stopping from an end at the top to one at the bottom, when it is run through in
the suitable direction. -/
theorem isBraid_iff_monotone (T : BalancedTangle n c) :
    T.IsBraid ↔ c = 0 ∧ ∀ i,
      ((T.arc i 0).2 = 1 ∧ (T.arc i 1).2 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2 < 0) ∨
      ((T.arc i 1).2 = 1 ∧ (T.arc i 0).2 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv (T.arc i) t).2) := by
  rw [isBraid_iff]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i t ht => ?_⟩
  · have hd : ∀ t, HasDerivAt (fun s => (T.arc i s).2) (deriv (T.arc i) t).2 t :=
      hasDerivAt_height (T.arc_contDiff i)
    have h0 : (T.arc i 0).2 = 0 ∨ (T.arc i 0).2 = 1 := (T.arc_zero_mem i).2
    have h1 : (T.arc i 1).2 = 0 ∨ (T.arc i 1).2 = 1 := (T.arc_one_mem i).2
    have hc : ContinuousOn (fun s => (T.arc i s).2) (Icc 0 1) := fun t _ =>
      (hd t).continuousAt.continuousWithinAt
    have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 1)
      (fun t _ => (hd t).hasDerivWithinAt) (h i)).imp (fun hs => ?_) fun hs => ?_
    · have hlt : (T.arc i 1).2 < (T.arc i 0).2 := strictAntiOn_of_deriv_neg (convex_Icc 0 1) hc
        (fun t ht => (hd t).deriv ▸ hs t (interior_subset ht)) hl hr zero_lt_one
      exact ⟨h0.resolve_left fun h => by rcases h1 with h1 | h1 <;> linarith,
        h1.resolve_right fun h => by rcases h0 with h0 | h0 <;> linarith, hs⟩
    · have hlt : (T.arc i 0).2 < (T.arc i 1).2 := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc
        (fun t ht => (hd t).deriv ▸ hs t (interior_subset ht)) hl hr zero_lt_one
      exact ⟨h1.resolve_left fun h => by rcases h0 with h0 | h0 <;> linarith,
        h0.resolve_right fun h => by rcases h1 with h1 | h1 <;> linarith, hs⟩
  · rcases h i with ⟨-, -, h⟩ | ⟨-, -, h⟩
    exacts [(h t ht).ne, (h t ht).ne']

end Checks.BalancedTangleEnds

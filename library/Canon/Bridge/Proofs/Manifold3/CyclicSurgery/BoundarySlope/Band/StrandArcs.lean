/-
The arcs of some strands of the first piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Punctured

/-!
# The arcs of some strands

The strand `i` runs over the arc `2 * i + 1`.  The discs bordering the sectors of some strands sit
at the angles of the circles at their ends, different strands have disjoint arcs, and all of them
make up the angles of the first piece.

## Main definitions

* `CyclicSurgery.strandArcs`: the arcs of some strands.

## Main results

* `CyclicSurgery.mem_caps_strandArcs`, `disjoint_strandArcs`, `strandArcs_range`
* `CyclicSurgery.TubedPosition.SolidParam.stageSurface_diff_balls`: a stage surface off its open
  discs.
-/

open Set Metric Topology Real

noncomputable section

namespace CyclicSurgery

/-- The arcs of the strands `i ∈ L`. -/
def strandArcs (n : ℕ) (L : Finset ℕ) : Set Circle := arcs n (L.image fun i => 2 * i + 1)

variable {n : ℕ} {L K : Finset ℕ}

/-- These are arcs of the first piece. -/
theorem isArcs_strandArcs (hn : 0 < n) (L : Finset ℕ) : IsArcs n (strandArcs n L) :=
  isArcs_arcs hn fun l hl => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
    exact odd_two_mul_add_one i

theorem mem_strandArcs {θ : Circle} : θ ∈ strandArcs n L ↔ ∃ i ∈ L, θ ∈ arc n (2 * i + 1) := by
  simp [strandArcs, arcs]

theorem strandArcs_singleton (n i : ℕ) : strandArcs n {i} = arc n (2 * i + 1) := by
  ext θ; simp [mem_strandArcs]

theorem strandArcs_union (n : ℕ) (L K : Finset ℕ) :
    strandArcs n (L ∪ K) = strandArcs n L ∪ strandArcs n K := by
  ext θ; simp [mem_strandArcs, or_and_right, exists_or]

/-- Different strands have disjoint arcs. -/
theorem disjoint_strandArcs (hn : 0 < n) (hL : L ⊆ Finset.range n) (hK : K ⊆ Finset.range n)
    (h : Disjoint L K) : Disjoint (strandArcs n L) (strandArcs n K) := by
  refine disjoint_left.2 fun θ hθ hθ' => ?_
  obtain ⟨i, hi, hθi⟩ := mem_strandArcs.1 hθ
  obtain ⟨k, hk, hθk⟩ := mem_strandArcs.1 hθ'
  obtain ⟨m, hm⟩ := exists_abs_sub_le_of_mem_arc hn hθi hθk
  have h0 : ((2 * i + 1 : ℕ) : ℤ) - (2 * k + 1 : ℕ) - m * (2 * n) = 0 :=
    Int.eq_zero_of_abs_lt_dvd (show (2 : ℤ) ∣ _ from ⟨(i : ℤ) - k - m * n, by push_cast; ring⟩)
      (by omega)
  have hmod : 2 * i + 1 ≡ 2 * k + 1 [MOD 2 * n] := Nat.modEq_iff_dvd.2 ⟨-m, by
    push_cast at h0 ⊢; linarith⟩
  obtain ⟨rfl, -⟩ := (Split.filledCircles_modEq (Finset.mem_range.1 (hL hi))
    (Finset.mem_range.1 (hK hk)) (Or.inl rfl) (Or.inl rfl)).1 hmod
  exact Finset.disjoint_left.1 h hi hk

/-- The strands together give the angles of the first piece. -/
theorem strandArcs_range (hn : 0 < n) : strandArcs n (Finset.range n) = negAngles n := by
  refine subset_antisymm (isArcs_strandArcs hn _).subset fun θ hθ => ?_
  obtain ⟨l, hl, ⟨i, rfl⟩, hθl⟩ := exists_odd_mem_arc hn hθ
  exact mem_strandArcs.2 ⟨i, Finset.mem_range.2 (by omega), hθl⟩

/-- The arcs of the strands not among some. -/
theorem negAngles_diff_strandArcs (hn : 0 < n) (hL : L ⊆ Finset.range n) :
    negAngles n \ strandArcs n L = strandArcs n (Finset.range n \ L) := by
  rw [← strandArcs_range hn]
  conv_lhs => rw [← Finset.union_sdiff_of_subset hL]
  rw [strandArcs_union, union_sdiff_left, sdiff_eq_left.2]
  exact disjoint_strandArcs hn Finset.sdiff_subset hL Finset.sdiff_disjoint

/-- The discs that border the sectors of some strands are at the circles at their ends. -/
theorem mem_caps_strandArcs {W : Type} [TopologicalSpace W] {P : TubedPosition W} {θ : Circle} :
    θ ∈ TubedPosition.SolidParam.caps P (strandArcs P.num L) ↔
      ∃ k ∈ Split.filledCircles L, θ = Circle.exp (π * k / P.num) := by
  constructor
  · rintro ⟨hθ, h0⟩
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_strandArcs.1 hθ
    rw [im_exp_pow_angle P.num_pos] at h0
    obtain ⟨z, hz⟩ := sin_eq_zero_iff.1 h0
    have hzt : (z : ℝ) = t := mul_right_cancel₀ pi_pos.ne' (hz.trans (mul_comm _ _))
    have h1 : ((2 * i + 1 : ℕ) : ℤ) ≤ z := by
      have := ht.1; rw [← hzt] at this; exact_mod_cast this
    have h2 : z ≤ ((2 * i + 1 : ℕ) : ℤ) + 1 := by
      have := ht.2; rw [← hzt] at this; exact_mod_cast this
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    exact ⟨k, ⟨i, hi, by omega⟩, by rw [← hzt]; rfl⟩
  · rintro ⟨k, ⟨i, hi, hk⟩, rfl⟩
    refine ⟨mem_strandArcs.2 ⟨i, hi, k, ?_, rfl⟩, ?_⟩
    · rcases hk with rfl | rfl <;> constructor <;> push_cast <;> linarith
    · rw [im_exp_pow_angle P.num_pos, mul_comm, sin_nat_mul_pi]

namespace TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] {P : TubedPosition W} (E : P.SolidParam)

/-- The surface of a stage off its open discs is the surface with the other bands. -/
theorem stageSurface_diff_balls (U : Set Circle) :
    E.stageSurface U \ E.hat '' (ball 0 1 ×ˢ caps P U) =
      P.surface ∪ E.band (negAngles P.num \ U) := by
  ext y
  by_cases hr : y ∈ range E.hat
  swap
  · have h1 : y ∉ E.band (negAngles P.num \ U) := fun h => hr (image_subset_range _ _ h)
    have h2 : y ∉ E.hat '' (ball 0 1 ×ˢ caps P U) := fun h => hr (image_subset_range _ _ h)
    simp only [Set.mem_sdiff, mem_union, h1, h2, not_false_iff, and_true, or_false,
      E.mem_stageSurface_iff_of_notMem_range hr]
  obtain ⟨⟨z, θ⟩, rfl⟩ := hr
  simp only [Set.mem_sdiff, mem_union, E.hat_mem_stageSurface, E.hat_mem_surface, E.hat_mem_band,
    E.isOpenEmbedding_hat.injective.mem_set_image, mem_prod, mem_ball_zero_iff, caps,
    mem_ofPred_eq]
  constructor
  · rintro ⟨h | h | ⟨hz, hθ, h0⟩, hn⟩
    · exact .inl h
    · exact .inr h
    · exact .inl ⟨not_lt.1 fun h1 => hn ⟨h1, hθ, h0⟩, h0⟩
  · rintro (h | h)
    · exact ⟨.inl h, fun h' => h'.1.not_ge h.1⟩
    · exact ⟨.inr (.inl h), fun h' => h'.1.ne h.1⟩

end TubedPosition.SolidParam

end CyclicSurgery

end

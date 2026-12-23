/-
The strip without small squares.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology

/-!
# The strip without small squares

Remove from the strip the open squares of half side `ρ` about finitely many interior times whose
heights are equal or farther apart than `4 ρ`.  Every remaining time is joined to the edge `s = 0`
by two segments there, and the boundary of the part below a height consists of the edges, the two
ends and the boundaries of the squares.

## Main results

* `FloerAnalysis.Stab.exists_path_to_edge`: the segments.
* `FloerAnalysis.Stab.isCompact_stripHoles`, `FloerAnalysis.Stab.boundary_stripHoles`: the part
  below a height.
-/

open Set Metric Topology

namespace FloerAnalysis.Stab

/-- The strip between the heights `-R` and `R` without the open squares about the times of `C`. -/
def stripHoles (C : Set (ℝ × ℝ)) (ρ R : ℝ) : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \ ⋃ a ∈ C, ball a ρ

variable {C : Set (ℝ × ℝ)} {ρ R : ℝ}

/-- The part below a height is compact. -/
theorem isCompact_stripHoles : IsCompact (stripHoles C ρ R) :=
  (isCompact_Icc.prod isCompact_Icc).diff (isOpen_biUnion fun _ _ => isOpen_ball)

/-- A time of the part that is no interior point is on an edge, at an end or on a square. -/
theorem boundary_stripHoles (hC : C.Finite) {z : ℝ × ℝ} (hz : z ∈ stripHoles C ρ R)
    (hi : z ∉ interior (stripHoles C ρ R)) :
    z.1 = 0 ∨ z.1 = 1 ∨ z.2 = -R ∨ z.2 = R ∨ ∃ a ∈ C, dist z a = ρ := by
  by_contra h
  simp only [not_or, not_exists, not_and] at h
  obtain ⟨h0, h1, hm, hp, hd⟩ := h
  refine hi (mem_interior.2 ⟨(Ioo (0 : ℝ) 1 ×ˢ Ioo (-R) R) \ ⋃ a ∈ C, closedBall a ρ,
    fun w hw => ⟨prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hw.1, fun hw' => hw.2 ?_⟩,
    (isOpen_Ioo.prod isOpen_Ioo).sdiff (hC.isClosed_biUnion fun _ _ => isClosed_closedBall),
    ⟨⟨lt_of_le_of_ne hz.1.1.1 (Ne.symm h0), lt_of_le_of_ne hz.1.1.2 h1⟩,
      lt_of_le_of_ne hz.1.2.1 (Ne.symm hm), lt_of_le_of_ne hz.1.2.2 hp⟩, fun hz' => ?_⟩)
  · obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 hw'
    exact mem_iUnion₂.2 ⟨a, ha, ball_subset_closedBall hwa⟩
  · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz'
    rcases (mem_closedBall.1 hza).lt_or_eq with hlt | heq
    · exact hz.2 (mem_iUnion₂.2 ⟨a, ha, mem_ball.2 hlt⟩)
    · exact hd a ha heq

/-- The distance of two times of the plane is at least that of their heights and of their first
coordinates. -/
theorem abs_sub_le_dist (z a : ℝ × ℝ) : |z.1 - a.1| ≤ dist z a ∧ |z.2 - a.2| ≤ dist z a := by
  rw [Prod.dist_eq, ← Real.dist_eq, ← Real.dist_eq]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- **A time outside the squares is joined to the edge outside them.** -/
theorem exists_path_to_edge (hρ : 0 < ρ)
    (hgap : ∀ a ∈ C, ∀ b ∈ C, a.2 ≠ b.2 → 4 * ρ < |a.2 - b.2|)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hfree : ∀ a ∈ C, ρ ≤ dist z a) :
    ∃ (L : Set (ℝ × ℝ)) (τ : ℝ), IsPreconnected L ∧ IsCompact L ∧
      L ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∧
      (∀ w ∈ L, ∀ a ∈ C, ρ ≤ dist w a) ∧ z ∈ L ∧ ((0 : ℝ), τ) ∈ L := by
  by_cases hrow : ∃ a ∈ C, |z.2 - a.2| < ρ
  swap
  · simp only [not_exists, not_and, not_lt] at hrow
    refine ⟨Icc (0 : ℝ) 1 ×ˢ {z.2}, z.2, isPreconnected_Icc.prod isPreconnected_singleton,
      isCompact_Icc.prod isCompact_singleton,
      prod_mono Subset.rfl (subset_univ _), fun w hw a ha => ?_, ⟨hz.1, rfl⟩,
      ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    exact (hrow a ha).trans ((show w.2 = z.2 from hw.2) ▸ (abs_sub_le_dist w a).2)
  obtain ⟨a₀, ha₀, hz₀⟩ := hrow
  set τ := a₀.2 + ρ with hτ
  have hz₀' := abs_lt.1 hz₀
  have hfar : ∀ b ∈ C, ∀ w : ℝ × ℝ, w.2 ∈ Icc z.2 τ → b.2 ≠ a₀.2 → ρ ≤ dist w b := by
    intro b hb w hw hne
    refine le_trans ?_ (abs_sub_le_dist w b).2
    have := hgap b hb a₀ ha₀ hne
    rcases lt_abs.1 this with h | h
    · exact le_abs.2 (Or.inr (by linarith [hw.2]))
    · exact le_abs.2 (Or.inl (by linarith [hw.1]))
  refine ⟨{z.1} ×ˢ Icc z.2 τ ∪ Icc (0 : ℝ) 1 ×ˢ {τ}, τ, ?_,
    (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_singleton),
    ?_, ?_, ?_, ?_⟩
  · exact (isPreconnected_singleton.prod isPreconnected_Icc).union (z.1, τ)
      ⟨rfl, by constructor <;> linarith⟩ ⟨hz.1, rfl⟩
      (isPreconnected_Icc.prod isPreconnected_singleton)
  · rintro w (⟨hw, -⟩ | ⟨hw, -⟩)
    exacts [⟨(show w.1 = z.1 from hw) ▸ hz.1, mem_univ _⟩, ⟨hw, mem_univ _⟩]
  · rintro w (⟨hw1, hw2⟩ | ⟨-, hw2⟩) b hb
    · rw [mem_singleton_iff] at hw1
      by_cases hne : b.2 = a₀.2
      · have hzb := hfree b hb
        rw [Prod.dist_eq, le_max_iff, Real.dist_eq, Real.dist_eq, hne] at hzb
        rcases hzb with h | h
        · exact (hw1 ▸ h).trans (abs_sub_le_dist w b).1
        · exact absurd hz₀ h.not_gt
      · exact hfar b hb w hw2 hne
    · rw [mem_singleton_iff] at hw2
      by_cases hne : b.2 = a₀.2
      · refine le_trans ?_ (abs_sub_le_dist w b).2
        rw [hw2, hne, hτ, add_sub_cancel_left]
        exact le_abs_self _
      · exact hfar b hb w ⟨hw2 ▸ by linarith, hw2.le⟩ hne
  · exact Or.inl ⟨rfl, le_rfl, by linarith⟩
  · exact Or.inr ⟨⟨le_rfl, zero_le_one⟩, rfl⟩

end FloerAnalysis.Stab

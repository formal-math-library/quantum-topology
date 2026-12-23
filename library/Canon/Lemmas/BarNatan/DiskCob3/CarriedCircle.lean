/-
A circle in the disc is carried to every other circle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.Jordan.DiscMove

/-!
# Circles in the disc are carried to one another

Two smoothings add the boundary of a disc to the same curve.  If the two discs lie in a connected
open set that does not meet this curve, then a homeomorphism carries the one smoothing to the other.

## Main results

* `BarNatan.DiskCob3.AddsDisc.exists_carries`
-/

open Set Metric

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S T T' : DiskCob3 B} {D D' U : Set ℂ}

/-- Two circles that bound discs in a connected open set without points of the smoothing `S` are
carried one to the other. -/
theorem AddsDisc.exists_carries (h : AddsDisc S T D) (h' : AddsDisc S T' D') (hU : IsOpen U)
    (hUc : IsPreconnected U) {r : ℝ} (hr : r < 1) (hUr : U ⊆ closedBall 0 r)
    (hUS : Disjoint S.curve U) (hD : D ⊆ U) (hD' : D' ⊆ U) :
    ∃ g, Carries g T T' ∧ g '' D = D' ∧ ∀ z ∉ U, g z = z := by
  obtain ⟨f, rfl⟩ := h.isDisc
  obtain ⟨f', rfl⟩ := h'.isDisc
  obtain ⟨g, hg, hgD⟩ := Jordan.exists_homeomorph_image_disc_eq hU hUc f.continuous.continuousOn
    f.injective.injOn hD f'.continuous.continuousOn f'.injective.injOn hD'
  refine ⟨g, ⟨⟨r, hr, fun z hz => hg z fun hzU => hz.not_ge
    (mem_closedBall_zero_iff.1 (hUr hzU))⟩, ?_⟩, hgD, hg⟩
  rw [h.curve_eq, h'.curve_eq, image_union, g.image_frontier, hgD]
  congr 1
  exact (image_congr fun z hz => hg z (disjoint_left.1 hUS hz)).trans (image_id' _)

/-- Two smoothings that consist of one circle are carried one to the other. -/
theorem AddsDisc.exists_carries_of_curve_eq_empty (h : AddsDisc S T D) (h' : AddsDisc S T' D')
    (hS : S.curve = ∅) : ∃ g, Carries g T T' ∧ g '' D = D' := by
  have hc : ∀ {T : DiskCob3 B} {D : Set ℂ}, AddsDisc S T D → ∃ r < 1, D ⊆ ball 0 r := by
    rintro T _ h1
    obtain ⟨f, rfl⟩ := h1.isDisc
    have h2 := (isCompact_closedBall (0 : ℂ) 1).image f.continuous
    obtain ⟨r, -, hr, h3⟩ := Jordan.exists_lt_subset_ball h2 one_pos h1.subset
    exact ⟨r, hr, h3⟩
  obtain ⟨r, hr, hrD⟩ := hc h
  obtain ⟨r', hr', hrD'⟩ := hc h'
  obtain ⟨g, hg, hgD, -⟩ := h.exists_carries h' (isOpen_ball (x := (0 : ℂ)) (ε := max r r'))
    (convex_ball _ _).isPreconnected (max_lt hr hr') ball_subset_closedBall (hS ▸ empty_disjoint _)
    (hrD.trans (ball_subset_ball (le_max_left _ _)))
    (hrD'.trans (ball_subset_ball (le_max_right _ _)))
  exact ⟨g, hg, hgD⟩

end BarNatan.DiskCob3

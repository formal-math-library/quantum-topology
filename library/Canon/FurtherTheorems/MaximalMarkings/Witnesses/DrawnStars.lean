/-
Markings which are drawn below the same row of holes.
-/
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.FusedCuts

/-!
# Markings drawn in the same chart

Two markings which are drawn below the same row of holes are isotopic, if they agree outside the
chart.  So the edges of a marking in a piece may be replaced by any star in the lower half.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnBelow.equiv`: markings drawn in the same chart are isotopic.
* `FurtherTheorems.MaximalMarkings.IsLowerStar.exists_equiv`: another star of a piece.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N K : Marking X} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S} {L : ℂ → Set ℂ} {p : ℂ} {U : Set S}

theorem agreeOutside_symm (h : Marking.AgreeOutside U M N) : Marking.AgreeOutside U N M :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

theorem agreeOutside_trans (h : Marking.AgreeOutside U M N) (h' : Marking.AgreeOutside U N K) :
    Marking.AgreeOutside U M K :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.1.trans h'.2.2.2.2.1, h.2.2.2.2.2.trans h'.2.2.2.2.2⟩

/-- Markings which agree outside a common piece have the same cuts and points. -/
theorem curves_points_eq (h : Marking.AgreeOutside U M N) (hM : IsCutComponent I M.curves U)
    (hN : IsCutComponent I N.curves U) : M.curves = N.curves ∧ M.points = N.points := by
  have hc {M : Marking X} (hM : IsCutComponent I M.curves U) :
      {c ∈ M.curves | ¬ c ⊆ U} = M.curves :=
    sep_eq_self_iff_mem_true.2 fun c hc => not_subset_piece (isCutSystem M) hM hc
  have hp {M : Marking X} (hM : IsCutComponent I M.curves U) : M.points \ U = M.points :=
    sdiff_eq_left.2 (disjoint_left.2 fun x hx hxU =>
      let ⟨d, hd, hxd⟩ := M.points_subset hx
      (mem_region.1 (subset_region hM hxU)).2 d hd hxd)
  exact ⟨(hc hM).symm.trans (h.2.2.1.trans (hc hN)), (hp hM).symm.trans (h.2.2.2.1.trans (hp hN))⟩

/-- Markings which agree in a piece and outside it are equal. -/
theorem eq_of_agreeOutside (h : Marking.AgreeOutside U M N) (hM : IsCutComponent I M.curves U)
    (hN : IsCutComponent I N.curves U) (he : seamsIn M.edges U = seamsIn N.edges U)
    (hd : seamsIn M.distinguished U = seamsIn N.distinguished U) : M = N := by
  have key (G : Set (Set S)) : seamsIn G U ∪ G \ seamsIn G U = G :=
    union_sdiff_cancel fun A hA => hA.1
  obtain ⟨hc, hp⟩ := curves_points_eq h hM hN
  refine Marking.ext hc hp ?_ ?_
  · rw [← key M.edges, h.2.2.2.2.1, he, key]
  · rw [← key M.distinguished, h.2.2.2.2.2, hd, key]

/-- **Two markings drawn below the same row of holes are isotopic** if they agree elsewhere. -/
theorem IsDrawnBelow.equiv (h : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ)
    (h' : IsDrawnBelow N R a ∅ {s | -R * Complex.I ∈ s} φ)
    (hag : Marking.AgreeOutside (φ '' openHoledDisc R a) M N) : M ≈ N := by
  have := X.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  obtain ⟨G, D, hG⟩ := h.1
  obtain ⟨k, hk, -, hc, hp, ho, he, hd⟩ := h.exists_isotopy hG
  obtain ⟨l, hl, -, hc', hp', ho', he', hd'⟩ := h'.exists_isotopy hG
  have hW := h.isPieceChart.2.2.1
  have hW' := h'.isPieceChart.2.2.1
  have key {M N : Marking X} (hM : IsCutComponent I M.curves (φ '' openHoledDisc R a))
      (hc : N.curves = M.curves) (hp : N.points = M.points)
      (ho : N.EdgesAgreeOff (φ '' openHoledDisc R a) M) :
      Marking.AgreeOutside (φ '' openHoledDisc R a) N M :=
    ⟨⟨_, hc.superset, hM⟩, ⟨_, Subset.rfl, hM⟩, by rw [hc], by rw [hp], ho⟩
  have e : image k M = image l N := eq_of_agreeOutside (agreeOutside_trans (key hW hc hp ho)
    (agreeOutside_trans hag (agreeOutside_symm (key hW' hc' hp' ho')))) (hc ▸ hW) (hc' ▸ hW')
      (he.trans he'.symm) (hd.trans hd'.symm)
  exact Setoid.trans (equiv_image_of_isIsotopy hk)
    (e ▸ Setoid.symm (equiv_image_of_isIsotopy hl))

/-- A piece with a chart has one distinguished edge. -/
theorem exists_seamsIn_distinguished_eq (h : IsRowDisc R a)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ) :
    ∃ A, seamsIn M.distinguished (φ '' openHoledDisc R a) = {A} := by
  rcases isPieceStar M hφ.2.2.1 with ⟨_, _, _, _, _, ⟨-, -, v, -, -, -, rfl⟩, -, -, -, hd⟩ | ⟨hT, -⟩
  · exact ⟨_, hd.trans image_singleton⟩
  · exact (h.not_isCompact hφ (isCompact_iff_compactSpace.2 hT.compactSpace)).elim

/-- A chart in which the edges of a piece form a lower star draws the marking below, when the edge
to the outer circle is distinguished. -/
theorem IsLowerStar.isDrawnBelow (hL : IsLowerStar R a L p) (h : IsRowDisc R a)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ)
    (he : seamsIn M.edges (φ '' openHoledDisc R a) = (fun v => φ '' L v) '' vertices R a)
    (hd : seamsIn M.distinguished (φ '' openHoledDisc R a) = {φ '' L (-R * Complex.I)}) :
    IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ := by
  have hc : ∀ c ∈ M.curves, ¬ c ⊆ φ '' openHoledDisc R a := fun c hc =>
    not_subset_piece (isCutSystem M) hφ.2.2.1 hc
  refine ⟨exists_isStandardGraph h.half_lt h.mem h.pairwise, ?_, by simp, ?_, fun A hA => ?_⟩
  · rwa [sep_eq_self_iff_mem_true.2 hc]
  · rw [image_empty, sep_eq_empty_iff_mem_false]
    exact hc
  · have hA' : A ∈ M.distinguished ↔ A = φ '' L (-R * Complex.I) :=
      ⟨fun h => hd.subset ⟨h, hA.2⟩, fun h => (hd.superset h).1⟩
    obtain ⟨w, hw, rfl⟩ := he.subset hA
    exact ⟨L w, hL.subset_lowerHalf h hw, (hL.isArc w hw).isConnected.isPreconnected, rfl,
      hA'.trans (hL.image_eq_iff h hφ (mem_insert _ _) hw)⟩

/-- **A lower star may replace the star of a piece**, up to isotopy. -/
theorem IsLowerStar.exists_equiv (hL : IsLowerStar R a L p)
    (h : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ) : ∃ N : Marking X, M ≈ N ∧
      Marking.AgreeOutside (φ '' openHoledDisc R a) M N ∧
      IsDrawnBelow N R a ∅ {s | -R * Complex.I ∈ s} φ ∧
      seamsIn N.edges (φ '' openHoledDisc R a) = (fun v => φ '' L v) '' vertices R a ∧
      seamsIn N.distinguished (φ '' openHoledDisc R a) = {φ '' L (-R * Complex.I)} := by
  obtain ⟨G, D, ha, hda, v, hv, hv', rfl, rfl⟩ := h.1
  have hrow : IsRowDisc R a := ⟨half_lt_of_vertex hv hv', ha, hda⟩
  have hφ := h.isPieceChart
  obtain ⟨u, hu, hus⟩ := (hrow.isLowerStar hv hv').exists_isotopicThrough hrow hL
  obtain ⟨h₁, h₂⟩ := isPieceChart_comp_of_fixing hrow hu.mem_left hφ
  obtain ⟨N, hc, hp, he, hd, hN⟩ := exists_exchange M hφ.2.2.1
    (Or.inl ⟨R, a, _, _, φ ∘ u, ⟨ha, hda, v, hv, hv', rfl, rfl⟩, h₁, h₂, rfl, rfl⟩)
  rw [image_image] at he
  rw [image_singleton, image_comp, hus _ (mem_insert _ _)] at hd
  replace he := he.trans (image_congr fun w hw => show _ = φ '' L w by rw [image_comp, hus w hw])
  have hag : Marking.AgreeOutside (φ '' openHoledDisc R a) M N :=
    agreeOutside_of_stars hφ.2.2.1 h.sep_curves (hc ▸ h.sep_curves) (by rw [hp]) fun U hU hne =>
      (hN U hU hne).imp Eq.symm Eq.symm
  have hNφ := hL.isDrawnBelow hrow (hc ▸ hp ▸ hφ) he hd
  exact ⟨N, h.equiv hNφ hag, hag, hNφ, he, hd⟩

end FurtherTheorems.MaximalMarkings

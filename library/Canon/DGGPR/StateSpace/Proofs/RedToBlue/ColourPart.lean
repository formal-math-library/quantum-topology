import Canon.DGGPR.StateSpace.Proofs.RedToBlue.RedCycles

/-!
# The edges of one colour

## Main results

* `DGGPR.BordismFigure.colourPart_eq_sep`: some cycles of a colour.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (mapFigure)

noncomputable section

universe v u v' u'

namespace DGGPR

variable {C : Type u} [Category.{v} C] {V : Type u'} [Category.{v'} V]

namespace BordismFigure

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- The part of a colour in the image of a figure. -/
theorem colourPart_map {j : X → Y} (hj : Function.Injective j) (T : BordismFigure C X) (c : C) :
    colourPart (T.map j) c = j '' colourPart T c := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, hc, rfl | ⟨_, ⟨w, hw, rfl⟩, ⟨q, hq⟩, ⟨q', rfl⟩⟩⟩
    · exact ⟨_, ⟨z, hz, hc, .inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨z, hz, hc, .inr ⟨w, hw, ⟨q, hj hq⟩, ⟨q', rfl⟩⟩⟩, rfl⟩
  · rintro _ ⟨p, ⟨z, hz, hc, hp⟩, rfl⟩
    refine ⟨_, ⟨z, hz, rfl⟩, hc, ?_⟩
    rcases hp with rfl | ⟨w, hw, ⟨q, hq⟩, ⟨q', rfl⟩⟩
    · exact .inl rfl
    · exact .inr ⟨_, ⟨w, hw, rfl⟩, ⟨q, congrArg j hq⟩, ⟨q', rfl⟩⟩

/-- The part of a colour in a figure with the colours carried along. -/
theorem colourPart_mapFigure (T : BordismFigure C X) {G : C ⥤ V} {c : C} {c' : V}
    (h : ∀ z ∈ T.1, G.obj z.2.2.2 = c' ↔ z.2.2.2 = c) :
    colourPart (mapFigure G T) c' = colourPart T c := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨_, ⟨z, hz, rfl⟩, hc, hp⟩
    refine ⟨z, hz, (h z hz).1 hc, hp.imp_right ?_⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, hw, h⟩
  · rintro p ⟨z, hz, hc, hp⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (h z hz).2 hc, hp.imp_right fun ⟨w, hw, h⟩ => ⟨_, ⟨w, hw, rfl⟩, h⟩⟩

/-- **Some cycles of a colour.** The figure `T'` has the coupons of `T`, and at the points with the
property `P` it has an edge of the colour `c'` where `T` has one of the colour `c`. -/
theorem colourPart_eq_sep {T : BordismFigure C X} {T' : BordismFigure V X} {c : C} {c' : V}
    {P : X → Prop} (hP : ∀ x ∈ colourPart T c, ∀ y ∈ connectedComponentIn (colourPart T c) x,
      P x → P y)
    (h₁ : ∀ x, (∃ z ∈ T'.1, z.1 = x ∧ z.2.2.2 = c') ↔ (∃ z ∈ T.1, z.1 = x ∧ z.2.2.2 = c) ∧ P x)
    (h₂ : Prod.fst '' T'.2 = Prod.fst '' T.2) (h₃ : ∀ w ∈ T.2, _root_.IsPreconnected (range w.1)) :
    colourPart T' c' = {x ∈ colourPart T c | P x} := by
  have key : ∀ w ∈ T.2, ∀ x ∈ range w.1, ∀ y ∈ range w.1, (∃ z ∈ T.1, z.1 = x ∧ z.2.2.2 = c) →
      (P x ↔ P y) := fun w hw x hx y hy ⟨z, hz, e, hc⟩ => by
    have hsub : range w.1 ⊆ colourPart T c := fun p hp => ⟨z, hz, hc, .inr ⟨w, hw, e ▸ hx, hp⟩⟩
    exact ⟨hP x (hsub hx) y ((h₃ w hw).subset_connectedComponentIn hx hsub hy),
      hP y (hsub hy) x ((h₃ w hw).subset_connectedComponentIn hy hsub hx)⟩
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨z', hz', hc', hp⟩
    obtain ⟨⟨z, hz, e, hc⟩, hPz⟩ := (h₁ z'.1).1 ⟨z', hz', rfl, hc'⟩
    rcases hp with rfl | ⟨w', hw', hzw, hp⟩
    · exact ⟨⟨z, hz, hc, .inl e⟩, hPz⟩
    · obtain ⟨w, hw, hww⟩ := h₂.subset (mem_image_of_mem _ hw')
      rw [← hww] at hzw hp
      exact ⟨⟨z, hz, hc, .inr ⟨w, hw, e ▸ hzw, hp⟩⟩,
        (key w hw _ hzw p hp ⟨z, hz, e, hc⟩).1 hPz⟩
  · rintro p ⟨⟨z, hz, hc, hp⟩, hPp⟩
    rcases hp with rfl | ⟨w, hw, hzw, hp⟩
    · obtain ⟨z', hz', e, hc'⟩ := (h₁ z.1).2 ⟨⟨z, hz, rfl, hc⟩, hPp⟩
      exact ⟨z', hz', hc', .inl e⟩
    · obtain ⟨z', hz', e, hc'⟩ := (h₁ z.1).2 ⟨⟨z, hz, rfl, hc⟩,
        (key w hw _ hzw p hp ⟨z, hz, rfl, hc⟩).2 hPp⟩
      obtain ⟨w', hw', hww⟩ := h₂.superset (mem_image_of_mem _ hw)
      exact ⟨z', hz', hc', .inr ⟨w', hw', e ▸ hww ▸ hzw, hww ▸ hp⟩⟩

end BordismFigure

/-- The squares of a graph in a bordism are connected. -/
theorem CobordismGraph.isPreconnected_range [MonoidalCategory C] [RightRigidCategory C]
    {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) {w : (unitSquare → W.carrier) × Arrow C}
    (hw : w ∈ G.figure.2) : _root_.IsPreconnected (range w.1) := by
  obtain ⟨h, _, ⟨c, rfl⟩, -, hs⟩ := (G.mem_figure_snd_iff w).1 hw
  rw [hs.range_eq, range_comp, range_domRestrict]
  refine ((isPreconnected_Icc.prod isPreconnected_Icc).image _
    (G.diagram.plaque_contDiff c).continuous.continuousOn).image _
    ((G.contMDiffOn_chart h).continuousOn.mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact (G.plaque_mem_nhd_inter c hq).1

end DGGPR

end

import Canon.DGGPR.StateSpace.Proofs.RedToBlue.CobordismLift
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Figure
import Canon.Lemmas.DGGPR.Bichrome.Basic

/-!
# The red cycles of a bichrome graph in a bordism

The red part of a graph in a bordism is the image of that of its drawing.

## Main definitions

* `DGGPR.BordismFigure.colourPart`: the edges of one colour with the coupons that they meet.

## Main results

* `DGGPR.IsBichrome.colourPart_figure`
* `DGGPR.exists_card_lt_diff_component`: finite unions of connected sets without one component.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

open BichromeColour

/-- A finite union of connected sets without one of its components. -/
theorem exists_card_lt_diff_component {X : Type*} [TopologicalSpace X] {s : Finset (Set X)}
    (hs : ∀ Z ∈ s, _root_.IsPreconnected Z) {x : X} (hx : x ∈ ⋃₀ (s : Set (Set X))) :
    ∃ s' : Finset (Set X), s'.card < s.card ∧ (∀ Z ∈ s', _root_.IsPreconnected Z) ∧
      ⋃₀ (s' : Set (Set X)) = ⋃₀ ↑s \ connectedComponentIn (⋃₀ ↑s) x := by
  classical
  have key : ∀ Z ∈ s, ∀ y ∈ Z, y ∈ connectedComponentIn (⋃₀ (s : Set (Set X))) x →
      Z ⊆ connectedComponentIn (⋃₀ (s : Set (Set X))) x := fun Z hZ y hy hc => by
    rw [connectedComponentIn_eq hc]
    exact (hs Z hZ).subset_connectedComponentIn hy (subset_sUnion_of_mem hZ)
  refine ⟨{Z ∈ s | ¬ Z ⊆ connectedComponentIn (⋃₀ ↑s) x}, ?_,
    fun Z hZ => hs Z (Finset.mem_filter.1 hZ).1, Set.ext fun y => ⟨?_, ?_⟩⟩
  · obtain ⟨Z, hZ, hxZ⟩ := hx
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨Z, hZ, not_not.2 <|
      key Z hZ x hxZ (mem_connectedComponentIn ⟨Z, hZ, hxZ⟩)⟩)
  · rintro ⟨Z, hZ, hy⟩
    obtain ⟨hZ, hn⟩ := Finset.mem_filter.1 hZ
    exact ⟨⟨Z, hZ, hy⟩, fun hc => hn (key Z hZ y hy hc)⟩
  · rintro ⟨⟨Z, hZ, hy⟩, hc⟩
    exact ⟨Z, Finset.mem_filter.2 ⟨hZ, fun h => hc (h hy)⟩, hy⟩

/-- Images of finite unions of connected sets. -/
theorem exists_card_le_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Finset (Set X)} (hs : ∀ Z ∈ s, _root_.IsPreconnected Z) {f : X → Y}
    (hf : ContinuousOn f (⋃₀ ↑s)) :
    ∃ s' : Finset (Set Y), s'.card ≤ s.card ∧ (∀ Z ∈ s', _root_.IsPreconnected Z) ∧
      ⋃₀ (s' : Set (Set Y)) = f '' ⋃₀ ↑s := by
  classical
  refine ⟨s.image (f '' ·), Finset.card_image_le, fun Z hZ => ?_, ?_⟩
  · obtain ⟨Z, hZ', rfl⟩ := Finset.mem_image.1 hZ
    exact (hs Z hZ').image _ (hf.mono (subset_sUnion_of_mem hZ'))
  · rw [Finset.coe_image, image_sUnion]

variable {C : Type u} [Category.{v} C]

/-- The points of the edges of the colour `c` and of the coupons that they meet. -/
def BordismFigure.colourPart {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure C X) (c : C) : Set X :=
  {p | ∃ z ∈ T.1, z.2.2.2 = c ∧ (z.1 = p ∨ ∃ w ∈ T.2, z.1 ∈ range w.1 ∧ p ∈ range w.1)}

variable [MonoidalCategory C] [RigidCategory C]

variable [Nontrivial C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The red edges of a bichrome graph are in the open cube. -/
theorem IsBichrome.strand_mem_openCube {A B : Boundary (BichromeColour C)} {D : Diagram A B}
    (hD : IsBichrome i D) {r} (hr : D.colouring.ribbon r = red C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.strand r s ∈ openCube :=
  D.strand_mem_openCube r s hs fun e he => by
    obtain ⟨V, hV⟩ := hD.boundary _ he
    exact (red_ne_blue V (hr.symm.trans hV)).elim

variable {S S' : DecoratedSurface (BichromeColour C)} {W : BordismB S.surface S'.surface}
  {G : CobordismGraph (S := S) (S' := S') W}

/-- The red part of a bichrome graph is in the domain of its embedding. -/
theorem IsBichrome.redPart_subset_nhd (hG : IsBichrome i G.diagram) :
    redPart G.diagram.figure ⊆ G.nhd := by
  rintro p ⟨_, ⟨r, s, hs, a, -, b, -, γ, rfl⟩, hr, rfl | ⟨_, ⟨c, rfl⟩, -, ⟨q, hq⟩, rfl⟩⟩
  · exact G.support_subset_nhd
      ⟨G.diagram.strand_mem_support r hs, hG.strand_mem_openCube hr hs⟩
  · exact (G.plaque_mem_nhd_inter c hq).1

/-- **The red part of a graph in a bordism** is that of its drawing. -/
theorem IsBichrome.colourPart_figure (hG : IsBichrome i G.diagram) (h : G.nhd.Nonempty) :
    BordismFigure.colourPart G.figure (red C) = G.chart h '' redPart G.diagram.figure := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨z, hz, hr, hp⟩
    obtain ⟨_, w, hw, hc, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
    rcases hp with rfl | ⟨u, hu, hz, hp⟩
    · exact ⟨w.1, ⟨w, hw, hr, .inl rfl⟩, rfl⟩
    · obtain ⟨_, _, ⟨c, rfl⟩, -, hs⟩ := (G.mem_figure_snd_iff u).1 hu
      rw [hs.range_eq] at hz hp
      obtain ⟨⟨q, hq⟩, e⟩ := hz
      obtain ⟨⟨q', hq'⟩, rfl⟩ := hp
      have := G.injOn_chart h (G.plaque_mem_nhd_inter c hq).1 (G.mem_nhd_of_mem_figure hw hc) e
      exact ⟨_, ⟨w, hw, hr, .inr ⟨_, ⟨c, rfl⟩, ⟨⟨q, hq⟩, this⟩, ⟨⟨q', hq'⟩, rfl⟩⟩⟩, rfl⟩
  · rintro _ ⟨p, ⟨_, ⟨r, s, hs, a, ha, b, hb, γ, rfl⟩, hr, hp⟩, rfl⟩
    refine ⟨_, (G.mem_figure_fst_iff _).2 ⟨h, _, ⟨r, s, hs, a, ha, b, hb, γ, rfl⟩,
      hG.strand_mem_openCube hr hs, rfl⟩, hr, ?_⟩
    rcases hp with rfl | ⟨w, hw, ⟨q, hq⟩, ⟨q', rfl⟩⟩
    · exact .inl rfl
    · exact .inr ⟨(G.chart h ∘ w.1, w.2), (G.mem_figure_snd_iff _).2
        ⟨h, w, hw, rfl, IsSameCoupon.refl _⟩, ⟨q, congrArg (G.chart h) hq⟩, ⟨q', rfl⟩⟩

end DGGPR

end

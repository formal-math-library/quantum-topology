import Canon.Lemmas.DGGPR.Bichrome.Composite
import Canon.Lemmas.DGGPR.Parts
import Canon.Lemmas.DGGPR.PresentedCoupons
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Parts and surgery presentations of bichrome graphs

The coupons of a ribbon graph in a closed cobordism are also those of its parts and of its surgery
presentations. So these are bichrome when the graph is.

## Main results

* `DGGPR.IsBichrome.of_isGluing`: the parts of a closed bichrome composite are bichrome.
* `DGGPR.IsBichrome.of_isSurgeryPresentation`: surgery presentations of bichrome graphs with red
  links are bichrome.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

section

variable {S S' R R' : DecoratedSurface (BichromeColour C)} {W : BordismB S.surface S'.surface}
  {W' : BordismB R.surface R'.surface} {G : CobordismGraph (S := S) (S' := S') W}
  {G' : CobordismGraph (S := R) (S' := R') W'}

/-- The colours of a bichrome graph in a cobordism. -/
theorem IsBichrome.colour_figure (hG : IsBichrome i G.diagram)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      BichromeColour C} (hz : z ∈ G.figure.1) : z.2.2.2 = red C ∨ ∃ V, z.2.2.2 = blue V := by
  obtain ⟨h, w, hw, -, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
  exact hG.colour hw

/-- A graph without ends which a map carries into a bichrome graph is bichrome. -/
theorem IsBichrome.of_map (hG' : IsBichrome i G'.diagram) (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    {j : W.carrier → W'.carrier} (hj : Function.Injective j)
    (hd : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (h₁ : {z ∈ G'.figure.1 | z.1 ∈ range j} = (G.figure.map j).1)
    (h₂ : (G.figure.map j).2 ⊆ G'.figure.2) : IsBichrome i G.diagram := by
  have hbot : G.bottom.pts = ∅ := eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := G.bottom_end a ha
    exact hS.subset hp
  have htop : G.top.pts = ∅ := eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := G.top_end a ha
    exact hS'.subset hp
  refine .of_coupons (fun r => ?_) (fun b hb => ?_) fun c => ?_
  · have hr : (G.diagram.strand r 0, (1 * outward (G.diagram.graph.dir r)) •
        deriv (G.diagram.strand r) 0, (1 : ℝ) • G.diagram.framing r 0 +
        (0 : ℝ) • deriv (G.diagram.strand r) 0, G.diagram.colouring.ribbon r) ∈
        G.diagram.figure.1 := ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    have hc := support_subset_openCube_of_pts_eq_empty G.diagram hbot htop
      (G.diagram.strand_mem_support r ⟨le_rfl, zero_le_one⟩)
    exact hG'.colour_figure (h₁.superset ⟨_, (G.mem_figure_fst_iff _).2
      ⟨⟨_, G.mem_nhd_of_mem_figure hr hc⟩, _, hr, hc, rfl⟩, rfl⟩).1
  · obtain ⟨top, a, ha, -⟩ := G.diagram.free_end b hb
    cases top
    · exact (hbot.subset ha).elim
    · exact (htop.subset ha).elim
  · obtain ⟨c', hf, hl⟩ := G.exists_coupon_of_map G' hj hd h₁ h₂ c
    exact ⟨_, _, _, hG', c', hf, hl⟩

end

/-- The parts of a closed bichrome cobordism are bichrome. -/
theorem IsBichrome.of_isPart
    {P X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (BichromeColour C))
      DecoratedSurface.empty} {j : P.toBordismB.carrier → X.toBordismB.carrier}
    (h : X.IsPart P j) (hX : IsBichrome i X.graph.diagram) : IsBichrome i P.graph.diagram :=
  hX.of_map rfl rfl h.injective (fun x _ => (h.isLocalDiffeomorph x).mdifferentiableAt (by simp))
    (congrArg Prod.fst h.figure) ((congrArg Prod.snd h.figure).superset.trans fun w hw => hw.1)

/-- The parts of a closed bichrome composite are bichrome. -/
theorem IsBichrome.of_isGluing {S : DecoratedSurface (BichromeColour C)}
    (hS : S = DecoratedSurface.empty) {P Q X : DecoratedCobordism S S} (h : P.IsGluing Q X)
    (hX : IsBichrome i X.graph.diagram) :
    IsBichrome i P.graph.diagram ∧ IsBichrome i Q.graph.diagram := by
  subst hS
  obtain ⟨j₁, j₂, h₁, h₂, -, -⟩ := h.exists_isPart
  exact ⟨hX.of_isPart h₁, hX.of_isPart h₂⟩

/-- **The surgery presentations of a bichrome graph** in a closed cobordism are bichrome when their
links are red. -/
theorem IsBichrome.of_isSurgeryPresentation {S : DecoratedSurface (BichromeColour C)}
    {X : DecoratedCobordism S S} (hX : IsBichrome i X.graph.diagram)
    {T : InManifold (BichromeColour C) X.toBordismB.orientation} (hT : X.HasClosedGraph T) {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.toBordismB.carrier}
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    {κ : Fin n → Fin G.graph.ribbons} (h : CGP.IsSurgeryPresentation Tb φ G κ T)
    (hred : ∀ j, G.colouring.ribbon (κ j) = red C) : IsBichrome i G := by
  refine .of_coupons (fun r => ?_) (fun b hb => ?_) fun c => ?_
  · by_cases hr : ∃ j, κ j = r
    · obtain ⟨j, rfl⟩ := hr
      exact Or.inl (hred j)
    · have hm : (G.strand r 0, (1 * outward (G.graph.dir r)) • deriv (G.strand r) 0,
          (1 : ℝ) • G.framing r 0 + (0 : ℝ) • deriv (G.strand r) 0, G.colouring.ribbon r) ∈
          G.figure.1 := ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
      refine hX.colour_figure ((congrArg Prod.fst (hT.symm.trans h.2.2.2)).superset
        ⟨_, ⟨hm, fun j s e => ?_⟩, rfl⟩)
      have hs := (G.annular_periodic (κ j) (h.2.2.1 j).1).1.sub_int_mul_eq (x := s) ⌊s⌋
      rw [mul_one] at hs
      exact hr ⟨j, (G.strand_injective _ _ _ _ ⟨le_rfl, zero_le_one⟩
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (e.trans hs.symm)).1.symm⟩
  · obtain ⟨top, a, ha, -⟩ := G.free_end b hb
    cases top <;> exact ha.elim
  · obtain ⟨c', hf, hl⟩ := CobordismGraph.exists_coupon_of_isSurgeryPresentation hT h c
    exact ⟨_, _, _, hX, c', hf, hl⟩

end DGGPR

end

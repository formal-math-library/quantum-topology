import Canon.DGGPR.StateSpace.Proofs.Closed.Parts
import Canon.Lemmas.DGGPR.Bichrome.Lift

/-!
# Bichrome graphs in a bordism from their figures

A graph in a bordism is bichrome when its edges are red or blue and each coupon is blue or is, with
the edges that meet it, a coupon of another bichrome graph.

## Main results

* `DGGPR.IsBichrome.of_figure`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

open BichromeColour

/-- A point of a ribbon in the open cube is a point of the figure with the colour of the ribbon. -/
theorem CobordismGraph.exists_mem_figure_of_strand {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} (G : CobordismGraph (S := S) (S' := S') W)
    {r : Fin G.diagram.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : G.diagram.strand r s ∈ openCube) :
    ∃ h, ∃ z ∈ G.figure.1, z.1 = G.chart h (G.diagram.strand r s) ∧
      z.2.2.2 = G.diagram.colouring.ribbon r := by
  have hr : (G.diagram.strand r s, (1 * outward (G.diagram.graph.dir r)) •
      deriv (G.diagram.strand r) s, (1 : ℝ) • G.diagram.framing r s +
      (0 : ℝ) • deriv (G.diagram.strand r) s, G.diagram.colouring.ribbon r) ∈
      G.diagram.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  exact ⟨⟨_, G.mem_nhd_of_mem_figure hr hc⟩, _, (G.mem_figure_fst_iff _).2 ⟨_, _, hr, hc, rfl⟩,
    rfl, rfl⟩

/-- The middle of a ribbon is in the open cube. -/
theorem strand_half_mem_openCube {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons) :
    D.strand r (1 / 2) ∈ openCube :=
  D.strand_mem_openCube r _ ⟨by norm_num, by norm_num⟩ fun e _ => by cases e <;> norm_num [level]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S S' : DecoratedSurface (BichromeColour C)}
  {W : BordismB S.surface S'.surface} {G₀ G₁ : CobordismGraph (S := S) (S' := S') W}

/-- **Bichrome graphs from their figures.** -/
theorem IsBichrome.of_figure (h₀ : IsBichrome i G₀.diagram)
    (hS : ∀ p ∈ S.marks, ∃ V, p.colour = blue V) (hS' : ∀ p ∈ S'.marks, ∃ V, p.colour = blue V)
    (hr : ∀ z ∈ G₁.figure.1, z.2.2.2 = red C ∨ ∃ V, z.2.2.2 = blue V)
    (hc : ∀ w ∈ G₁.figure.2,
      ((∀ z ∈ G₁.figure.1, z.1 ∈ range w.1 → ∃ V, z.2.2.2 = blue V) ∧
        ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app X) = f) ∨
      w ∈ G₀.figure.2 ∧ ∀ z, z.1 ∈ range w.1 → (z ∈ G₁.figure.1 ↔ z ∈ G₀.figure.1)) :
    IsBichrome i G₁.diagram := by
  refine ⟨fun r => ?_, fun b hb => ?_, fun c => ?_⟩
  · obtain ⟨-, z, hz, -, e⟩ := G₁.exists_mem_figure_of_strand (r := r)
      ⟨by norm_num, by norm_num⟩ (strand_half_mem_openCube _ r)
    exact e ▸ hr z hz
  · obtain ⟨top, a, ha, hcol, -⟩ := G₁.diagram.free_end b hb
    rw [hcol]
    cases top
    · obtain ⟨p, hp, _, he⟩ := G₁.bottom_end a ha
      exact (hS p hp).imp fun V => he.1.trans
    · obtain ⟨p, hp, _, he⟩ := G₁.top_end a ha
      exact (hS' p hp).imp fun V => he.1.trans
  · have hN := fun q (hq : q ∈ unitSquare) => G₁.plaque_mem_nhd_inter c hq
    have h : G₁.nhd.Nonempty := ⟨_, (hN 0 zero_mem_unitSquare).1⟩
    rcases hc (G₁.chart h ∘ unitSquare.domRestrict (G₁.diagram.plaque c),
      Arrow.mk (G₁.diagram.colouring.coupon c)) ((G₁.mem_figure_snd_iff _).2
        ⟨h, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩) with ⟨hb, hf⟩ | ⟨hw, hz⟩
    · refine .inl ⟨fun top b hb' => ?_, hf⟩
      obtain ⟨q, hq, e⟩ := exists_strand_eq_plaque hb'
      obtain ⟨_, z, hz, hz', e'⟩ :=
        G₁.exists_mem_figure_of_strand (Diagram.level_mem b.2) (e ▸ (hN q hq).2)
      exact e' ▸ hb z hz ⟨⟨q, hq⟩, (hz'.trans (congrArg _ e)).symm⟩
    · obtain ⟨h', _, ⟨c', rfl⟩, hf, hs⟩ := (G₀.mem_figure_snd_iff _).1 hw
      refine h₀.coupon_congr hf fun top => G₀.map_legs_eq_of_isSameCoupon hN
        ((G₁.injOn_chart h).mono inter_subset_left)
        (fun q hq => G₁.mdifferentiableAt_chart h (hN q hq).1)
        (fun q hq y hy => (hz y ⟨⟨q, hq⟩, hy.symm⟩).symm.trans ?_) hs top
      exact (G₁.mem_figure_fst_iff y).trans ⟨fun ⟨_, z, hz, hz', e⟩ =>
        ⟨z, hz, ⟨G₁.mem_nhd_of_mem_figure hz hz', hz'⟩, e⟩, fun ⟨z, hz, hz', e⟩ =>
        ⟨h, z, hz, hz'.2, e⟩⟩

end DGGPR

end

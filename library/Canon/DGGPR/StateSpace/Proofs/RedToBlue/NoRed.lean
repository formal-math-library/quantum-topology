import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Kinds
import Canon.Lemmas.DGGPR.Bichrome.BlueLift

/-!
# Bichrome cobordisms without red edges

## Main results

* `DGGPR.BichromeCobordism.exists_blue`: they are blue.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open LatticeConjectures.Skein (mapFigure)
open DefectTQFT.RT

noncomputable section

universe v u

namespace DGGPR

open BichromeColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S S' : DecoratedSurface C} (M : BichromeCobordism i S S')

/-- **A bichrome cobordism without red edges is blue.** -/
theorem BichromeCobordism.exists_blue (h : M.redPart = ∅) :
    ∃ N : DecoratedCobordism S S', M.toDecorated.IsDiffeomorphic N.blue := by
  have hr : ∀ r, M.toDecorated.graph.diagram.colouring.ribbon r ≠ red C := fun r hr => by
    obtain ⟨_, z, hz, -, e⟩ := M.toDecorated.graph.exists_mem_figure_of_strand (r := r)
      ⟨by norm_num, by norm_num⟩ (strand_half_mem_openCube _ r)
    exact h.subset ⟨z, hz, e.trans hr, .inl rfl⟩
  have hS : ∀ S : DecoratedSurface C, S.marks =
      Recolour.mark ((evaluation (Discrete C) C).obj ⟨𝟙_ C⟩) '' S.blue.marks := fun S =>
    ((image_image (Recolour.mark ((evaluation (Discrete C) C).obj ⟨𝟙_ C⟩)) MarkedPoint.blue
      S.marks).trans (image_id' S.marks)).symm
  let N : DecoratedCobordism S S' :=
    Recolour.cobordism (isStrictOnObjects_evaluation (𝟙_ C)) M.toDecorated (hS S) (hS S')
  refine ⟨N, Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, rfl⟩
  have hfig : N.blue.graph.figure = BordismFigure.blue
      (mapFigure ((evaluation (Discrete C) C).obj ⟨𝟙_ C⟩) M.toDecorated.graph.figure) :=
    N.graph.figure_blue.trans (congrArg BordismFigure.blue
      (Recolour.figure_graph (isStrictOnObjects_evaluation (𝟙_ C)) M.toDecorated.graph
        (hA := hS S) (hB := hS S')))
  refine (BordismFigure.map_id_eq _).trans (Eq.trans ?_ hfig.symm)
  refine Prod.ext ?_ ?_
  · refine (((image_image _ _ _).trans (image_congr fun z hz => ?_)).trans (image_id _)).symm
    obtain ⟨V, hV⟩ := (M.isBichrome.colour_figure hz).resolve_left fun e => h.subset
      ⟨z, hz, e, .inl rfl⟩
    obtain ⟨x, τ, ν, c⟩ := z
    obtain rfl : c = blue V := hV
    rfl
  · refine (((image_image _ _ _).trans (image_congr fun w hw => ?_)).trans (image_id _)).symm
    obtain ⟨_, _, ⟨c, rfl⟩, e, -⟩ := (M.toDecorated.graph.mem_figure_snd_iff w).1 hw
    refine Prod.ext rfl (discreteArrow_ext fun X => ?_)
    rcases M.isBichrome.coupon c with ⟨-, f, hf⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact (congrArg (fun g : Arrow (BichromeColour C) => Arrow.mk (g.hom.app ⟨𝟙_ C⟩)) e).trans
        ((hf _).trans ((hf X).symm.trans (congrArg (fun g : Arrow (BichromeColour C) =>
          Arrow.mk (g.hom.app X)) e).symm))
    all_goals
      obtain ⟨b, -, h2⟩ := List.mem_map.1 (h.symm ▸ List.mem_cons_self)
      exact (hr _ (congrArg Prod.fst h2)).elim

end DGGPR

end

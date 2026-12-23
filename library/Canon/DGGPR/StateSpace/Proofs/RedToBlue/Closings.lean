import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Glue
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.Turn
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar

/-!
# Fillings and cofillings turn blue

When the values of closed bichrome cobordisms do not see that one red cycle turns blue, the values
of composites do not see that all red cycles of one of the two cobordisms turn blue.

## Main results

* `DGGPR.BichromeCobordism.exists_blue_cofilling`, `DGGPR.BichromeCobordism.exists_blue_filling`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Manifold

noncomputable section

universe w v u

namespace DGGPR

open BichromeColour

/-- **An edge begins at each incoming marked point.** -/
theorem CobordismGraph.exists_mem_figure_of_mark {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (G : CobordismGraph (S := S) (S' := S') W) {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    ∃ z ∈ G.figure.1, z.1 ∈ connectedComponent (W.inEnd p.pt) ∧ z.2.2.2 = p.colour := by
  obtain ⟨ε, hε, -, hfig, -⟩ := G.exists_isStraightBelow_inCollar
  have hv : -outward false * (ε / 2) ∈ Ioo 0 ε := by
    constructor <;> simp [outward] <;> linarith
  refine ⟨_, (hfig.superset (mem_ribbonsOver_iff.2 ⟨p, hp, ε / 2, hv, 1, one_pos, 1, one_pos, 0,
    rfl⟩)).1, ?_, rfl⟩
  have hc : Continuous fun t : ℝ => collarLine W.inCollar false (t, p.pt) :=
    W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
      ((continuous_halfLineMk.comp (continuous_const.mul continuous_id)).prodMk continuous_const)
  refine (isPreconnected_Icc.image _ hc.continuousOn).subset_connectedComponent
    ⟨0, ⟨le_rfl, (half_pos hε).le⟩, ?_⟩ ⟨ε / 2, ⟨(half_pos hε).le, le_rfl⟩, rfl⟩
  exact congrArg (fun t => W.inCollar (halfLineMk t, p.pt)) (mul_zero _)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S S' : DecoratedSurface C}

namespace BichromeCobordism

/-- An admissible bichrome cobordism from a surface with projective points has projective edges. -/
theorem IsAdmissible.hasProjectiveEdges {M : BichromeCobordism i S S'} (hM : M.IsAdmissible)
    (hS : Spanning.HasProjectivePoints S) : M.HasProjectiveEdges := by
  intro x
  by_cases h : Disjoint (connectedComponent x) (range M.toDecorated.toBordismB.inEnd)
  · exact hM x h
  obtain ⟨_, hy, u, rfl⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨p, hp, hpu, hP⟩ := hS u
  obtain ⟨z, hz, hc, e⟩ := M.toDecorated.graph.exists_mem_figure_of_mark (mem_image_of_mem _ hp)
  have hpx := M.toDecorated.toBordismB.inEnd.continuous.mapsTo_connectedComponent u hpu
  exact ⟨z, hz, ((connectedComponent_eq hy).trans (connectedComponent_eq hpx)).superset hc,
    p.colour, hP, e⟩

/-- A bichrome cobordism with projective edges is admissible. -/
theorem HasProjectiveEdges.isAdmissible {M : BichromeCobordism i S S'}
    (hM : M.HasProjectiveEdges) : M.IsAdmissible :=
  fun x _ => hM x

variable [Nontrivial C] {k : Type w}
  {Z : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty → k}
  (hZ : ∀ X X', X.toDecorated.IsDiffeomorphic X'.toDecorated → Z X = Z X')
  (hturn : ∀ V, Projective V → ∃ (P : C)
    (E : RibbonDiagramB (LabelColour (Fin 2) C) (turnRow V) (turnRow V)),
    (∀ z ∈ (Spanning.columnFigure E).1, z.2.2.2 = LabelColour.red C 0 ∨
      ∃ V, z.2.2.2 = LabelColour.blue V) ∧
    (∀ w ∈ E.figure.2, ∃ f : Arrow C, ∀ X, Arrow.mk (w.2.hom.app ⟨![P, X]⟩) = f) ∧
    ∀ X X' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → IsTurn P ![.id _, E] X X' →
        Z X = Z X')
include hZ hturn

/-- **Cofillings turn blue.** -/
theorem exists_blue_cofilling {S : DecoratedSurface C} (hS : Spanning.HasProjectivePoints S)
    {M : BichromeCobordism i S DecoratedSurface.empty} (hM : M.IsAdmissible) :
    ∃ Y : DecoratedCobordism S DecoratedSurface.empty, Y.IsAdmissible ∧
      ∀ (N : BichromeCobordism i DecoratedSurface.empty S)
        (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
        N.IsAdmissible → N.toDecorated.IsGluing M.toDecorated X.toDecorated →
          N.toDecorated.IsGluing Y.blue X'.toDecorated → Z X = Z X' := by
  obtain ⟨Y, hY, h⟩ := exists_blue_of_isTurn
    (r := fun M M' => ∀ (N : BichromeCobordism i DecoratedSurface.empty S)
      (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      N.IsAdmissible → N.toDecorated.IsGluing M.toDecorated X.toDecorated →
        N.toDecorated.IsGluing M'.toDecorated X'.toDecorated → Z X = Z X')
    (fun M M' h N X X' _ h₀ h₁ => hZ _ _
      (h₀.isDiffeomorphic_congr (DecoratedCobordism.isDiffeomorphic_refl _) h h₁))
    (fun M M' M'' h h' N X X'' hN h₀ h₂ =>
      have ⟨X', h₁⟩ := N.exists_isGluing M'
      (h N X X' hN h₀ h₁).trans (h' N X' X'' hN h₁ h₂))
    (fun V hV => have ⟨P, E, hE, hE', h⟩ := hturn V hV
      ⟨P, E, hE, hE', fun M M' hM hM' hMM' N X X' hN h₀ h₁ => h X X'
        (hN.of_isGluing hM.isAdmissible h₀) (hN.of_isGluing hM'.isAdmissible h₁)
        (hMM'.glue_right h₀ h₁)⟩) (hM.hasProjectiveEdges hS)
  exact ⟨Y, isAdmissible_ofBlue_iff.1 hY.isAdmissible, h⟩

/-- **Fillings turn blue.** -/
theorem exists_blue_filling {S : DecoratedSurface C}
    {M : BichromeCobordism i DecoratedSurface.empty S} (hM : M.IsAdmissible) :
    ∃ Y : DecoratedCobordism DecoratedSurface.empty S, Y.IsAdmissible ∧
      ∀ (N : BichromeCobordism i S DecoratedSurface.empty)
        (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
        N.IsAdmissible → M.toDecorated.IsGluing N.toDecorated X.toDecorated →
          Y.blue.IsGluing N.toDecorated X'.toDecorated → Z X = Z X' := by
  obtain ⟨Y, hY, h⟩ := exists_blue_of_isTurn
    (r := fun M M' => ∀ (N : BichromeCobordism i S DecoratedSurface.empty)
      (X X' : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty),
      N.IsAdmissible → M.toDecorated.IsGluing N.toDecorated X.toDecorated →
        M'.toDecorated.IsGluing N.toDecorated X'.toDecorated → Z X = Z X')
    (fun M M' h N X X' _ h₀ h₁ => hZ _ _
      (h₀.isDiffeomorphic_congr h (DecoratedCobordism.isDiffeomorphic_refl _) h₁))
    (fun M M' M'' h h' N X X'' hN h₀ h₂ =>
      have ⟨X', h₁⟩ := M'.exists_isGluing N
      (h N X X' hN h₀ h₁).trans (h' N X' X'' hN h₁ h₂))
    (fun V hV => have ⟨P, E, hE, hE', h⟩ := hturn V hV
      ⟨P, E, hE, hE', fun M M' hM hM' hMM' N X X' hN h₀ h₁ => h X X'
        (hM.isAdmissible.of_isGluing hN h₀) (hM'.isAdmissible.of_isGluing hN h₁)
        (hMM'.glue_left h₀ h₁)⟩) (hM.hasProjectiveEdges fun x => isEmptyElim x)
  exact ⟨Y, isAdmissible_ofBlue_iff.1 hY.isAdmissible, h⟩

end BichromeCobordism

end DGGPR

end

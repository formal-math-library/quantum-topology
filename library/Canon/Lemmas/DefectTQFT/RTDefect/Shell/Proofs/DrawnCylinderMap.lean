/-
The map of a drawn cylinder in a Reshetikhin–Turaev theory.
-/
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.DrawnCylinderHeights
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.DrawnCylinderUnique

/-!
# The map of a drawn cylinder

A cylinder over a sphere with a drawing, whose inner end is read through a diffeomorphism, is the
cylinder with the same drawing followed by the mapping cylinder of the diffeomorphism.  So a
Reshetikhin–Turaev theory assigns to it the composite of their maps.

## Main results

* `CGP.IsCylinderMap.relabelOut`: a cylinder whose outer end is read through a diffeomorphism.
* `DefectTQFT.RTDefect.IsDrawnCylinder.relabelOut`: the same for a cylinder with a drawing.
* `DefectTQFT.RTDefect.IsDrawnCylinder.map_eq`: **the map of a drawn cylinder.**
-/

open BordismPresentation.ModularFunctor CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe v u

/-- A cylinder whose outer end is read through a diffeomorphism. -/
theorem CGP.IsCylinderMap.relabelOut {m : ℕ} {L M N : BordismB.ClosedOrientedManifold m}
    {W : BordismB L M} {f : L.carrier → M.carrier}
    {ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier)}
    (h : CGP.IsCylinderMap W f ψ) (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hg : M.orientation.Preserves N.orientation g) :
    CGP.IsCylinderMap (W.relabelOut g hg) (g ∘ f)
      (ψ.trans ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr g)) := by
  obtain ⟨ho, ε, hε, hin, hout⟩ := h
  refine ⟨?_, ε, hε, fun p hp => ⟨(hin p hp).1, congrArg g (hin p hp).2⟩,
    fun p hp => ⟨(hout (p.1, g.symm p.2) hp).1,
      (congrArg g (hout (p.1, g.symm p.2) hp).2).trans (g.apply_symm_apply p.2)⟩⟩
  exact ho.diffeomorph_trans ((Manifold.Orientation.Preserves.id _).prodMap hg mdifferentiable_id
    (g.mdifferentiable (by simp)))

namespace DefectTQFT.RTDefect

section Relabel

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {Y Y' : FreeMonoidalCategory (B × Bool)} {S T : DecoratedSurface B} {e : RibbonDiagramB B Y Y'}

/-- A drawn cylinder whose outer end is read through an isomorphism. -/
theorem IsDrawnCylinder.relabelOut
    {g : (faceSphere (RibbonDiagramB.boundary Y)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {W : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary Y)) S}
    (h : IsDrawnCylinder e g W) (G : SurfaceIso S T) :
    IsDrawnCylinder e (g.trans G.toDiffeomorph) (W.relabelOut G) := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  refine ⟨_, hψ.relabelOut G.toDiffeomorph G.preserves, Eq.trans hfig ?_, hw⟩
  exact congrArg (fun c => Figure.image (𝓡∂ (2 + 1)) c _) (funext fun p =>
    congrArg (fun x => ψ.symm (_, x)) (G.toDiffeomorph.symm_apply_apply _).symm)

end Relabel

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r)
  {X Y : FreeMonoidalCategory (C × Bool)} {S : DecoratedSurface C}

/-- **The map of a drawn cylinder**: that of the drawing, then that of the diffeomorphism through
which the end is read. -/
theorem IsDrawnCylinder.map_eq {e : RibbonDiagramB C X Y}
    {G : SurfaceIso (faceSphere (RibbonDiagramB.boundary Y)) S}
    {W : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary X)) S}
    (hW : IsDrawnCylinder e G.toDiffeomorph W)
    {A : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary Y)) S}
    (hA : A.IsMappingCylinder G.toDiffeomorph) :
    Z.map W = Z.map (drawnCylinder e) ≫ Z.map A := by
  rw [MappingCylinder.map_eq_operator Z.isGraphTQFT.1 hA, ← MappingCylinder.map_relabelOut]
  exact Z.isGraphTQFT.1.map_congr _ _
    (hW.isDiffeomorphic ((isDrawnCylinder_drawnCylinder e).relabelOut G))

end DefectTQFT.RTDefect

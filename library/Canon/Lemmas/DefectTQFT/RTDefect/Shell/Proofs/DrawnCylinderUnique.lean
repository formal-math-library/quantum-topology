/-
Two cylinders with one drawing are diffeomorphic.
-/
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.Ribbonisation
import Canon.Lemmas.RibbonGraph.DrawingFigure

/-!
# Drawn cylinders are unique

A cylinder over the sphere is determined by the drawing in it and the map through which its inner
end is read.

## Main results

* `DefectTQFT.RTDefect.IsDrawnCylinder.isDiffeomorphic`.
-/

open BordismPresentation.ModularFunctor CategoryTheory DGGPR MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

universe v u

namespace DefectTQFT.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {Y Y' : FreeMonoidalCategory (B × Bool)} {S : DecoratedSurface B} {e : RibbonDiagramB B Y Y'}
  {g : (faceSphere (RibbonDiagramB.boundary Y)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  {W W' : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary Y)) S}

/-- **Drawn cylinders are unique** up to diffeomorphism. -/
theorem IsDrawnCylinder.isDiffeomorphic (h : IsDrawnCylinder e g W) (h' : IsDrawnCylinder e g W') :
    W.IsDiffeomorphic W' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  obtain ⟨ψ', hψ', hfig', hw'⟩ := h'
  refine ⟨ψ.trans ψ'.symm, hψ.isBordismEquiv hψ', ?_, hw.trans hw'.symm⟩
  rw [hfig, hfig']
  refine (Figure.image_diffeomorph_comp _ (ψ.trans ψ'.symm) _).symm.trans ?_
  exact congrArg (fun c => Figure.image (𝓡∂ (2 + 1)) c _)
    (funext fun p => congrArg ψ'.symm (ψ.apply_symm_apply _))

end DefectTQFT.RTDefect

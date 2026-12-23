/-
Regular systems in bordisms between empty surfaces and the maps of their dual graphs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.InnerFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap

/-!
# Graph maps of regular systems

A homeomorphism keeps a system of tetrahedra glued, and a regular system without free faces in a
bordism between empty surfaces gives the map of its dual graph.

* `DefectTQFT.TetraSystem.IsGlued.map`: glued systems along homeomorphisms.
* `DefectTQFT.TetraSystem.IsRegular.isGraphMap_of_isEmpty`: graph maps of regular systems.
-/

open CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff

universe w'' v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B B' : Set W}

/-- A homeomorphism keeps a system glued. -/
theorem IsGlued.map {T : TetraSystem W B} (hT : T.IsGlued) (e : W ≃ₜ W) (he : e '' B = B') :
    (T.map e he).IsGlued :=
  fun x y h => hT x y (e.injective h)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w''} [Field k] {obj : DecoratedSurface C → ModuleCat.{w''} k}

/-- **A regular system in a bordism between empty surfaces gives the map of its dual graph.** -/
theorem IsRegular.isGraphMap_of_isEmpty {S S' : DecoratedSurface C}
    {V : BordismB S.surface S'.surface} [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier]
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hT : T.IsRegular)
    (hfree : ∀ a, T.mate a ≠ none)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (d : T.DualData C) (n : ℤ) :
    d.MarksMatch ∧ ∃ Γ : CobordismGraph (S := S) (S' := S') V,
      Γ.figure = d.innerFigure ∧ d.IsGraphMap map n (map ⟨V, Γ, n⟩) := by
  have hd : d.MarksMatch :=
    ⟨fun a ha => absurd ha (hfree a), fun p _ => isEmptyElim p.pt, fun p _ => isEmptyElim p.pt⟩
  obtain ⟨Γ, hΓ, -⟩ := (d.ribbons hT hd).exists_cobordismGraph
  refine ⟨hd, Γ, hΓ.trans (d.figure_ribbons hT hd), Homeomorph.refl _, Set.image_id _,
    fun _ y => y, fun _ y => y, hT, hd, Γ, IsSmoothingTrack.refl S,
    IsSmoothingTrack.refl S', fun _ => rfl, fun _ => rfl, hΓ, rfl⟩

end DefectTQFT.TetraSystem

end

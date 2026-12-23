/-
Vertical ribbons and gluings when marked points change within their rays.
-/
import Canon.Lemmas.DefectTQFT.RT.Rays

/-!
# Vertical ribbons and gluings read through a diffeomorphism

## Main results

* `DefectTQFT.MappingCylinder.verticalFigure_rayTarget`: ribbons read through a diffeomorphism.
* `DefectTQFT.MappingCylinder.isGluing_reframe_middle`: gluings see rays only.
-/

open CategoryTheory DGGPR Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} [Category.{v} C]

/-- The vertical ribbons over the carried marked points are those over the marked points, read
through the diffeomorphism. -/
theorem verticalFigure_rayTarget {S S' : DecoratedSurface C}
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (j : ℝ → S'.surface.carrier → X)
    (hj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y, MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) y) :
    verticalFigure (rayTarget S' g) j = verticalFigure S fun t x => j t (g x) := by
  have key : ∀ (p : MarkedPoint C S.surface), ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ a b c : ℝ,
      ((⟨j τ (g p.pt), (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (g p.pt)) τ 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j τ) (g p.pt) (mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (g p.pt)) τ 1, p.colour⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) =
      ⟨j τ (g p.pt), (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (g p.pt)) τ 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j τ (g x)) p.pt p.vec +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (g p.pt)) τ 1, p.colour⟩ := by
    intro p τ hτ a b c
    have h : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j τ (g x)) p.pt p.vec =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j τ) (g p.pt) (mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec) :=
      mfderiv_comp_apply (g := j τ) p.pt (hj τ hτ _) (g.mdifferentiable (by simp) _) p.vec
    rw [h]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨_, ⟨p, hp, rfl⟩, τ, hτ, a, ha, b, hb, c, rfl⟩
    exact ⟨p, hp, τ, hτ, a, ha, b, hb, c, key p τ hτ a b c⟩
  · rintro ⟨p, hp, τ, hτ, a, ha, b, hb, c, rfl⟩
    exact ⟨MarkedPoint.map g p, mem_image_of_mem _ hp, τ, hτ, a, ha, b, hb, c,
      (key p τ hτ a b c).symm⟩

/-- Gluings stay gluings when the marked points of the middle surface change within their rays. -/
theorem isGluing_reframe_middle [MonoidalCategory C] [RightRigidCategory C]
    {R S T : DecoratedSurface C} {m : Set (MarkedPoint C S.surface)} (hfin : m.Finite)
    (hinj : InjOn MarkedPoint.pt m) (h : SameRays S.marks m) {A : DecoratedCobordism R S}
    {M : DecoratedCobordism S T} {X : DecoratedCobordism R T} (hX : A.IsGluing M X) :
    (reframeOut A hfin hinj h).IsGluing (reframeIn M hfin hinj h) X := by
  obtain ⟨j₁, j₂, hglue, hsupp, hfig, hcoup, hw⟩ := hX
  refine ⟨j₁, j₂, hglue, ?_, ?_, ?_, hw⟩
  · rw [support_reframeOut, support_reframeIn]
    exact hsupp
  · rw [figure_reframeOut, figure_reframeIn]
    exact hfig
  · rw [figure_reframeOut, figure_reframeIn]
    exact hcoup

end DefectTQFT.MappingCylinder

end

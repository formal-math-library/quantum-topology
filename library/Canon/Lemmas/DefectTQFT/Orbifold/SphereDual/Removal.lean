/-
Ribbonisations of foams, from graphs along the dual of a triangulation.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Networks
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Shows
import Canon.Lemmas.DefectTQFT.Orbifold.Triangles

/-!
# Ribbonisations of foams in the 3-sphere

The foam dual to the boundary of the 4-simplex has ribbonisations, with any labels.

## Main results

* `DefectTQFT.SphereDual.exists_isRibbonisation`: ribbonisations of foams in the 3-sphere.
* `DefectTQFT.SphereDual.exists_isRibbonisation_pointLabel`: the one with the labels of the datum.
-/

open scoped Manifold
open BordismB RibbonGraphB Set CategoryTheory MonoidalCategory DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe w v u

namespace DefectTQFT.SphereDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- **The foam dual to the boundary of the 4-simplex has ribbonisations**, with any labels `m` of
the lines and `γ` of the points of the discs and any fitting labels `f` of the other points. -/
theorem exists_isRibbonisation (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (m : SphereModel.bordism.toTriangulation.Simplex 2 → D.LineLabel)
    (γ : SphereModel.bordism.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun i => (m (s.face i)).1) ⟶
        tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun i => (m (s.face i)).1)) :
    ∃ G : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2),
      D.IsRibbonisation (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism m γ
        (fun s => Arrow.mk (f s)) G := by
  obtain ⟨G₀, line, point, hs, hm, ha⟩ := exists_isAlongDual_of_colours A A' (fun F => (m F).1) f
  exact exists_isRibbonisation_of_isAlongDual D (R := emptySurface A) (R' := emptySurface A') γ hs
    hm ha

/-- The labels of the points of the foam are morphisms between the products of the lines there. -/
theorem exists_mk_eq_pointLabel (s : SphereModel.bordism.toTriangulation.Simplex 3) :
    ∃ f : tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun _ => D.T) ⟶
      tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun _ => D.T),
      Arrow.mk f = D.pointLabel SphereModel.bordism s := by
  unfold pointLabel
  rcases Int.units_eq_one_or (SphereModel.bordism.sign s) with h | h <;> rw [h]
  exacts [⟨D.alpha, rfl⟩, ⟨D.alphaBar, rfl⟩]

/-- **The foam of a datum dual to the boundary of the 4-simplex has ribbonisations.** -/
theorem exists_isRibbonisation_pointLabel
    (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface)) :
    ∃ G : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2),
      D.IsRibbonisation (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism
        (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel SphereModel.bordism)
        (D.pointLabel SphereModel.bordism) G := by
  choose f hf using exists_mk_eq_pointLabel D
  have key := exists_isRibbonisation D A A' (fun _ => ⟨D.T, D.bimodule⟩)
    (D.discLabel SphereModel.bordism) f
  rwa [funext hf] at key

end DefectTQFT.SphereDual

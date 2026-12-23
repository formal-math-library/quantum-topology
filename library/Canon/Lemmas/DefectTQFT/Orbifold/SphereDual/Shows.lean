/-
Expressions in place of the lines of a ribbon graph in the 3-sphere.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Along
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.ShowsLines
import Canon.Lemmas.FurtherTheory.Ribbonisation.Balls
import Canon.Lemmas.FurtherTheory.Ribbonisation.ShowsIn
import Canon.Lemmas.RibbonDiagram.LineWeight
import Canon.Lemmas.RibbonGraph.FamilyPieces
import Canon.Lemmas.Skein.RibbonSkein.Isotopy

/-!
# Expressions in place of lines

In a ball about a point of every line of a ribbon graph any expression can take the place of the
piece of the line there. So the lines dual to the triangles of the boundary of the 4-simplex can be
given any coupons.

## Main results

* `DefectTQFT.SphereDual.exists_isAlongDual_inSphere_of_colours`: the dual lines and points in the
  3-sphere.
* `DefectTQFT.SphereDual.exists_isAlongDual_showsIn`: expressions in place of these lines.
-/

open scoped Manifold
open BordismB RibbonGraphB Set CategoryTheory MonoidalCategory DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace DefectTQFT.SphereDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The lines and points dual to the boundary of the 4-simplex**, with any colours `M` of the
lines and any fitting labels `f` of the points, form a graph drawn in one chart. -/
theorem exists_isAlongDual_inSphere_of_colours
    (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (M : SphereModel.bordism.toTriangulation.Simplex 2 → C)
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun i => M (s.face i)) ⟶
        tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun i => M (s.face i))) :
    ∃ (K : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (line : Fin K.graph.ribbons ≃ SphereModel.bordism.toTriangulation.Simplex 2)
      (point : Fin K.graph.coupons ≃ SphereModel.bordism.toTriangulation.Simplex 3),
      IsAlongDual (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism
        (inSphere A A' K) line point ∧
      (∀ ρ, K.colouring.ribbon ρ = M (line ρ)) ∧
      ∀ c, Arrow.mk (K.colouring.coupon c) = Arrow.mk (f (point c)) := by
  have hx : ∀ (s : SphereModel.bordism.toTriangulation.Simplex 3) (l : List (Fin 4)),
      (l.map s.face).filterMap (fun F => some (M F)) = l.map fun i => M (s.face i) :=
    fun s l => by rw [List.filterMap_map, ← List.filterMap_eq_map]; rfl
  obtain ⟨K, line, point, hs, hm, hr, ha⟩ := exists_isAlongDual_inSphere (fun F => some (M F)) A A'
    fun s => eqToHom (congrArg tensorList (hx s _)) ≫ f s ≫
      eqToHom (congrArg tensorList (hx s _)).symm
  have key : ∀ {X Y X' Y' : C} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    rintro X Y _ _ rfl rfl g
    simp
  exact ⟨K, Equiv.ofBijective line ⟨line.injective, fun F =>
    by_contra fun h => Option.some_ne_none _ (hr F h)⟩, point, hs,
    fun ρ => (Option.some_injective _ (hm ρ)).symm, fun c => (ha c).trans (key _ _ _)⟩

/-- The same without the chart. -/
theorem exists_isAlongDual_of_colours
    (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (M : SphereModel.bordism.toTriangulation.Simplex 2 → C)
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun i => M (s.face i)) ⟶
        tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun i => M (s.face i))) :
    ∃ (G : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2))
      (line : Fin G.diagram.graph.ribbons ≃ SphereModel.bordism.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ SphereModel.bordism.toTriangulation.Simplex 3),
      IsAlongDual (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism G line point ∧
      (∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (f (point c)) :=
  let ⟨K, line, point, h⟩ := exists_isAlongDual_inSphere_of_colours A A' M f
  ⟨inSphere A A' K, line, point, h⟩

/-- **Expressions in place of the dual lines in the 3-sphere.** In the graph of the lines and points
dual to the boundary of the 4-simplex any expression can take the place of each line in a ball about
one of its points. -/
theorem exists_isAlongDual_showsIn (A A' : Set (DGGPR.MarkedPoint C ExtendedSurface.empty.surface))
    (M : SphereModel.bordism.toTriangulation.Simplex 2 → C)
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList ((legFaces (SphereModel.bordism.sign s) false).map fun i => M (s.face i)) ⟶
        tensorList ((legFaces (SphereModel.bordism.sign s) true).map fun i => M (s.face i)))
    (P : ∀ F, RibbonDiagramB C (FreeMonoidalCategory.of (M F, true))
      (FreeMonoidalCategory.of (M F, true))) :
    ∃ (G₀ : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2))
      (line : Fin G₀.diagram.graph.ribbons ≃ SphereModel.bordism.toTriangulation.Simplex 2)
      (point : Fin G₀.diagram.graph.coupons ≃ SphereModel.bordism.toTriangulation.Simplex 3)
      (β : SphereModel.bordism.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier)
      (G : DGGPR.CobordismGraph (S := emptySurface A) (S' := emptySurface A') (BordismB.sphere 2)),
      let ball := fun F => β F '' Icc 0 1
      IsAlongDual (R := emptySurface A) (R' := emptySurface A') SphereModel.bordism G₀ line point ∧
      (∀ ρ, G₀.diagram.colouring.ribbon ρ = M (line ρ)) ∧
      (∀ c, Arrow.mk (G₀.diagram.colouring.coupon c) = Arrow.mk (f (point c))) ∧
      (∀ F, IsOrientedCube (BordismB.sphere 2).orientation (β F) ∧
        (∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G₀.diagram.strand (line.symm F) u ∈ openCube ∧
          G₀.chart h (G₀.diagram.strand (line.symm F) u) ∈ ball F) ∧
        ManifoldFigure.part G₀.figure (ball F) = Figure.image (𝓡∂ (2 + 1)) (β F)
          (RibbonDiagramB.id (FreeMonoidalCategory.of (M F, true))).figure ∧
        ManifoldFigure.part G.figure (ball F) = Figure.image (𝓡∂ (2 + 1)) (β F)
          ((RibbonDiagramB.id _).comp ((P F).comp (RibbonDiagramB.id _))).figure) ∧
      Pairwise (Function.onFun Disjoint ball) ∧
      ManifoldFigure.part G.figure (⋃ F, ball F)ᶜ = ManifoldFigure.part G₀.figure (⋃ F, ball F)ᶜ ∧
      ∀ w ∈ G.figure.2, (∃ s, Arrow.mk (f s) = w.2) ∨ ∃ F, ∃ v ∈ (P F).figure.2, v.2 = w.2 := by
  obtain ⟨G₀, line, point, hs, hm, ha⟩ := exists_isAlongDual_of_colours A A' M f
  obtain ⟨β, G, -, h1, h2, h3, h4⟩ := exists_showsIn_lines (R := emptySurface A)
    (R' := emptySurface A') G₀ line hm P
  exact ⟨G₀, line, point, β, G, hs, hm, ha, h1, h2, h3, fun w hw => (h4 w hw).imp_left
    fun ⟨c, hc⟩ => ⟨_, (ha c).symm.trans hc⟩⟩

end DefectTQFT.SphereDual

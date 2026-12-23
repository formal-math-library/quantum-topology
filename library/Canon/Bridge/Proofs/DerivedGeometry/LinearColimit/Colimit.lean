import Canon.Bridge.Proofs.DerivedGeometry.LinearColimit.Comparison

/-!
# The complex of a diagram of modules is its colimit

The cocone of the normalised complex of a diagram of modules is a colimit in the
infinity-category of modules, as the maps out of the complex are the cocones with their targets
as vertices.

## Main results

* `DerivedGeometry.isColimitCocone_diagramComplexCocone`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k] {𝔄 : Type} [Category.{u} 𝔄] {K : SSet.{u}}
  (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The normalised complex of a diagram of modules is its colimit. -/
theorem isColimitCocone_diagramComplexCocone :
    IsColimitCocone (diagramComplexCocone p W).cylinder
      (CoherentNerve.vertexOf (C := (semifreeModules (groundSemifree k)).Obj)
        (diagramComplex p W)) := by
  refine CoherentNerve.StrictCocone.isColimitCocone_cylinder (diagramComplexCocone p W)
    fun S => ?_
  let M : (semifreeModules (groundSemifree k)).Obj := diagramComplex p W
  have h := map_complexToCoconesApp p W S (C := Over.mk (𝟙 K)) (diagramComplexCocone p W)
    (mapSpaceIso M S).hom fun m f =>
      congrArg (fun g => CoherentNerve.StrictCocone.prismCylinder
        ((diagramComplexCocone p W).postcompPrism g))
          (toMapSimplex_injective (toMapSimplex_simplexOfLevelHom (toMapSimplex f)))
  exact h ▸ (HigherCat.isWeakEquivalence_of_isIso
    (SSet.uliftFunctor.{u + 1, u}.map (mapSpaceIso M S).hom)).comp
      (isWeakEquivalence_complexToCocones p W S (Over.mk (𝟙 K)))

end DerivedGeometry

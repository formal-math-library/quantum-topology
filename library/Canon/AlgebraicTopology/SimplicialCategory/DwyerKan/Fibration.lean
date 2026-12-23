import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.AlgebraicTopology.Quasicategory.InnerFibration

universe v u₁ u₂

open CategoryTheory HomotopicalAlgebra

namespace CategoryTheory

open SimplicialCategory

variable {C : Type u₁} [EnrichedCategory SSet.{v} C] {D : Type u₂} [EnrichedCategory SSet.{v} D]

open SSet.modelCategoryQuillen in
/-- A simplicial functor `F : C → D` is a *fibration* of simplicial categories (a Dwyer–Kan
fibration, a fibration in the Bergner model structure) if (i) the functor
`π₀ F : π₀ C ⥤ π₀ D` of homotopy categories is an isofibration, and (ii) for all objects `x, y`
of `C` the map of mapping spaces `C(x, y) → D(Fx, Fy)` is a Kan fibration of simplicial sets.
The model structure itself is not built; this is the class of functors that the source
describes.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
Catalogue: ht-prop-fibrations-in-the-bergner-model-structure. -/
structure EnrichedFunctor.IsDwyerKanFibration (F : EnrichedFunctor SSet.{v} C D) : Prop where
  /-- (i) `π₀ F : π₀ C ⥤ π₀ D` is an isofibration. -/
  isIsofibration : F.homotopyCategoryMap.IsIsofibration
  /-- (ii) Each map of mapping spaces `C(x, y) → D(Fx, Fy)` is a Kan fibration. -/
  fibration (X Y : C) : Fibration (F.map X Y)

end CategoryTheory

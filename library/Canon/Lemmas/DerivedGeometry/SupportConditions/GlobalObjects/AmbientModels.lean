import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelNerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ComponentMaps
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FromTargetRings
import Canon.Lemmas.InfinityCat.EquivalenceTransformationLift

/-!
# Models of the algebras of ambient levels

For a diagram of algebras on nonempty finite sets, the semifree resolutions give models on
injections, flat along them when the maps of algebras are flat.  For a diagram of discrete animated
algebras, these models of its algebras of components map invertibly to the diagram.

## Main definitions and results

* `DerivedGeometry.SupportConditions.levelModels`, `levelModelsProj`.
* `DerivedGeometry.SupportConditions.isFlatMap_levelModels_map`.
* `DerivedGeometry.SupportConditions.exists_componentsModel`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open DerivedGeometry.tuplePower (SmallIndex InjectiveIndex injectiveMaps)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

/-- The models on injections of a diagram of algebras. -/
abbrev levelModels (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) :
    InjectiveIndex.{u} ⥤ SemifreeAlgebraMaps k :=
  (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) ⋙ degreeZeroAlgebras k ⋙
    semifreeResolutionMaps k

/-- The models map to the algebras. -/
def levelModelsProj (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) :
    levelModels r ⋙ inducedFunctor _ ⟶
      (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) ⋙ degreeZeroAlgebras k where
  app s := resolutionProj
    ((degreeZeroAlgebras k).obj ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).obj s))
  naturality _ _ θ := resolutionMap_proj
    ((degreeZeroAlgebras k).map ((wideSubcategoryInclusion injectiveMaps.{u} ⋙ r).map θ))

/-- The models are models. -/
theorem isHomologyBijective_levelModelsProj (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k)
    (s : InjectiveIndex.{u}) : IsHomologyBijective ((levelModelsProj r).app s) :=
  isHomologyBijective_resolutionProj_discrete _

/-- The models of flat maps are flat. -/
theorem isFlatMap_levelModels_map (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k)
    (hflat : ∀ {a b : InjectiveIndex.{u}} (θ : a ⟶ b), (r.map θ.hom).hom.toRingHom.Flat)
    {a b : InjectiveIndex.{u}} (θ : a ⟶ b) :
    CommDGAlgCat.IsFlatMap ((levelModels r).map θ).hom := by
  change CommDGAlgCat.IsFlatMap (resolutionMap ((degreeZeroAlgebras k).map _))
  exact isFlatMap_resolutionMap_degreeZero _ (hflat θ)

/-- **The models of the components of discrete animated algebras** map to them invertibly. -/
theorem exists_componentsModel {J : Type (u + 1)} [SmallCategory J]
    (θ : nerve J ⟶ animatedAlgebras k)
    (hθ : ∀ z, animatedAlgebras.IsTruncated 0 (θ.app (op ⦋0⦌) z)) :
    ∃ P : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k,
      ι₀ ≫ P = CoherentNerve.nerveToCoherent ((componentAlgebras θ ⋙
        degreeZeroAlgebras k ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k) ≫
          toAnimated k ∧
      ι₁ ≫ P = θ ∧ IsInvertibleTransformation P := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Φ, hΦ⟩ := exists_piZeroReflection k
  obtain ⟨Ψ, hΨ⟩ := exists_discreteComparison k
  have h₁ : AreNaturallyEquivalent θ (nerveMap (componentAlgebras θ ⋙
      ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) := by
    have hι : liftDiscrete θ hθ ≫ (discreteObjects k).ι = θ := Subcomplex.lift_ι _ _
    have h := AreNaturallyEquivalent.comp_left ⟨Φ, hΦ⟩ (liftDiscrete θ hθ)
    rw [hι, reassoc_of% hι] at h
    rw [nerveMap_componentAlgebras]
    simpa using h
  have h₂ := AreNaturallyEquivalent.comp_left ⟨Ψ, hΨ⟩
    (nerveMap (componentAlgebras θ ⋙ ULiftHom.up.{u, u + 1, u + 1}))
  exact (h₁.trans h₂).symm

end DerivedGeometry.SupportConditions

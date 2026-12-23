import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath

/-!
# Homotopic maps of prestacks with different pullbacks of D-modules

Two points of the contractible groupoid on two objects are joined by a path, but a D-module may
take isomorphic and yet different values at them.  So D-modules have two different composite
pullbacks to the fibre product of the two points.

## Main results

* `DerivedGeometry.Prestack.TwistedDModules.dmodPullback_atBit_ne`: the pullbacks to the point.
* `DerivedGeometry.Prestack.TwistedDModules.dmodPullback_fst_ne_snd`: the pullbacks to the fibre
  product.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace DerivedGeometry.Prestack.TwistedDModules

open TwistedSheaf

/-- The path between the two points gives a map from the point to their fibre product. -/
theorem exists_pathPoint : ∃ t : point ℚ ⟶ fibreProduct (atBit true) (atBit false),
    t ≫ fibreProduct.fst (atBit true) (atBit false) = 𝟙 _ ∧
      t ≫ fibreProduct.snd (atBit true) (atBit false) = 𝟙 _ := by
  have h₀ : ι₀ ≫ pathHomotopy = (𝟙 (point ℚ).obj : _ ⟶ _).left ≫ (atBit true).hom.left :=
    ι₀_pathHomotopy.trans (Category.id_comp _).symm
  have h₁ : ι₁ ≫ pathHomotopy = (𝟙 (point ℚ).obj : _ ⟶ _).left ≫ (atBit false).hom.left :=
    ι₁_pathHomotopy.trans (Category.id_comp _).symm
  exact ⟨ObjectProperty.homMk
      (InfinityCat.pathFibreProduct.ofPath (𝟙 _) (𝟙 _) _ pathHomotopy_proj h₀ h₁),
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst _ _ _ _ h₀ h₁),
    ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_snd _ _ _ _ h₀ h₁)⟩

/-- The two points are constant, so the points of their de Rham prestack are points of them. -/
noncomputable def fromDeRham : deRham twoPoints ⟶ twoPoints :=
  ObjectProperty.homMk (Over.homMk
    (lift (deRham twoPoints).proj ((DerivedGeometry.fibreProduct _ _).ι ≫ fst _ _ ≫ snd _ _))
    (lift_fst _ _))

/-- The point of the de Rham prestack of the point. -/
noncomputable def toDeRhamPoint : point ℚ ⟶ deRham (point ℚ) :=
  ObjectProperty.homMk (Over.homMk (Subcomplex.lift
    (lift (animatedAlgebras.reducedPoints ℚ) (𝟙 _)) (by rintro d _ ⟨A, rfl⟩; rfl)) rfl)

/-- Two maps from the point that are joined by a path may pull D-modules back differently. -/
theorem dmodPullback_atBit_ne :
    underlyingPullback (deRhamMap (atBit true)) ≠ underlyingPullback (deRhamMap (atBit false)) := by
  have key : ∀ b, toDeRhamPoint ≫ deRhamMap (atBit b) ≫ fromDeRham = atBit b := fun b =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  intro e
  obtain ⟨s, hs⟩ := exists_twistedSheaf
  refine hs ?_
  rw [← key true, ← key false]
  simp only [underlyingPullback_comp, e]

/-- D-modules have two different composite pullbacks to the fibre product of the two points. -/
theorem dmodPullback_fst_ne_snd :
    underlyingPullback (deRhamMap (atBit true)) ≫
        underlyingPullback (deRhamMap (fibreProduct.fst (atBit true) (atBit false))) ≠
      underlyingPullback (deRhamMap (atBit false)) ≫
        underlyingPullback (deRhamMap (fibreProduct.snd (atBit true) (atBit false))) := by
  obtain ⟨t, h₁, h₂⟩ := exists_pathPoint
  have key {X Y Z : Prestack ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) :
      deRhamMap f ≫ deRhamMap g = deRhamMap (f ≫ g) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by ext; rfl))
  refine fun e => dmodPullback_atBit_ne ?_
  have e' := congrArg (· ≫ underlyingPullback (deRhamMap t)) e
  simp only [← underlyingPullback_comp, key] at e'
  rwa [reassoc_of% h₁, reassoc_of% h₂] at e'

end DerivedGeometry.Prestack.TwistedDModules

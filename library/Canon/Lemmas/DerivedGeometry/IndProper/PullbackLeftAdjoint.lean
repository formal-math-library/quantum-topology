import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftCriterion

/-!
# Left adjoints of pullback of quasi-coherent sheaves are computed pointwise

A quasi-coherent sheaf on `X` and a map `f : X ⟶ Y` of prestacks give over each dg point of `Y`
the compatible families of maps out of the sheaf, over the points of `X` under it. If these have
initial objects over each point and these are preserved by base change, pullback along `f` has a
left adjoint.

## Main results

* `DerivedGeometry.Prestack.exists_isLeftAdjoint_underlyingPullback`: the left adjoint.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The modules over the dg points of `Y`, as the family over them pulled back from the modules
over dg algebras. -/
abbrev pointModules (Y : Prestack k) :=
  Limits.pullback (moduleFamilyProj k) (CartesianMonoidalCategory.lift (𝟙 (dgPoints Y : SSet.{u + 1}))
    (SSet.const (InfinityCat.NFin.pt.{u + 1} 1)) ≫ dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})

/-- The point of a module over a dg point. -/
abbrev pointModulesProj (Y : Prestack k) : pointModules Y ⟶ (dgPoints Y : SSet.{u + 1}) :=
  InfinityCat.sectionsBase (moduleFamilyProj k) (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1})
    (InfinityCat.NFin.pt.{u + 1} 1)

/-- Pullback of sheaves restricts their families along the map of points. -/
theorem family_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y) {T : SSet.{u + 1}}
    (φ : T ⟶ (QCoh Y : SSet.{u + 1})) :
    fibreSections.family (φ ≫ underlyingPullback f) =
      dgPointsMap f ▷ T ≫ fibreSections.family φ := by
  refine Eq.trans ?_ (MonoidalClosed.uncurry_pre_app _ _ (dgPointsMap f))
  refine congrArg MonoidalClosed.uncurry ?_
  rfl

/-- **Pullback along a map of prestacks has a left adjoint when it has one at each point,
compatibly with base change.** -/
theorem exists_isLeftAdjoint_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    (hinit : ∀ F : (dgPoints X : SSet.{u + 1}) ⟶ pointModules Y,
      F ≫ pointModulesProj Y = dgPointsMap f →
      (∀ e, IsCoCartesianEdge (pointModulesProj Y) (F.app _ e)) →
      ∀ y, ∃ z, (arrowsPushforwardProj (pointModulesProj Y) (dgPointsMap f) F).app _ z = y ∧
        IsFibrewiseInitialOver (arrowsPushforwardProj (pointModulesProj Y) (dgPointsMap f) F)
          (𝟙 _) z)
    (hbc : ∀ F : (dgPoints X : SSet.{u + 1}) ⟶ pointModules Y,
      F ≫ pointModulesProj Y = dgPointsMap f →
      (∀ e, IsCoCartesianEdge (pointModulesProj Y) (F.app _ e)) →
      ∀ (z z' : (arrowsPushforward (pointModulesProj Y) (dgPointsMap f) F).left _⦋0⦌)
        (e : Edge z z'),
        IsFibrewiseInitialOver (arrowsPushforwardProj (pointModulesProj Y) (dgPointsMap f) F)
          (𝟙 _) z →
        IsCoCartesianEdge (pointModulesProj Y)
          ((arrowsPushforward (pointModulesProj Y) (dgPointsMap f) F).hom.app _ e.edge) →
        IsFibrewiseInitialOver (arrowsPushforwardProj (pointModulesProj Y) (dgPointsMap f) F)
          (𝟙 _) z') :
    ∃ (hX : Quasicategory (QCoh X : SSet.{u + 1})) (hY : Quasicategory (QCoh Y : SSet.{u + 1}))
      (L : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩),
      IsLeftAdjoint L.hom (underlyingPullback f) := by
  have hX := quasicategory_qcoh X
  have hY := quasicategory_qcoh Y
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hY' : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have := hY'.innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Y)
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_restrict_of_pointwise (hC := hX) (hD := hY)
    (isCoCartesianFibration_moduleFamilyProj k)
    (g' := dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1})
    (by rw [← comp_whiskerRight, dgPointsMap_algebra]) (underlyingPullback f)
    (family_underlyingPullback f) hinit hbc
  exact ⟨hX, hY, L, hL⟩

end DerivedGeometry.Prestack

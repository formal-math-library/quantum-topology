import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# The dg points of a sub-prestack on a set of points

The dg points of de Rham prestacks are pulled back from the points on ordinary algebras along
morphisms, so those of a sub-prestack on a set of points are the full simplicial subset on the dg
points with their point in the set.

## Main results

* `DerivedGeometry.ClassicalPrestack.isPullback_dgPointsMap_classicalPoints`.
* `DerivedGeometry.ClassicalPrestack.mono_dgPointsMap_restrictPointsι`,
  `DerivedGeometry.ClassicalPrestack.range_dgPointsMap_restrictPointsι`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- A morphism acts on the points on ordinary algebras as itself. -/
theorem dgPointsMap_classicalPoints (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    Prestack.dgPointsMap (deRhamMap F) ≫ classicalPoints Y = classicalPoints X ≫ pointsMap F := by
  ext d ⟨⟨⟨⟨x, a⟩, h⟩, R⟩, h'⟩
  rfl

/-- The dg points of de Rham prestacks are pulled back from the points on ordinary algebras along
a morphism. -/
theorem isPullback_dgPointsMap_classicalPoints (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    IsPullback (classicalPoints X) (Prestack.dgPointsMap (deRhamMap F)) (pointsMap F)
      (classicalPoints Y) := by
  refine IsPullback.of_bot ?_ (dgPointsMap_classicalPoints F).symm (isPullback_classicalPoints Y)
  exact (congrArg₂ (fun a b => IsPullback (classicalPoints X) a b (ClosedSupport.dgReducedPiZero k))
    (Prestack.dgPointsMap_algebra (deRhamMap F)) (pointsMap_pointsProjection F)).mpr
      (isPullback_classicalPoints X)

variable (P : ObjectProperty X.obj) (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b)

/-- The inclusion of a sub-prestack is injective on chains of dg points. -/
theorem mono_dgPointsMap_restrictPointsι :
    Mono (Prestack.dgPointsMap (deRhamMap (restrictPointsι X P hP))) := by
  have := mono_pointsMap_restrictPointsι (X := X) (P := P) (hP := hP)
  exact MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
    (isPullback_dgPointsMap_classicalPoints (restrictPointsι X P hP)) this

/-- The dg points of a sub-prestack are the full simplicial subset on those over it. -/
theorem range_dgPointsMap_restrictPointsι :
    Subcomplex.range (Prestack.dgPointsMap (deRhamMap (restrictPointsι X P hP))) =
      InfinityCat.fullSubcomplex _ {x | P (classicalPointAt x)} := by
  have sq := isPullback_dgPointsMap_classicalPoints (restrictPointsι X P hP)
  refine le_antisymm ?_ fun d x hx => ?_
  · rintro d _ ⟨w, rfl⟩ e
    have h : (classicalPoints X).app d
          ((Prestack.dgPointsMap (deRhamMap (restrictPointsι X P hP))).app d w) ∈
        (Subcomplex.range (pointsMap (restrictPointsι X P hP))).obj d :=
      ⟨(classicalPoints (restrictPoints X P hP)).app d w, (ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_classicalPoints _) d) w).symm⟩
    have h' : P (nerveEquiv (X.points.map e.op ((classicalPoints X).app d
        ((Prestack.dgPointsMap (deRhamMap (restrictPointsι X P hP))).app d w)))) :=
      (range_pointsMap_restrictPointsι (X := X) (P := P) (hP := hP)).le d h e
    rw [map_classicalPoints_app] at h'
    exact h'
  · obtain ⟨w, hw⟩ : (classicalPoints X).app d x ∈
        (Subcomplex.range (pointsMap (restrictPointsι X P hP))).obj d := by
      refine (range_pointsMap_restrictPointsι (X := X) (P := P) (hP := hP)).ge d fun e => ?_
      show P (nerveEquiv (X.points.map e.op ((classicalPoints X).app d x)))
      rw [map_classicalPoints_app]
      exact hx e
    obtain ⟨x', -, hx'⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj d)) w x hw
    exact ⟨x', hx'⟩

end DerivedGeometry.ClassicalPrestack

end

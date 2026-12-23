import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.SchemeStacks.AnimatedPoints

/-!
# Universal maps from the points of schemes to derived stacks

The points of schemes on ordinary algebras map universally to their points over animated algebras.
So a universal map out of the points over animated algebras gives one out of the points on ordinary
algebras.

## Main results

* `DerivedGeometry.exists_isUniversalMapTo_schemeOrdinaryPoints`
* `DerivedGeometry.exists_isUniversalMapTo_schemeAnimatedPoints`
-/

universe v w u

open CategoryTheory AlgebraicGeometry InfinityCat

namespace SSet

variable {B : SSet.{u}} {P : ObjectProperty (Over B)}

/-- Universal maps compose. -/
theorem IsUniversalMapTo.comp {T T' W : Over B} {u : T ⟶ T'} {v : T' ⟶ W}
    (hu : IsUniversalMapTo P u) (hv : IsUniversalMapTo P v) : IsUniversalMapTo P (u ≫ v) :=
  ⟨hv.1, hv.2.1, fun V hV hPV => (hu.2.2 V hV hPV).comp (hv.2.2 V hV hPV)⟩

/-- The identity of a left fibration with the property is universal. -/
theorem isUniversalMapTo_id [Quasicategory B] {W : Over B} (hW : leftFibrations W.hom) (h : P W) :
    IsUniversalMapTo P (𝟙 W) :=
  ⟨hW, h, fun _ hV _ => isLocalAlong_of_isIso hV (𝟙 W)⟩

end SSet

namespace DerivedGeometry

variable (k : Type u) [CommRing k] {C : Type w} [Category.{v} C]

variable {k} in
/-- Derived stacks of schemes, given by universal maps from their points over animated algebras,
have universal maps from the points on ordinary algebras. -/
theorem exists_isUniversalMapTo_schemeOrdinaryPoints {G : C ⥤ Over (Spec (CommRingCat.of k))}
    {F : C ⥤ Over (animatedAlgebras k)} (η : G ⋙ schemeAnimatedPoints k ⟶ F)
    (hη : ∀ X, SSet.IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ η' : G ⋙ schemeOrdinaryPoints k ⟶ F,
      ∀ X, SSet.IsUniversalMapTo IsDerivedStack (η'.app X) := by
  obtain ⟨u, hu⟩ := exists_toSchemeAnimatedPoints k
  exact ⟨Functor.whiskerLeft G u ≫ η, fun X => (hu (G.obj X)).comp (hη X)⟩

/-- For every functor to schemes over `k` there are derived stacks of the schemes, functorially. -/
theorem exists_isUniversalMapTo_schemeAnimatedPoints (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    ∃ (F : C ⥤ Prestack k) (η : G ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, SSet.IsUniversalMapTo IsDerivedStack (η.app X) := by
  obtain ⟨u, hu⟩ := exists_toSchemeAnimatedPoints k
  have := animatedAlgebras.quasicategory k
  exact ⟨G ⋙ Classical.choose (exists_isStackifiedKanExtension_schemePoints k), 𝟙 _, fun X =>
    SSet.isUniversalMapTo_id (hu (G.obj X)).1 (hu (G.obj X)).2.1⟩

end DerivedGeometry

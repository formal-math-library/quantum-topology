import Canon.DerivedGeometry.ClassicalAmong.KanExtension
import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.SchemePoints
import Canon.DerivedGeometry.SchemeStack.ElementsFibration
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.FunctorialLocalization

/-!
# Stackified left Kan extensions, functorially

Stackification by the small object argument is functorial, so prestacks on ordinary algebras have
stackified left Kan extensions with natural units, strictly functorially; in particular the functors
of points of schemes have.

## Main results

* `DerivedGeometry.exists_functorial_isStackifiedKanExtension`
* `DerivedGeometry.exists_isStackifiedKanExtension_schemePoints`
-/

universe v w u

open CategoryTheory AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Prestacks on ordinary algebras that depend on the objects of a category have stackified left
Kan extensions, naturally. -/
theorem exists_functorial_isStackifiedKanExtension {C : Type w} [Category.{v} C]
    (P : C ⥤ Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}))
    (hP : ∀ X, SSet.leftFibrations (P.obj X).hom) :
    ∃ (F : C ⥤ Prestack k)
      (η : P ⟶ F ⋙ ObjectProperty.ι _ ⋙ Over.pullback (animatedAlgebras.ofAlgebraFunctor k)),
      ∀ X, IsStackifiedKanExtension (η.app X) := by
  obtain ⟨L, u, hu⟩ := SSet.exists_functorial_isUniversalMapTo_of_mono
    (fun c : DescentCone k => c.inclusion) IsDerivedStack (fun _ hW => isDerivedStack_iff hW)
  let adj := Over.mapPullbackAdj (animatedAlgebras.ofAlgebraFunctor k)
  let Q := P ⋙ Over.map (animatedAlgebras.ofAlgebraFunctor k)
  refine ⟨ObjectProperty.lift _ (Q ⋙ L) fun X => (hu _).1,
    { app X := adj.homEquiv _ _ (u.app (Q.obj X)), naturality X Y f := ?_ }, fun X => ?_⟩
  · exact (adj.homEquiv_naturality_left (P.map f) (u.app (Q.obj Y))).symm.trans
      ((congrArg _ (u.naturality (Q.map f))).trans
        (adj.homEquiv_naturality_right (u.app (Q.obj X)) (L.map (Q.map f))))
  · exact ⟨hP X, (Equiv.symm_apply_apply (adj.homEquiv _ _) (u.app (Q.obj X))).symm ▸ hu _⟩

variable (k) in
/-- The functors of points of schemes on ordinary algebras have stackified left Kan extensions,
naturally in the scheme. -/
theorem exists_isStackifiedKanExtension_schemePoints :
    ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (η : Scheme.schemePoints (CommRingCat.of k) ⋙ ClassicalPrestack.elementsFibrationFunctor k ⟶
        F ⋙ ObjectProperty.ι _ ⋙ Over.pullback (animatedAlgebras.ofAlgebraFunctor k)),
      ∀ X, IsStackifiedKanExtension (η.app X) :=
  exists_functorial_isStackifiedKanExtension _ fun _ => leftFibrations_nerveMap_π_small _

end DerivedGeometry

end

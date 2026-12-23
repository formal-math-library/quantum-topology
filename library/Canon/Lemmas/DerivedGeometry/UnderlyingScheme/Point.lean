import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The scheme underlying the point

## Main results

* `DerivedGeometry.isUnderlyingScheme_point`: the spectrum of the ground ring underlies the point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The functor that gives each algebra its point of the spectrum of the ground ring. -/
def groundPoint : CommAlgCat.{u} k ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (𝟙 _))).Elements where
  obj R := ⟨R, Over.mkIdTerminal.from _⟩
  map g := CategoryOfElements.homMk _ _ g (Over.mkIdTerminal.hom_ext _ _)
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- It is an equivalence. -/
instance isEquivalence_groundPoint : (groundPoint k).IsEquivalence where
  faithful := ⟨fun h => congrArg Subtype.val h⟩
  full := ⟨fun f => ⟨f.1, CategoryOfElements.ext _ _ _ rfl⟩⟩
  essSurj := ⟨fun z => ⟨z.1, ⟨eqToIso (Sigma.ext rfl (heq_of_eq (Over.mkIdTerminal.hom_ext _ _)))⟩⟩⟩

/-- **The spectrum of the ground ring underlies the point.** -/
theorem isUnderlyingScheme_point : IsUnderlyingScheme (Prestack.point k).obj (Over.mk (𝟙 _))
    (classicalPointsAlgebra (Prestack.point k).obj ≫ nerveMap (groundPoint k)) := by
  have h := isPullback_fibreProduct (Prestack.point k).proj (animatedAlgebras.ofAlgebraFunctor k)
  have : IsIso (Prestack.point k).proj := IsIso.id _
  have : IsIso (classicalPointsAlgebra (Prestack.point k).obj) := h.isIso_snd_of_isIso
  have : SSet.Quasicategory (classicalPoints (Prestack.point k).obj).left :=
    quasicategory_of_iso (asIso (classicalPointsAlgebra (Prestack.point k).obj)).symm
  exact ⟨rfl, (isEquivalence_of_isIso _).comp (isEquivalence_nerveMap_of_isEquivalence _)⟩

end DerivedGeometry

end

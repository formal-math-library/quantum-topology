import Canon.Lemmas.AdditionalLemmas.GlobalSections.ModuleProducts
import Canon.Lemmas.AdditionalLemmas.GlobalSections.StrictProducts
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint.NotZero
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnionSheaves

/-!
# Sheaves on finitely many points

Quasi-coherent sheaves on a disjoint union of finitely many points are families of sheaves on the
point.  So the constant sheaves have a right adjoint, the product of the members of a family.

## Main definitions and results

* `AdditionalLemmas.points k m`: the disjoint union of `m` points.
* `AdditionalLemmas.exists_adjunction_constantSheaves`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack
open Limits ZeroOnPoint

namespace AdditionalLemmas

variable (k : Type u) [CommRing k] (m : ℕ)

/-- The disjoint union of `m` points. -/
noncomputable abbrev points : Prestack k :=
  disjointUnion fun _ : ULift.{u + 1} (Fin m) => point k

variable {m}

/-- The inclusion of a point. -/
noncomputable abbrev pointOf (i : Fin m) : point k ⟶ points k m :=
  FurtherNotions.unionInclusion (fun _ : ULift.{u + 1} (Fin m) => point k) ⟨i⟩

/-- The inclusion of a point is a section of the map to the point. -/
theorem pointOf_toPoint (i : Fin m) : pointOf k i ≫ toPoint (points k m) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
    ((Over.w (pointOf k i ≫ toPoint (points k m)).hom).trans
      (Over.w (𝟙 (point k) : point k ⟶ point k).hom).symm)))

variable [Algebra ℚ k]

/-- A constant sheaf restricts to the given sheaf at every point. -/
theorem constant_restrict (i : Fin m) :
    underlyingPullback (toPoint (points k m)) ≫ underlyingPullback (pointOf k i) = 𝟙 _ := by
  rw [← underlyingPullback_comp, pointOf_toPoint, underlyingPullback_id]

variable (m) in
/-- A sheaf on finitely many points is the family of its restrictions to the points. -/
theorem isIso_piLift_pointOf :
    IsIso (Pi.lift fun i : Fin m => underlyingPullback (pointOf k i)) :=
  isIso_pi_lift_of_bijective _ _
    (fun _ _ _ h => FurtherNotions.ext_of_restrict fun i => h i.down)
    fun _ z => (FurtherNotions.exists_restrict_eq fun i => z i.down).imp fun _ h i => h ⟨i⟩

variable (m) in
/-- **The constant sheaves on finitely many points have a right adjoint**, the product of the
members. -/
theorem exists_adjunction_constantSheaves {h : Quasicategory (QCoh (point k) : SSet.{u + 1})}
    {h' : Quasicategory (QCoh (points k m) : SSet.{u + 1})} :
    ∃ G, Nonempty (InfinityCat.Adjunction (C := ⟨_, h⟩) (D := ⟨_, h'⟩)
      (ObjectProperty.homMk (underlyingPullback (toPoint (points k m)))) G) := by
  have hE : IsEquivalence (underlyingEvaluation _ (groundDGPointOfPoint k)) :=
    isEquivalence_underlyingEvaluation_of_isStronglyInitial _
      ((isStronglyInitial_dgPoint_iff _ trivialFibrations_point _).1
        (isStronglyInitial_groundSemifree k))
  have hp := isIso_piLift_pointOf k m
  have hF := constant_restrict (m := m) k
  exact exists_rightAdjoint_of_modules (M := ⟨_, h⟩) (N := ⟨_, h'⟩)
    (F := ObjectProperty.homMk (underlyingPullback (toPoint (points k m)))) hp hF hE

end AdditionalLemmas

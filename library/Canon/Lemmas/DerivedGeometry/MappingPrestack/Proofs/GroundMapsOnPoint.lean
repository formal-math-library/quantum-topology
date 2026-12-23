import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.ProductPoints
import Canon.DerivedGeometry.SheafValues
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.GroundMapsAffineLine
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SheafFamily
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.InfinityCat.Proofs.CommaUnderSlice

/-!
# Maps from the ground ring into the values of a sheaf on the point

The dg points of the point are the semifree algebras, and a module over a dg point of the point is
a single module.  So the values of a sheaf on the point at the dg points are its modules at the
semifree algebras, and the maps from the ground ring into the former are those into the latter.

## Main results

* `DerivedGeometry.Prestack.isIso_modulesOnPoint`: modules over the point are single modules.
* `DerivedGeometry.Prestack.values_modulesOnPoint`: the values of a sheaf on the point.
* `DerivedGeometry.Prestack.exists_isEquivalenceOver_values`: equivalences with the maps from the
  ground ring.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The single module of a module over a dg point of the point. -/
def modulesOnPoint : (modulesOverPoints (point k) : SSet.{u + 1}) ⟶ singleModules k :=
  Subcomplex.lift (modulesOverPoints.module (point k)) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2.2)

/-- A module over a dg point of the point is a single module. -/
theorem isIso_modulesOnPoint : IsIso (modulesOnPoint (k := k)) := by
  refine ⟨Subcomplex.lift (lift (singleModulesProj k ≫ pointOfAlgebra) (singleModules k).ι) ?_,
    ?_, ?_⟩
  · rintro d _ ⟨x, rfl⟩
    exact ⟨rfl, x.2⟩
  · ext d x
    refine Subtype.ext (Prod.ext ?_ rfl)
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app algebra_pointSection d) x.1.1)
    exact congrArg (pointOfAlgebra.app d) x.2.1.symm
  · ext d x
    rfl

/-- The ground ring over the point is the ground ring among the single modules. -/
theorem const_one_modulesOnPoint :
    (SSet.const 1 : Δ[0] ⟶ (modulesOverPoints (point k) : SSet.{u + 1})) ≫ modulesOnPoint =
      SSet.const (groundSingle k) :=
  SSet.const_comp _ _

variable [Algebra ℚ k] (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌)

/-- The value of a sheaf on the point at a dg point is its module at the algebra of the point. -/
theorem values_modulesOnPoint :
    values s ≫ modulesOnPoint = dgPoints.algebra (point k) ≫ valuesOnPoint s := by
  rw [← sheafValues_underlyingPullback (𝟙 _), underlyingPullback_id,
    ← cancel_mono (singleModules k).ι]
  exact (sheafValues_ι s).symm

/-- The maps from the ground ring into the values of a sheaf on the point are those into its
modules at the semifree algebras. -/
def groundMapsOnPoint : groundMapsTo (valuesOnPoint s) ≅
    Over.mk ((mapsFromGround (values s)).hom ≫ dgPoints.algebra (point k)) :=
  have : IsIso (dgPoints.algebra (point k)) := isIso_algebra_point
  have : IsIso (modulesOnPoint (k := k)) := isIso_modulesOnPoint
  have := altSlice.isIso_postcomp modulesOnPoint (const_one_modulesOnPoint (k := k))
  have h := Limits.pullback.map_isIso (altSlice.forget _) (values s) (altSlice.forget _)
    (valuesOnPoint s) (altSlice.postcomp modulesOnPoint const_one_modulesOnPoint)
    (dgPoints.algebra (point k)) modulesOnPoint (altSlice.postcomp_forget _ _).symm
    (values_modulesOnPoint s)
  have hc := (exists_isPullback_comma_altSlice 1 (values s)).choose_spec
  (Over.isoMk (hc.isoPullback ≪≫ @asIso _ _ _ _ _ h)
    ((Category.assoc _ _ _).trans ((_ ≫= Limits.pullback.lift_snd _ _ _).trans
      ((Category.assoc _ _ _).symm.trans (hc.isoPullback_hom_snd =≫ _))))).symm

/-- **Equivalences with the maps from the ground ring** into the modules of a sheaf on the point,
over the algebras: the modules may be taken at the dg points. -/
theorem exists_isEquivalenceOver_values {X : SSet.{u + 1}} {p : X ⟶ DGAlgebra k}
    (hp : SSet.leftFibrations p)
    (h : ∃ e, IsEquivalenceOver p (groundMapsTo (valuesOnPoint s)).hom e) :
    ∃ e : X ⟶ (mapsFromGround (values s)).left,
      IsEquivalenceOver p (mapsFromGround (values s)).hom e := by
  obtain ⟨e, he⟩ := h
  have hs := leftFibrations_mapsFromGround (valuesOnPoint s)
  have : IsIso (groundMapsOnPoint s).inv.left :=
    ((Over.forget _).mapIso (groundMapsOnPoint s)).isIso_inv
  have hr := SSet.leftHornInclusions.rlp.comp_mem (groundMapsOnPoint s).inv.left _
    (MorphismProperty.rlp_of_isIso _ _) hs
  rw [Over.w] at hr
  exact ⟨_, he.trans hp hr (isEquivalenceOver_of_overIso hs hr (groundMapsOnPoint s))⟩

end DerivedGeometry.Prestack

end

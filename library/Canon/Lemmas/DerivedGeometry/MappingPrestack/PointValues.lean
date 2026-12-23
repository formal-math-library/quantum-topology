import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.AltSlice
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModules
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The modules of a sheaf on the point at the semifree algebras

The dg points of the point are the semifree algebras, so a quasi-coherent sheaf on the point is a
family of single modules over the semifree algebras.  For such a family the maps out of the ground
ring form a left fibration over the algebras.

## Main definitions

* `DerivedGeometry.groundSingle k`: the ground ring as a single module.
* `DerivedGeometry.groundMapsTo σ`: the maps from the ground ring to the modules of a family `σ`.
* `DerivedGeometry.Prestack.pointOfAlgebra`: the dg points of the point.
* `DerivedGeometry.Prestack.valuesOnPoint s`: the modules of a sheaf `s` on the point.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The ground ring, as a module over itself, among the single modules. -/
def groundSingle : (singleModules k : SSet.{u + 1}) _⦋0⦌ :=
  ⟨tupleVertex (unitTuple ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩),
    (tupleVertex_mem (unitTuple ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩) rfl).2⟩

variable {k}

/-- The maps from the ground ring to the modules of a family `σ`, over the index of the family. -/
def groundMapsTo {B : SSet.{u + 1}} (σ : B ⟶ singleModules k) : Over B :=
  Over.mk (Limits.pullback.snd
    (InfinityCat.altSlice.forget (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)) σ)

namespace Prestack

/-- The dg point of the terminal prestack over each semifree algebra. -/
def pointOfAlgebra : DGAlgebra k ⟶ dgPoints (point k) :=
  Subcomplex.lift (B := dgPoints (point k)) (lift (toAnimated k) (𝟙 _)) (by
    rintro d _ ⟨R, rfl⟩; rfl)

variable [Algebra ℚ k]

/-- The family of modules of a sheaf on the point, indexed by semifree algebras. -/
def valuesOnPointFamily (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) : DGAlgebra k ⟶ moduleFamily k :=
  lift (pointOfAlgebra (k := k)) (SSet.const s.1) ≫
    MonoidalClosed.uncurry ((QCohTensor (point k)).ι ≫ fst _ _)

/-- The module of a sheaf on the point at an algebra lies over that algebra and over the set
with one element. -/
theorem valuesOnPointFamily_proj (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    valuesOnPointFamily s ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const (InfinityCat.NFin.pt.{u + 1} 1)) := by
  have hs : (qcohProj (point k)).app _ s.1 = InfinityCat.NFin.pt.{u + 1} 1 :=
    (InfinityCat.vertex_mem_fibre_iff _ _ _).1 s.2
  have h : ((QCohTensor (point k)).ι ≫ fst _ _) ≫ (ihom _).map (moduleFamilyProj k) =
      qcohProj (point k) ≫ MonoidalClosed.curry
        (dgPoints.algebra (point k) ▷ InfinityCat.NFin.{u + 1}) :=
    (Category.assoc _ _ _).trans
      (InfinityCat.coCartesianSectionsFamily_comp (moduleFamilyProj k)
        (dgPoints.algebra (point k) ▷ InfinityCat.NFin.{u + 1}))
  rw [valuesOnPointFamily, Category.assoc, ← MonoidalClosed.uncurry_natural_right, h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc,
    lift_whiskerLeft, SSet.const_comp, hs]
  rw [lift_whiskerRight]
  exact congrArg (lift · _) ((Category.assoc _ _ _).symm.trans (lift_snd _ _))

/-- The modules of a quasi-coherent sheaf on the point at the semifree algebras. -/
def valuesOnPoint (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) : DGAlgebra k ⟶ singleModules k :=
  Subcomplex.lift (valuesOnPointFamily s) (InfinityCat.range_le_fibre _ _ _ (by
    have h := valuesOnPointFamily_proj s =≫ snd _ _
    rwa [moduleFamilyProj, Category.assoc, lift_snd, lift_snd] at h))

end Prestack

end DerivedGeometry

end

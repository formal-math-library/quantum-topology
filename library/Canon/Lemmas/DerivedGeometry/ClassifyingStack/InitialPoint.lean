import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# Prestacks in groupoids with an initial point

A prestack in groupoids with an initial point over the ground ring has the point as its stack.  So
the point is the classifying stack of the trivial group, and in every classifying stack of it the
trivial torsor is an initial point.  The fibre of a map at an initial point is its source.

## Main results

* `DerivedGeometry.isUniversalMapTo_point`: the stack of such a prestack.
* `DerivedGeometry.isStronglyInitial_trivialTorsor`: the trivial torsor of the trivial group.
* `DerivedGeometry.trivialFibrations_pointFibreProduct_fst`: the fibre at an initial point.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A prestack in groupoids with an initial point over the ground ring has the point as its
stack. -/
theorem isUniversalMapTo_point {T : ClassicalPrestack k} {t : T.obj} (ht : IsInitial t)
    (hb : T.p.obj t = CommAlgCat.of k k) :
    IsUniversalMapTo IsDerivedStack (Over.homMk T.animatedPoints.hom (Category.comp_id _) :
      T.animatedPoints ⟶ (Prestack.point k).obj) := by
  let v : Δ[0] ⟶ T.animatedPoints.left := SSet.const (ComposableArrows.mk₀ t)
  refine ⟨(Prestack.point k).property, Prestack.point.isDerivedStack k, fun W hW _ =>
    isLocalAlong_of_comp_leftAnodyne (P := Over.mk (v ≫ T.animatedPoints.hom)) (Over.homMk v rfl) _
      (leftAnodyne_const_of_isInitial ht) ?_ hW⟩
  change leftAnodyne (v ≫ T.animatedPoints.hom)
  rw [show v ≫ T.animatedPoints.hom = SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) from
      (SSet.const_comp _ _).trans (congrArg SSet.const
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ hb))),
    ← SSet.yonedaEquiv_symm_zero]
  exact (isStronglyInitial_ofAlgebraFunctor_ground k).leftAnodyne

variable (k) in
/-- The point is the classifying stack of the trivial group. -/
theorem isClassifyingStack_trivialGroup :
    IsClassifyingStack k k (Over.homMk (classifyingPoints k k).hom (Category.comp_id _) :
      classifyingPoints k k ⟶ (Prestack.point k).obj) := by
  have hp (R : CommAlgCat.{u} k) : Subsingleton ((affineGroupFunctor k k).obj R) :=
    ⟨fun f g => Units.ext (WithConv.ofConv_injective (Subsingleton.elim (α := k →ₐ[k] R) _ _))⟩
  let t : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k k)) :=
    ⟨CommAlgCat.of k k, PUnit.unit⟩
  exact isUniversalMapTo_point (t := t) (IsInitial.ofUniqueHom
    (fun a => ⟨CommAlgCat.ofHom (Algebra.ofId k a.base), 1, rfl⟩)
    fun a f => ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext (Subsingleton.elim _ _))
      ((hp a.base).elim _ _)) rfl

/-- The trivial torsor of the trivial group is an initial point of its classifying stacks. -/
theorem isStronglyInitial_trivialTorsor {BG : Prestack k} {η : classifyingPoints k k ⟶ BG.obj}
    (hη : IsClassifyingStack k k η) : IsStronglyInitial (η.left.app _ (trivialTorsor k k)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he, -⟩ := hη.exists_isEquivalenceOver (isClassifyingStack_trivialGroup k)
  have hp : e.left = BG.obj.hom := (Category.comp_id _).symm.trans (Over.w e)
  refine (isStronglyInitial_app_iff_of_trivialFibration
    (pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver (f := BG.obj.hom) BG.property
      (Prestack.point k).property (hp ▸ he)) _).1 ?_
  refine (congrArg IsStronglyInitial ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_)).mpr
    (isStronglyInitial_ofAlgebraFunctor_ground k)
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The fibre of a map at an initial point is its source. -/
theorem trivialFibrations_pointFibreProduct_fst {X Y : SSet.{u}} [Quasicategory Y] (f : X ⟶ Y)
    {y : Y _⦋0⦌} (hy : IsStronglyInitial y) :
    trivialFibrations ((pointFibreProduct f y).ι ≫ fst _ _) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms _).rlp)
    (isPullback_fibreProduct f (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))).flip
    (HomInitial.trivialFibrations_forget hy.isHomInitial)

end DerivedGeometry

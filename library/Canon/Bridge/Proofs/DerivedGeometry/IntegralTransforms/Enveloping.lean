import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Trace
import Canon.InfinityCat.EnvelopingAlgebra
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst

/-!
# Sheaves on the square of a prestack as an enveloping algebra

Maps to the point are unique, so the second projection identifies the path replacement of
`X ⟶ pt` with `X` over the point.  Hence if sheaves on `X ×_k X` are the relative tensor product
of those on `X` and on that path replacement, they are the enveloping algebra of sheaves on `X`,
the multiplication being pullback along the diagonal (Ben-Zvi, Francis and Nadler, *Integral
transforms and Drinfeld centers*, Section 5.1).

The family of modules over simplicial algebras is assumed to be a coCartesian family.

## Main results

* `DerivedGeometry.Prestack.isEnvelopingAlgebra_of_stableRelativeTensor`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Limits MonoidalCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X : Prestack k}

/-- Monoidal pullback along the identity is the identity, over any commutative ring. -/
theorem qcMonoidalPullback_self (Y : Prestack k) : qcMonoidalPullback (𝟙 Y) = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [qcMonoidalPullback, pullback.lift_fst, Category.id_comp]
    refine (congrArg (pullback.fst _ _ ≫ ·) ?_).trans (Category.comp_id _)
    rw [← cancel_mono (QCTensor Y).ι, qcPullback_ι, simplicialPointsMap_id, MonoidalClosed.pre_id,
      NatTrans.id_app, id_whiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [qcMonoidalPullback, pullback.lift_snd, Category.id_comp]

/-- The diagonal followed by the first projection is the identity. -/
theorem diagonalOverGround_fst (X : Prestack k) :
    diagonalOverGround X ≫ fibreProduct.fst (toPoint X) (toPoint X) = 𝟙 X := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.obj.hom X.obj.hom = _
  rw [pullback.lift_fst_assoc, pullback.lift_fst]
  rfl

/-- The diagonal followed by the second projection is the identity. -/
theorem diagonalOverGround_snd (X : Prestack k) :
    diagonalOverGround X ≫ fibreProduct.snd (toPoint X) (toPoint X) = 𝟙 X := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd X.obj.hom X.obj.hom = _
  rw [pullback.lift_fst_assoc, pullback.lift_snd]
  rfl

/-- There is at most one map to the point. -/
theorem hom_ext_point (a b : X ⟶ point k) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id a.hom.left).symm.trans
    ((Over.w a.hom).trans ((Over.w b.hom).symm.trans (Category.comp_id b.hom.left)))))

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

include hq

/-- The second projection of a path replacement is an equivalence on sheaves if the constant
paths are. -/
theorem isEquivalence_fibreMap_pathReplacement_snd {Y : Prestack k} (g : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) :
    InfinityCat.IsEquivalence (fibreMap (qcMonoidalPullback (fibreProduct.snd (𝟙 Y) g))
      (qcMonoidalPullback_proj _) (NDelta.corolla 1)) := by
  have hi := isEquivalence_fibreMap_qcMonoidalPullback hq _ he
  obtain ⟨hX, hZ, -⟩ := id hi
  refine hi.of_comp_right ?_
  have e : fibreMap (qcMonoidalPullback (fibreProduct.snd (𝟙 Y) g))
      (qcMonoidalPullback_proj _) (NDelta.corolla 1) ≫
      fibreMap (qcMonoidalPullback (pathReplacement.incl g))
        (qcMonoidalPullback_proj _) (NDelta.corolla 1) = 𝟙 _ := by
    rw [← cancel_mono (fibre (associativeMonoidal (qcProj X)) _).ι, Category.assoc, fibreMap,
      fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
      ← qcMonoidalPullback_comp, pathReplacement.incl_snd, qcMonoidalPullback_self,
      Category.comp_id, Category.id_comp]
  rw [e]
  exact isEquivalence_of_isIso _

/-- **Sheaves on `X ×_k X` are the enveloping algebra of sheaves on `X`** if they are the relative
tensor product with the path replacement of `X ⟶ pt`. -/
theorem isEnvelopingAlgebra_of_stableRelativeTensor (X : Prestack k)
    (he : InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl (toPoint X))))
    {P' : functorBar (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement (toPoint X))))
        (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (pathReplacement.proj (toPoint X))) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) :
        SSet.{u + 1})}
    (hP' : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement (toPoint X))))
      (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
      (qcMonoidalPullback (toPoint X)) (qcMonoidalPullback (pathReplacement.proj (toPoint X)))
      (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
      (qcMonoidalPullback (fibreProduct.toPathReplacement (toPoint X) (toPoint X)))
      (associativeMonoidal (qcProj (point k))) P')
    (hR' : IsStableRelativeTensor.{u} (associativeMonoidal (qcProj (point k)))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
        (qcMonoidalPullback (toPoint X)))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement (toPoint X))))
        (qcMonoidalPullback (pathReplacement.proj (toPoint X)))) P') :
    InfinityCat.IsEnvelopingAlgebra.{u} (associativeMonoidal (qcProj (point k)))
      (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
      (qcMonoidalPullback (toPoint X))
      (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
      (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)))
      (qcMonoidalPullback (diagonalOverGround X)) := by
  have hS := fun Z : Prestack k => isSymmetricMonoidal_qcProj hq Z
  have hD := fun Z : Prestack k =>
    @isDeltaMonoidal_associativeMonoidal _ (qcProj Z) (hS Z)
  have hm := fun {Z W : Prestack k} (φ : Z ⟶ W) => isMonoidalFunctor_qcMonoidalPullback hq φ
  refine ⟨hD _, hm _, by rw [← qcMonoidalPullback_comp, diagonalOverGround_fst,
    qcMonoidalPullback_self], by rw [← qcMonoidalPullback_comp, diagonalOverGround_snd,
    qcMonoidalPullback_self], ?_⟩
  obtain ⟨P, hP, hR⟩ := hP'.exists_restriction (g := qcMonoidalPullback (toPoint X))
    (v := qcMonoidalPullback (fibreProduct.snd (𝟙 (point k)) (toPoint X))) (hD _) (hD X) (hD X)
    (hD _) (hm _)
    ((qcMonoidalPullback_comp _ _).symm.trans (congrArg qcMonoidalPullback (hom_ext_point _ _)))
    (isEquivalence_fibreMap_pathReplacement_snd hq _ he) (hm _) hR'
  refine ⟨P, ?_, hR⟩
  rwa [← qcMonoidalPullback_comp,
    show fibreProduct.toPathReplacement (toPoint X) (toPoint X) ≫
        fibreProduct.snd (𝟙 (point k)) (toPoint X) = fibreProduct.snd (toPoint X) (toPoint X) from
      ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.mapFirst_snd _ _)] at hP

end DerivedGeometry.Prestack

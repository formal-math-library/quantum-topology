import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamElements

/-!
# The scheme and the de Rham prestack of a prestack with given points

The prestack `A ↦ F(π₀ A)` of a functor `F` from commutative algebras to sets has the elements of
`F` as points on ordinary algebras.  So a scheme underlies the prestack of its functor of points,
and the de Rham prestack of `A ↦ F(π₀ A)` is that of `F`, naturally in `F`.

## Main definitions and results

* `DerivedGeometry.isUnderlyingScheme_functorPrestack`,
  `DerivedGeometry.isUnderlyingMap_functorPrestackMap`.
* `DerivedGeometry.functorDeRhamToDeRham`: the isomorphism of de Rham prestacks.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G)

/-! ### The underlying scheme -/

variable {X₀ Y₀ : Over (Spec (CommRingCat.of k))}

/-- **A scheme underlies the prestack of its functor of points.** -/
theorem isUnderlyingScheme_functorPrestack :
    IsUnderlyingScheme (functorPrestack ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).obj X₀
      (classicalElements _) :=
  ⟨classicalElements_π _, @InfinityCat.isEquivalence_of_isIso _ _ _ (Iso.isIso_hom _)
    (InfinityCat.quasicategory_of_iso ((isPullback_fibreProduct _ _).isoIsPullback _ _
      (isPullback_elementsInclusion _)).symm)⟩

/-- A map of schemes underlies the map of the prestacks of their functors of points. -/
theorem isUnderlyingMap_functorPrestackMap (f : X₀ ⟶ Y₀) :
    IsUnderlyingMap (functorPrestackMap ((Scheme.schemePoints (CommRingCat.of k)).map f)).hom
      (classicalElements _) (classicalElements _) f := by
  let α := (Scheme.schemePoints (CommRingCat.of k)).map f
  refine (isPullback_elementsInclusion _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, classicalElements_elementsInclusion]
    refine Eq.trans ?_ (congrArg (classicalElements _ ≫ ·)
      (elementsInclusion_functorPrestackMap α))
    exact (congrArg (· ≫ Prestack.Hom.points (functorPrestackMap α))
      (classicalElements_elementsInclusion _)).symm.trans (Category.assoc _ _ _)
  · rw [Category.assoc, Category.assoc, classicalElements_π]
    exact (classicalElements_π _).symm

/-! ### The de Rham prestack -/

variable (F) in
/-- The de Rham prestack of `F` maps to that of its prestack. -/
def functorDeRhamToDeRham : (functorDeRham k).obj F ⟶ Prestack.deRham (functorPrestack F) :=
  ObjectProperty.homMk (Over.homMk
    ((isPullback_fibreProduct (functorPrestack F).proj (animatedAlgebras.reducedPoints k)).lift
      ((fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫ elementsInclusion F)
      ((functorDeRham k).obj F).proj
      ((isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k)).paste_horiz (isPullback_elementsInclusion F)).w)
    (IsPullback.lift_snd _ _ _ _))

variable (F) in
/-- On points over reduced algebras it is the inclusion of elements. -/
theorem points_functorDeRhamToDeRham :
    Prestack.Hom.points (functorDeRhamToDeRham F) ≫
        (fibreProduct (functorPrestack F).proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ =
      (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫ elementsInclusion F :=
  IsPullback.lift_fst _ _ _ _

variable (F) in
/-- It is an isomorphism on points. -/
theorem isIso_points_functorDeRhamToDeRham :
    IsIso (Prestack.Hom.points (functorDeRhamToDeRham F)) :=
  let sq := (isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz (isPullback_elementsInclusion F)
  let sq' := isPullback_fibreProduct (functorPrestack F).proj (animatedAlgebras.reducedPoints k)
  have h : Prestack.Hom.points (functorDeRhamToDeRham F) =
      (sq.isoIsPullback _ _ sq').hom := sq'.hom_ext
    ((IsPullback.lift_fst _ _ _ _).trans ((Category.assoc _ _ _).symm.trans
      (IsPullback.isoIsPullback_hom_fst _ _ sq sq').symm))
    ((IsPullback.lift_snd _ _ _ _).trans (IsPullback.isoIsPullback_hom_snd _ _ sq sq').symm)
  h ▸ Iso.isIso_hom _

variable (F) in
/-- It is an equivalence at every animated algebra. -/
theorem isPointwiseEquivalence_functorDeRhamToDeRham :
    Prestack.IsPointwiseEquivalence (functorDeRhamToDeRham F) :=
  have := isIso_points_functorDeRhamToDeRham F
  Prestack.isPointwiseEquivalence_of_rlp fun _ _ _ _ => inferInstance

/-- It is natural. -/
theorem functorDeRhamToDeRham_naturality :
    (functorDeRham k).map α ≫ functorDeRhamToDeRham G =
      functorDeRhamToDeRham F ≫ Prestack.deRhamMap (functorPrestackMap α) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isPullback_fibreProduct (functorPrestack G).proj
      (animatedAlgebras.reducedPoints k)).hom_ext ?_ ?_))
  · let π' := (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _
    have h₁ : Prestack.Hom.points ((functorDeRham k).map α) ≫
        (fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
        π' ≫ nerveMap (CategoryOfElements.map α) := rfl
    have h₂ : Prestack.Hom.points (Prestack.deRhamMap (functorPrestackMap α)) ≫
        (fibreProduct (functorPrestack G).proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ =
        ((fibreProduct (functorPrestack F).proj (animatedAlgebras.reducedPoints k)).ι ≫
          fst _ _) ≫ Prestack.Hom.points (functorPrestackMap α) := rfl
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (points_functorDeRhamToDeRham G)).trans
      ((reassoc_of% h₁) (elementsInclusion G) |>.trans
      ((congrArg (π' ≫ ·) (elementsInclusion_functorPrestackMap α).symm).trans
      ((congrArg (· ≫ Prestack.Hom.points (functorPrestackMap α))
        (points_functorDeRhamToDeRham F)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans
        (Category.assoc _ _ _).symm))))))
  · exact (Over.w ((functorDeRham k).map α ≫ functorDeRhamToDeRham G).hom).trans
      (Over.w (functorDeRhamToDeRham F ≫ Prestack.deRhamMap (functorPrestackMap α)).hom).symm

end DerivedGeometry

end

import Canon.Lemmas.DerivedGeometry.DeRhamLine.HorizontalFunctions
import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.PullbackZeroValues
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Crystals

/-!
# D-modules supported in the zeros of a function

For a function on an affine scheme there is a D-module whose fibre at a rational point is zero
exactly when the function is not zero there.

## Main results

* `DerivedGeometry.exists_deRham_functorPrestack_iso`: the de Rham prestack of the prestack of a
  functor of sets.
* `DerivedGeometry.exists_isZeroVertex_fibre_iff`: the D-module.
-/

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

section Iso

variable {k : Type u} [CommRing k]

/-- The de Rham prestack of the prestack of a functor of sets is that of its prestack in groupoids,
naturally. -/
theorem exists_deRham_functorPrestack_iso :
    ∃ e : ∀ F : CommAlgCat.{u} k ⥤ Type u,
        Prestack.deRham (functorPrestack F) ≅ (ClassicalPrestack.ofFunctor F).deRham,
      ∀ {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G),
        Prestack.deRhamMap (functorPrestackMap α) ≫ (e G).hom =
          (e F).hom ≫ ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α) := by
  have hY (F : CommAlgCat.{u} k ⥤ Type u) :=
    isPullback_fibreProduct (functorPrestack F).proj (animatedAlgebras.reducedPoints k)
  have hX (F : CommAlgCat.{u} k ⥤ Type u) :=
    (isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.reducedPiZero k)).paste_horiz (isPullback_elementsInclusion F)
  refine ⟨fun F => ObjectProperty.isoMk _ (Over.isoMk ((hY F).isoIsPullback _ _ (hX F))
    ((hY F).isoIsPullback_hom_snd _ _ (hX F))), fun {F G} α =>
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((hX G).hom_ext ?_ ?_))⟩
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((hY G).isoIsPullback_hom_fst _ _ (hX G))).trans ?_)
    refine (congrArg (· ≫ Prestack.Hom.points (functorPrestackMap α))
      ((hY F).isoIsPullback_hom_fst _ _ (hX F))).symm.trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (elementsInclusion_functorPrestackMap α))))
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((hY G).isoIsPullback_hom_snd _ _ (hX G))).trans ?_)
    exact ((hY F).isoIsPullback_hom_snd _ _ (hX F)).symm

end Iso

variable {k : Type u} [Field k] [CharZero k]

/-- Over the ground ring a sheaf with the value of the structure sheaf at a point is not zero
there. -/
theorem not_isZeroVertex_of_iso_value_structureSheaf {Y : Prestack k}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex (groundSemifree k))
    {x : (underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj x ≅ hoObj ((Prestack.underlyingEvaluation Y y).app _ (Prestack.structureSheaf Y))) :
    ¬ IsZeroVertex (underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) : SSet.{u + 1})
      x := by
  have hu : ((Prestack.underlyingEvaluation Y y).app _ (Prestack.structureSheaf Y)).1.1 =
      (unitSection k).app _ ((Prestack.dgPoints.algebra Y).app _ y) :=
    Prestack.evaluation_structureSheaf Y y
  revert x i hu
  generalize (Prestack.underlyingEvaluation Y y).app _ (Prestack.structureSheaf Y) = u
  revert u
  rw [hy]
  intro u x i hu hx
  obtain rfl : u = unitObject (groundSemifree k) :=
    Subtype.ext (Subtype.ext (hu.trans (unitSection_algebraVertex _)))
  have := quasicategory_moduleCategory (groundSemifree k)
  exact Prestack.ZeroOnPoint.not_subsingleton_end_ground (k := k)
    ⟨((isZero_hoObj hx).of_iso i.symm).eq_of_src⟩

/-- **D-modules supported in the zeros of a function**: for a function `f` on an affine scheme some
D-module has a fibre that is not zero exactly at the rational points where `f` is zero. -/
theorem exists_isZeroVertex_fibre_iff (R : CommAlgCat.{u} k) (f : R) :
    ∃ M : (Prestack.DMod (functorPrestack (coyoneda.obj (op R))) : SSet.{u + 1}) _⦋0⦌,
      ∀ φ : R ⟶ CommAlgCat.of k k,
        IsZeroVertex _ (((Prestack.DMod.functor k).map
          (functorPrestackMap (coyoneda.map φ.op)).op).app _ M) ↔ φ.hom f ≠ 0 := by
  obtain ⟨e, he⟩ := exists_deRham_functorPrestack_iso (k := k)
  let W := ClassicalPrestack.ofFunctor (coyoneda.obj (op R))
  let g : ∀ w : W.obj, W.p.obj w := fun w => w.2.hom f
  have hg {v w : W.obj} (ψ : v ⟶ w) : (W.p.map ψ).hom (g v) = g w :=
    congrArg (fun h : R ⟶ _ => h.hom f) ψ.2
  obtain ⟨N, -, hN⟩ := exists_localCohomology hg (Prestack.structureSheaf W.deRham)
  refine ⟨(Prestack.underlyingPullback (e _).hom).app _ N, fun φ => ?_⟩
  let P := coyoneda.obj (op (CommAlgCat.of k k))
  let q := (e P).hom ≫ ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap (coyoneda.map φ.op))
  have hq : ((Prestack.DMod.functor k).map (functorPrestackMap (coyoneda.map φ.op)).op).app _
      ((Prestack.underlyingPullback (e _).hom).app _ N) =
        (Prestack.underlyingPullback q).app _ N := by
    rw [show q = _ from (he _).symm]
    exact Subtype.ext (congrArg (fun p : (Prestack.QCohTensor W.deRham : SSet.{u + 1}) ⟶ _ =>
      p.app (op ⦋0⦌) N.1) (Prestack.pullback_comp _ (e _).hom).symm)
  -- at the image of a point of the de Rham prestack of the point `f` is the constant `φ f`
  let c (y : (Prestack.dgPoints (Prestack.deRham (functorPrestack P)) : SSet.{u + 1}) _⦋0⦌) :=
    (ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap (e P).hom).app _ y)).2.hom
  have hc (y) : g (ClassicalPrestack.classicalPointAt ((Prestack.dgPointsMap q).app _ y)) =
    c y (φ.hom f) := rfl
  rw [hq]
  refine (Prestack.isZeroVertex_underlyingPullback_iff q N).trans
    ⟨fun h hf => ?_, fun hf y => (hN ((Prestack.dgPointsMap q).app _ y)).1 ?_⟩
  · let v := algebraVertex (groundSemifree k)
    let S : CommAlgCat.{u} k := ((animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)
      ((toAnimated k).app _ v) : ComposableArrows (CommAlgCat.{u} k) 0).obj 0
    let y₀ : (Prestack.dgPoints (ClassicalPrestack.ofFunctor P).deRham : SSet.{u + 1}) _⦋0⦌ :=
      ⟨(⟨(ComposableArrows.mk₀ ⟨S, CommAlgCat.ofHom (Algebra.ofId k S)⟩, (toAnimated k).app _ v),
        ComposableArrows.ext₀ rfl⟩, v), rfl⟩
    let y := (Prestack.dgPointsMap (e P).inv).app _ y₀
    obtain ⟨i⟩ := (hN ((Prestack.dgPointsMap q).app _ y)).2
      (.inl ((hc y).trans ((congrArg (c y) hf).trans (map_zero _))))
    exact not_isZeroVertex_of_iso_value_structureSheaf rfl i (h y)
  · exact (hc y).symm ▸ (isUnit_iff_ne_zero.2 hf).map (c y)

end DerivedGeometry

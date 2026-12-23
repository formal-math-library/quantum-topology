import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.PathReplacementFibration

/-!
# The two base change squares of an integral transform

The square of `f : X ⟶ V` and the path replacement of `g : U ⟶ V` commutes strictly.  It is the
base change square of `g` along `f`, up to the equivalence of `U` with its path replacement, and
that of `f` along the projection of the path replacement, up to the comparison of the two fibre
products.  Pullback along both comparisons is an equivalence.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.pullbackTransformation_toPathReplacement`
* `DerivedGeometry.Prestack.fibreProduct.pullbackTransformation_toFibreProductProj`
* `DerivedGeometry.Prestack.fibreProduct.isEquivalence_underlyingPullback_toFibreProductProj`
* `DerivedGeometry.Prestack.pathReplacement.isEquivalence_underlyingPullback_snd`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- The comparison of the fibre product with that of the path replacement and `f`, by constant
paths. -/
noncomputable def fibreProduct.toFibreProductProj :
    fibreProduct f g ⟶ fibreProduct (pathReplacement.proj g) f :=
  ObjectProperty.homMk (pathFibreProduct.lift (pathFibreProduct.mapFirst f.hom g.hom)
    (pathFibreProduct.fst f.hom g.hom) (pathFibreProduct.mapFirst_fst f.hom g.hom))

/-- The comparison over the path replacement. -/
theorem fibreProduct.toFibreProductProj_fst :
    fibreProduct.toFibreProductProj f g ≫ fibreProduct.fst (pathReplacement.proj g) f =
      fibreProduct.toPathReplacement f g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pathFibreProduct.lift_projections
    _ _ (pathFibreProduct.mapFirst_fst f.hom g.hom)).1)

/-- The comparison over `X`. -/
theorem fibreProduct.toFibreProductProj_snd :
    fibreProduct.toFibreProductProj f g ≫ fibreProduct.snd (pathReplacement.proj g) f =
      fibreProduct.fst f g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pathFibreProduct.lift_projections
    _ _ (pathFibreProduct.mapFirst_fst f.hom g.hom)).2.1)

variable [Algebra ℚ k]

/-- **The square of the path replacement, as the base change square of `g` along `f`.** -/
theorem fibreProduct.pullbackTransformation_toPathReplacement :
    fibreProduct.pullbackTransformation f g =
      fibreProduct.pullbackTransformation (𝟙 V) g ≫
        underlyingPullback (fibreProduct.toPathReplacement f g) :=
  pullbackHomotopy_precomp _ _ _ _ (pathFibreProduct.mapFirst_homotopy f.hom g.hom).symm

/-- **The square of the path replacement, as the base change square of `f`.**  The transformation
of the latter restricts to the constant one. -/
theorem fibreProduct.pullbackTransformation_toFibreProductProj :
    fibreProduct.pullbackTransformation (pathReplacement.proj g) f ≫
        underlyingPullback (fibreProduct.toFibreProductProj f g) =
      CartesianMonoidalCategory.fst _ _ ≫
        underlyingPullback (fibreProduct.toPathReplacement f g ≫ pathReplacement.proj g) := by
  have h : CartesianMonoidalCategory.fst _ _ ≫
      Hom.points (fibreProduct.toPathReplacement f g ≫ pathReplacement.proj g) =
        (Hom.points (fibreProduct.toFibreProductProj f g) ▷ Δ[1]) ≫
          pathFibreProduct.homotopy (pathReplacement.proj g).hom f.hom :=
    (pathFibreProduct.lift_projections _ _ (pathFibreProduct.mapFirst_fst f.hom g.hom)).2.2.symm
  have hp : ((Hom.points (fibreProduct.toFibreProductProj f g) ▷ Δ[1]) ≫
      pathFibreProduct.homotopy (pathReplacement.proj g).hom f.hom) ≫ V.proj =
        CartesianMonoidalCategory.fst _ _ ≫ (fibreProduct f g).proj := by
    rw [← h, Category.assoc, Hom.points_proj]
  exact (pullbackHomotopy_precomp _ _ (fibreProduct.homotopy_proj _ _) hp rfl).symm.trans
    (pullbackHomotopy_const _ hp h.symm)

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- Pullback along the comparison of the two fibre products is an equivalence. -/
theorem fibreProduct.isEquivalence_underlyingPullback_toFibreProductProj :
    InfinityCat.IsEquivalence (underlyingPullback (fibreProduct.toFibreProductProj f g)) :=
  isEquivalence_underlying_pullback_of_fibrewise _
    (pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst f.hom g.hom U.property V.property)

/-- Pullback along the projection of a path replacement to the source is an equivalence. -/
theorem pathReplacement.isEquivalence_underlyingPullback_snd :
    InfinityCat.IsEquivalence (underlyingPullback (fibreProduct.snd (𝟙 V) g)) := by
  refine isEquivalence_underlying_pullback_of_fibrewise _ fun A => ?_
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    (f' := Limits.pullback.fst (pathReplacement g).proj (SSet.const A))
    (f := Limits.pullback.fst U.proj (SSet.const A)) ?_
    (pathFibreProduct.trivialFibrations_snd_id g.hom V.property))
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback U.proj (SSet.const A))
  rw [pullback.lift_snd, Category.comp_id]
  exact (congrArg (fun p => IsPullback _ _ p _) (Over.w _).symm).mp
    (IsPullback.of_hasPullback (pathReplacement g).proj (SSet.const A))

end DerivedGeometry.Prestack

import Canon.DerivedGeometry.ClassicalAmong.Extension.Sanity
import Canon.LanglandsStatement.RankOne.Poincare.Witnesses.FamilyClasses
import Canon.LanglandsStatement.RankOne.Poincare.Witnesses.LineClasses
import Canon.LanglandsStatement.RankOne.Poincare.Witnesses.PairsOfPoints
import Canon.Lemmas.LanglandsStatement.RankOne.GmCoordinates

/-!
# The prestack of maps to a classifying stack is the stack of line bundles

Let `Z` be the classifying stack of the multiplicative group over a field and `X` a separated
scheme.  The points of `Maps(X, Z)` over a separated scheme `W` are the line bundles on `W × X`.

## Main results

* `exists_lineClass_of_maps`: maps from `W` to `Maps(X, Z)` are line bundles on `W × X`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.TorsorValues
  DerivedGeometry.ClassicalExtensionSanity SatakeTheory.DerivedFoundations ClassicalLanglands

noncomputable section

namespace LanglandsSpectral.RankOne.LineBundleMaps

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section

variable {k : Type u} [CommRing k]

/-- The map of points of a map of schemes. -/
abbrev schemeMap {Y Y' : Over (Spec (CommRingCat.of k))} (h : Y' ⟶ Y) :
    (schemePrestack Y').toBasedCategory ⥤ᵇ (schemePrestack Y).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map h)

/-- The maps of points are functorial. -/
theorem animatedPointsMap_schemeMap_comp {Y Y' Y'' : Over (Spec (CommRingCat.of k))} (g : Y'' ⟶ Y')
    (h : Y' ⟶ Y) : animatedPointsMap (schemeMap g) ≫ animatedPointsMap (schemeMap h) =
      animatedPointsMap (schemeMap (g ≫ h)) := by
  rw [schemeMap, schemeMap, schemeMap, CategoryTheory.Functor.map_comp]
  rfl

/-- The points of a product of schemes, as pairs of points of the prestacks that they generate. -/
def pairUnit (W X : Over (Spec (CommRingCat.of k))) :
    (schemePrestack (W ⊗ X)).animatedPoints ⟶ Over.mk (pullback.snd
      (schemePrestack W).toPrestack.obj.hom (schemePrestack X).toPrestack.obj.hom ≫
        (schemePrestack X).toPrestack.obj.hom) :=
  Over.homMk (pullback.lift (animatedPointsMap (schemeMap (fst W X)) ≫ unit _).left
    (animatedPointsMap (schemeMap (snd W X)) ≫ unit _).left
      ((Over.w _).trans (Over.w _).symm)) (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
        rw [pullback.lift_snd_assoc]
        exact Over.w _)

end

variable {k : Type u} [Field k] [Algebra ℚ k] {Z : Prestack k}
  {η : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}

/-- **Maps to the classifying stack of the multiplicative group are line bundles**: the points of
the prestack of maps over a scheme `W` are the line bundles on `W × X`. -/
theorem exists_lineClass_of_maps (hη : IsClassifyingStack k (LaurentPolynomial k) η)
    (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom] :
    ∃ c : ∀ (W : Over (Spec (CommRingCat.of k))) [IsSeparated W.hom],
      ((schemePrestack W).toPrestack.obj ⟶
        mappingFibration (schemePrestack X).toPrestack.obj Z.obj) → (W ⊗ X).left.LineClass,
      (∀ (W : Over (Spec (CommRingCat.of k))) [IsSeparated W.hom], Function.Surjective (c W) ∧
        ∀ f g, c W f = c W g ↔ AreNaturallyEquivalentOver
          (mappingFibration (schemePrestack X).toPrestack.obj Z.obj).hom f.left g.left) ∧
      ∀ (W W' : Over (Spec (CommRingCat.of k))) [IsSeparated W.hom] [IsSeparated W'.hom]
        (h : W' ⟶ W) f, c W' ((toPrestackMap (schemeMap h)).hom ≫ f) =
          Scheme.LineClass.along (h ▷ X) (c W f) := by
  have := animatedAlgebras.quasicategory k
  have := algebraRat.charZero k
  have : Algebra.Smooth k (LaurentPolynomial k) :=
    CoordinateSystem.smooth_laurent k
  obtain ⟨ψ, hψ⟩ := exists_torsorsMap_isClassifyingStack hη
  obtain ⟨L, hL⟩ := exists_lineClasses ψ (isWeakEquivalence_fibre hη ψ hψ)
  have hsep : ∀ (W : Over (Spec (CommRingCat.of k))) [IsSeparated W.hom],
      IsSeparated (W ⊗ X).hom := fun W _ =>
    inferInstanceAs (IsSeparated (pullback.fst W.hom X.hom ≫ W.hom))
  have hloc : ∀ (Y : ClassicalPrestack k) (V : Over (animatedAlgebras k : SSet.{u + 1})),
      leftFibrations V.hom → IsLocalAlong (unit Y) V := fun Y V hV =>
    isLocalAlong_of_leftAnodyne (unit Y) (leftAnodyne_unit Y) hV
  have key := fun (W : Over (Spec (CommRingCat.of k))) =>
    mappingFibration.familyClass_surjective_and_eq_iff (κ := pairUnit W X)
      (schemePrestack W).toPrestack.property Z.property
      (isLocalAlong_pairs (fun _ => inferInstance) (isPullback_pointsMap_prod W X)
        (schemePrestack W).toPrestack.property (schemePrestack X).toPrestack.property Z.property
        (unit _) (hloc _) (unit _) (hloc _) (pairUnit W X)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  refine ⟨fun W _ f => (L (W ⊗ X)) (mappingFibration.familyClass (pairUnit W X) f),
    fun W _ => ⟨?_, fun f g => ?_⟩, fun W W' _ _ h f => ?_⟩
  · refine (L (W ⊗ X)).surjective.comp fun x => ?_
    obtain ⟨f, hf⟩ := (key W).1 x
    exact ⟨f, hf⟩
  · exact (L (W ⊗ X)).injective.eq_iff.trans ((key W).2 f g)
  · refine Eq.trans (congrArg (L (W' ⊗ X)) ?_) (hL (W ⊗ X) (W' ⊗ X) (h ▷ X) _)
    refine (mappingFibration.precomp_familyClass (κ := pairUnit W X)
      (toPrestackMap (schemeMap h)).hom (animatedPointsMap (schemeMap (h ▷ X))) ?_ ?_ f).symm
    · have e : (animatedPointsMap (schemeMap (fst W' X)) ≫ unit _) ≫
          (toPrestackMap (schemeMap h)).hom = animatedPointsMap (schemeMap (h ▷ X)) ≫
            animatedPointsMap (schemeMap (fst W X)) ≫ unit _ := by
        rw [Category.assoc, unit_naturality, ← Category.assoc, ← Category.assoc,
          animatedPointsMap_schemeMap_comp, animatedPointsMap_schemeMap_comp, whiskerRight_fst]
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (congrArg CommaMorphism.left e)).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
    · have e : animatedPointsMap (schemeMap (snd W' X)) ≫ unit _ =
          animatedPointsMap (schemeMap (h ▷ X)) ≫
            animatedPointsMap (schemeMap (snd W X)) ≫ unit _ := by
        rw [← Category.assoc, animatedPointsMap_schemeMap_comp, whiskerRight_snd]
      exact ((pullback.lift_snd _ _ _).trans (congrArg CommaMorphism.left e)).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm)

end LanglandsSpectral.RankOne.LineBundleMaps

end

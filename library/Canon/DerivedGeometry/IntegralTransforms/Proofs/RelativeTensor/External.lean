import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Trace
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedEquivalence
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.ChangeOfFactor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.CocontinuousActions
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.SelfProduct
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.Universal
import Canon.Lemmas.FurtherTheory.ExternalProduct.Components
import Canon.Lemmas.FurtherTheory.ExternalProduct.Multiplication
import Canon.Lemmas.FurtherTheory.QCModule.ModulePullback

/-!
# External products of sheaves on perfect stacks exhibit relative tensor products

For maps `f : X ⟶ Y` and `g : Z ⟶ Y` of perfect stacks over a commutative ring, the external
product of sheaves exhibits sheaves on the fibre product as the tensor product of sheaves on `X` and
on `Z` over sheaves on `Y` (Ben-Zvi, Francis and Nadler, Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.isRelativeTensor_fibreProductPullback`
* `DerivedGeometry.Prestack.isRelativeTensor_of_isExternalProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat FurtherTheory
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- An exterior product over the path replacement exhibits a relative tensor product, for the right
action given by any description of the edges of sheaves on `X` on which it acts. -/
private theorem isRelativeTensor_of_isExterior (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hZ : IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    {S : ((ihom (Δ[1] : SSet.{u + 1})).obj (associativeMonoidalTotal (qcProj X))).Subcomplex}
    (hS : S = rightSelfTensored (associativeMonoidal (qcProj X)))
    (hr : IsCocontinuouslyTensored.{u} (reversedMonoidal (associativeMonoidal (qcProj Y)))
      (Limits.pullback.fst (qcMonoidalPullback f) (S.ι ≫ arrowEnd _ 1)))
    {P : Limits.pullback (Limits.pullback.fst (qcMonoidalPullback f) (S.ι ≫ arrowEnd _ 1))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g))) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : SelfProduct.IsExterior S (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) P) :
    IsRelativeTensor.{u} (associativeMonoidal (qcProj Y))
      (Limits.pullback.fst (qcMonoidalPullback f) (S.ι ≫ arrowEnd _ 1))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g))) P := by
  subst hS
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g)
  have hW := isDeltaMonoidal_associativeMonoidal (qcProj (fibreProduct f g))
  have := hW.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  obtain ⟨hb, hu⟩ := isEquivalence_balancedRestriction_fibreProduct hX hY hZ f g
    ⟨isMonoidalFunctor_qcMonoidalPullback hq f,
      isMonoidalFunctor_qcMonoidalPullback hq (pathReplacement.proj g),
      isMonoidalFunctor_qcMonoidalPullback hq (fibreProduct.fst f g),
      isMonoidalFunctor_qcMonoidalPullback hq (fibreProduct.toPathReplacement f g),
      by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
        fibreProduct.toPathReplacement_proj], hP⟩
  exact
    { right := hr
      left := isCocontinuouslyTensored_qc (pathReplacement.proj g)
      quasicategory := quasicategory_fibre _ _
      hasSmallColimits := hasSmallColimits_qc (fibreProduct f g)
      isBalancedCocontinuous := hb
      universal := fun E _ hE => ⟨_, balancedRestriction_ι hb E, hu E fun _ hK =>
        hasColimitsOfShape_of_isCocomplete hE hK⟩ }

/-- Pullback to the fibre product followed by the tensor product there exhibits a relative tensor
product of sheaves on `X` and on the path replacement of `g`. -/
theorem isRelativeTensor_fibreProductPullback (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hZ : IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    {m : selfBar (associativeMonoidal (qcProj (fibreProduct f g))) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hm : IsBarMultiplication _ m) :
    IsRelativeTensor.{u} (associativeMonoidal (qcProj Y)) (qcRightModule f).hom
      (qcModule (pathReplacement.proj g)).hom (fibreProductPullback f g ≫ m) := by
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (fibreProduct f g)
  exact isRelativeTensor_of_isExterior hX hY hZ f g
    (ModuleReversal.rightSelfTensored_eq_selfTensored _).symm (isCocontinuouslyTensored_right_qc f)
    (SelfProduct.IsExterior.barMap_comp _ _ _ _ (SelfProduct.isExterior_of_isBarMultiplication
      (isDeltaMonoidal_associativeMonoidal (qcProj (fibreProduct f g))) hm))

/-- Pullback along constant paths is an equivalence on sheaves, over any commutative ring. -/
theorem isEquivalence_qcMonoidalPullback_constantPaths (g : Z ⟶ Y) :
    InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g)) := by
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})) (Y := NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isEquivalence_qcMonoidalPullback_incl g

/-- If pullback along a map over `Y` is an equivalence, so is the linear functor it gives. -/
theorem isEquivalence_underlying_modulePullback {U U' : Prestack k} {g : U ⟶ Y} {g' : U' ⟶ Y}
    {v : U' ⟶ U} (hv : v ≫ g = g') (he : InfinityCat.IsEquivalence (qcMonoidalPullback v))
    {L : (qcModule g).left ⟶ (qcModule g').left} (hL : IsModulePullback v (𝟙 Y) L) :
    InfinityCat.IsEquivalence hL.isLinearFunctor.underlying := by
  have hm := fun {V W : Prestack k} (e : V ⟶ W) => isMonoidalFunctor_associativeFunctor_qcPullback e
  have hL' : IsInducedModuleMap (associativeMonoidal (qcProj U)) (associativeMonoidal (qcProj U'))
      (qcMonoidalPullback g) (qcMonoidalPullback g') (qcMonoidalPullback v) L :=
    ⟨hL.1.trans ((congrArg (_ ≫ ·) (associativeFunctor_qcPullback_id Y)).trans
      (Category.comp_id _)), hL.2⟩
  exact hL'.isEquivalence_underlying (hm g).1 (hm g).2.1 (hm g').2.1 (hm g).2.2 (hm v).2.2
    (FurtherTheory.associativeFunctor_qcPullback_comp hv) hL.isLinearFunctor
    (isEquivalence_fibreMap_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
      v he)

/-- Pullback of the last entry along a map over `Y`, as a functor of bar constructions. -/
theorem barMap_modulePullback {U U' : Prestack k} {g : U ⟶ Y} {g' : U' ⟶ Y} {v : U' ⟶ U}
    (hv : v ≫ g = g') {L : (qcModule g).left ⟶ (qcModule g').left}
    (hL : IsModulePullback v (𝟙 Y) L) (f : X ⟶ Y) :
    InfinityCat.barMap (qcRightModule f).hom L hL.isLinearFunctor.1 =
      FurtherTheory.barMap (𝟙 _) (𝟙 _) (associativeFunctor (qcPullback v) (qcPullback_proj v))
        ⟨Category.id_comp _, fun _ he => he⟩ (isMonoidalFunctor_associativeFunctor_qcPullback v).2.2
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((FurtherTheory.associativeFunctor_qcPullback_comp hv).trans
          (Category.id_comp _).symm) := by
  have hid : (ihom (Δ[1] : SSet.{u + 1})).map (𝟙 (associativeMonoidalTotal (qcProj X))) = 𝟙 _ :=
    (ihom _).map_id _
  refine bar_hom_ext (Eq.trans ?_ (barMap_scalars _ _ _ _).symm)
    (Eq.trans ?_ (barMap_firstEdge _ _ _ _).symm) (Eq.trans ?_ (barMap_lastEdge _ _ _ _).symm)
  · rw [Category.comp_id]
    exact barMap_fst_assoc _ _ _
  · rw [hid, Category.comp_id]
    exact barMap_fst_assoc _ _ _
  · refine (barMap_snd_assoc _ _ _).trans (congrArg (Limits.pullback.snd _ _ ≫ ·) ?_)
    exact hL.2.trans (Category.assoc _ _ _)

/-- **External products exist.** -/
theorem exists_isExternalProduct (f : X ⟶ Y) (g : Z ⟶ Y) : ∃ P, IsExternalProduct f g P := by
  have := isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (fibreProduct f g)
  have hW := isDeltaMonoidal_associativeMonoidal (qcProj (fibreProduct f g))
  obtain ⟨m, hm⟩ := exists_isBarMultiplication hW
  have := hW.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  have : SSet.Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  have hl := (isCocontinuouslyTensored_qc (pathReplacement.proj g)).tensored
  have hv := pathReplacement.incl_proj g
  obtain ⟨L, hL⟩ := exists_isModulePullback (hv.trans (Category.comp_id g).symm)
  obtain ⟨G, hG, K, -, -, ⟨K₀, K₁, hK, hKi⟩, -⟩ := hL.isLinearFunctor.exists_linear_inverse hl
    (isCocontinuouslyTensored_qc g).tensored (isEquivalence_underlying_modulePullback hv
      (isEquivalence_qcMonoidalPullback_constantPaths g) hL)
  have : InnerFibration (qcModule (pathReplacement.proj g)).hom := hl.isIsofibration.2.2.1
  refine ⟨InfinityCat.barMap _ G hG.1 ≫ fibreProductPullback f g ≫ m, m, hm, ?_⟩
  have e := (areNaturallyEquivalent_barMap_comp (r := (qcRightModule f).hom) hL.isLinearFunctor.1
    hG.1 K₀ K₁ hK hKi).comp_right (fibreProductPullback f g ≫ m)
  rw [constantPathsPullback, ← barMap_modulePullback hv hL]
  rwa [Category.id_comp, Category.assoc] at e

/-- **External products of sheaves on perfect stacks exhibit relative tensor products.** -/
theorem isRelativeTensor_of_isExternalProduct (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hZ : IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    {P : Limits.pullback (qcRightModule f).hom (qcModule g).hom ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : IsExternalProduct f g P) :
    IsRelativeTensor.{u} (associativeMonoidal (qcProj Y)) (qcRightModule f).hom
      (qcModule g).hom P := by
  obtain ⟨m, hm, h⟩ := hP
  have hv := pathReplacement.incl_proj g
  obtain ⟨L, hL⟩ := exists_isModulePullback (hv.trans (Category.comp_id g).symm)
  rw [constantPathsPullback, ← barMap_modulePullback hv hL] at h
  exact (isRelativeTensor_fibreProductPullback hX hY hZ f g hm).of_barMap
    (isCocontinuouslyTensored_qc g) hL.isLinearFunctor
    (isEquivalence_underlying_modulePullback hv
      (isEquivalence_qcMonoidalPullback_constantPaths g) hL) h

end DerivedGeometry.Prestack

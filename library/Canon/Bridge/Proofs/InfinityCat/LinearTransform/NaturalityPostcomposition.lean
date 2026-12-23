import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFunctorValues
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Naturality
import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition

/-!
# Integral transforms commute with postcomposition

For monoidal functors `v : C ⟶ C'` under `A` and `k : E ⟶ E'` forming a commutative square with
invertible exchange, `v` preserving small colimits, the induced map of tensored infinity-categories
acts on colimit-preserving linear functors, and carries the integral transform of a kernel to that
of its image.

## Main results

* `InfinityCat.IsInducedModuleMap.preservesSmallColimits_underlying`
* `InfinityCat.IsIntegralTransform.commutesWithPostcomposition`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B C C' E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {qE' : E' ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {g' : A ⟶ C'} {hB : B ⟶ E} {hB' : B ⟶ E'}
  {hC : C ⟶ E} {hC' : C' ⟶ E'} {v : C ⟶ C'} {k : E ⟶ E'}
  {S : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qC' g'}

open leftModuleOfFunctor in
/-- The map induced by a monoidal functor that preserves small colimits preserves them on
underlying infinity-categories. -/
theorem IsInducedModuleMap.preservesSmallColimits_underlying (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqC' : IsDeltaMonoidal 1 qC') (hg : IsMonoidalFunctor p qC g)
    (hv : IsMonoidalFunctor qC qC' v) (hgv : g ≫ v = g')
    (hS : IsInducedModuleMap qC qC' g g' v S)
    (hSl : IsLinearFunctor p (toAlgebra qC g) (toAlgebra qC' g') S)
    (hvc : SSet.PreservesSmallColimits.{w} (fibreMap v hv.1 (NDelta.corolla 1))) :
    SSet.PreservesSmallColimits.{w} hSl.underlying := by
  subst hgv
  have hg' : IsMonoidalFunctor p qC' (g ≫ v) :=
    ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  have := quasicategory_nDelta_one.{u}
  have := hqC.isCoCartesianFibration.1
  have := hqC'.isCoCartesianFibration.1
  have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
  have := (hg'.isLeftTensored_module hp hqC').isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC' (g ≫ v)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 qC : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC' (NDelta.pt.{u} fun _ : Fin 1 => ⦋0 + 1⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hC₀ : IsEquivalence (fibreSource hg.1 0 :
      (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶ deltaUnderlying 1 qC) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  have hC₁ : IsEquivalence (fibreSource hg'.1 0 :
      (tensoredUnderlying p (toAlgebra qC' (g ≫ v)) : SSet.{u}) ⟶ deltaUnderlying 1 qC') :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqC' hg')
  refine preservesSmallColimits_of_comp_isEquivalence hC₁ ?_
  have e : hSl.underlying ≫ fibreSource hg'.1 0 =
      fibreSource hg.1 0 ≫ fibreMap v hv.1 (NDelta.corolla 1) := by
    refine (cancel_mono (deltaUnderlying 1 qC').ι).1 ?_
    have h₀ : fibreSource hg.1 0 ≫ (deltaUnderlying 1 qC).ι =
        (tensoredUnderlying p (toAlgebra qC g)).ι ≫ source qC g := fibreMapTo_ι _ _ _
    have h₁ : fibreSource hg'.1 0 ≫ (deltaUnderlying 1 qC').ι =
        (tensoredUnderlying p (toAlgebra qC' (g ≫ v))).ι ≫ source qC' (g ≫ v) :=
      fibreMapTo_ι _ _ _
    have h₂ : hSl.underlying ≫ (tensoredUnderlying p (toAlgebra qC' (g ≫ v))).ι =
        (tensoredUnderlying p (toAlgebra qC g)).ι ≫ S := rfl
    have h₃ : fibreMap v hv.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 qC').ι =
        (deltaUnderlying 1 qC).ι ≫ v := rfl
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsMonoidalFunctor.moduleMap_source hS.2)).trans
          (Category.assoc _ _ _).symm)))))).trans (((congrArg (· ≫ v) h₀).symm).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).symm.trans
              (Category.assoc _ _ _).symm)))
  exact (congrArg (fun m => SSet.PreservesSmallColimits.{w} m) e).mpr
    (PresentableObj.preservesSmallColimits_comp hC₀.preservesSmallColimits hvc)

open leftModuleOfFunctor in
/-- **Integral transforms commute with postcomposition.** -/
theorem IsIntegralTransform.commutesWithPostcomposition (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hqC' : IsDeltaMonoidal 1 qC') (hqE' : IsDeltaMonoidal 1 qE') {h : hC ≫ qE = qC}
    {h' : hC' ≫ qE' = qC'} (hv : IsMonoidalFunctor qC qC' v) (hk : IsMonoidalFunctor qE qE' k)
    (hgv : g ≫ v = g') (hBk : hB ≫ k = hB') (hsq : hC ≫ k = v ≫ hC')
    (hvc : SSet.PreservesSmallColimits.{w} (fibreMap v hv.1 (NDelta.corolla 1)))
    (hBC : ∀ (c : C _⦋0⦌) (e : E _⦋1⦌), IsRightAdjointValue hC h c e →
      IsRightAdjointValue hC' h' (v.app _ c) (k.app _ e))
    (hS : IsInducedModuleMap qC qC' g g' v S)
    {κ : (deltaUnderlying 1 qE : SSet.{u}) ⟶ deltaUnderlying 1 qE'}
    (hκ : κ ≫ (deltaUnderlying 1 qE').ι = (deltaUnderlying 1 qE).ι ≫ k)
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    {Φ' : (deltaUnderlying 1 qE' : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC' g')}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (hΦ' : IsIntegralTransform p qB f g' hB' hC' h' Φ') :
    CommutesWithPostcomposition S κ Φ Φ' := by
  subst hgv hBk
  obtain rfl : κ = fibreMap k hk.1 (NDelta.corolla 1) :=
    (cancel_mono (deltaUnderlying 1 qE').ι).1 (hκ.trans rfl)
  have hg := hΦ.2.1
  have hSl : IsLinearFunctor p (toAlgebra qC g) (toAlgebra qC' (g ≫ v)) S :=
    ⟨hS.1, fun _ he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hS.1 hS.2 hv hg
      hp.isCoCartesianFibration hqC.isCoCartesianFibration hqC'.isCoCartesianFibration he⟩
  let L := cocontinuousPostcomposition.{w} (r := toAlgebra qB f) hSl
    (hS.preservesSmallColimits_underlying hp hqC hqC' hg hv rfl hSl hvc)
  have hL : L ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map S := rfl
  refine ⟨Φ ≫ L, (Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hL), ?_⟩
  exact hΦ.areNaturallyEquivalent_map hp hqB hqE hqC' hqE' hk hsq hBC hS.1 hS.2 hΦ'
    ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hL))

end InfinityCat

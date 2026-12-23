import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.BarComponents
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMapEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedEquivalence
import Canon.InfinityCat.ExteriorProduct
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Exterior products and equivalent factors

Let `v : C' ⟶ C` be a monoidal functor under `A` that is an equivalence of underlying
infinity-categories.  An exterior product on `B ×_A C'` that exhibits a relative tensor product
gives one on `B ×_A C`: in one direction by the inverse of the induced linear functor, in the
other by composing with it (Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld
centers*, Section 4).

## Main results

* `InfinityCat.IsExteriorProduct.exists_pushforward`: along `v`.
* `InfinityCat.IsExteriorProduct.exists_restriction`: along a functor into the second factor.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

open leftModuleOfFunctor in
/-- The induced map of bar constructions carries the sides of one to those of the other. -/
theorem functorBar.barMap_sides {A B C C' E : SSet.{u}} {qB : B ⟶ NDelta.{u} 1}
    {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {g' : A ⟶ C'}
    {hB : B ⟶ E} {hC' : C' ⟶ E} {v : C ⟶ C'}
    {S : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qC' g'}
    (hS : IsInducedModuleMap qC qC' g g' v S) :
    barMap (rightModuleOfFunctor.toAlgebra qB f) S hS.1 ≫ functorBar.sides qB qC' f g' hB hC' =
      functorBar.sides qB qC f g hB (v ≫ hC') := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [functorBar.sides, functorBar.sides, Category.assoc, lift_fst, lift_fst, barMap_fst_assoc]
  · rw [functorBar.sides, functorBar.sides, Category.assoc, lift_snd, lift_snd, barMap_snd_assoc,
      reassoc_of% hS.2, Functor.map_comp]

variable {A B C C' E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {g : A ⟶ C} {g' : A ⟶ C'} {hB : B ⟶ E} {v : C ⟶ C'}
  (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC)
  (hqC' : IsDeltaMonoidal 1 qC') (hqE : IsDeltaMonoidal 1 qE) (hv : IsMonoidalFunctor qC qC' v)
  (hgv : g ≫ v = g') (he : IsEquivalence (fibreMap v hv.1 (NDelta.corolla 1)))

include hp hqB hqC hqC' hqE hv hgv he

open leftModuleOfFunctor in
/-- **An exterior product exhibiting a relative tensor product moves along an equivalence of the
second factor.** -/
theorem IsExteriorProduct.exists_pushforward {hC : C ⟶ E}
    {P₀ : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP₀ : IsExteriorProduct qB qC qE f g hB hC p P₀)
    (hR₀ : IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f) (toAlgebra qC g)
      P₀) :
    ∃ (P : functorBar qB qC' f g' ⟶ (deltaUnderlying 1 qE : SSet.{u}))
      (J : functorBar qB qC f g ⟶ functorBar qB qC' f g')
      (S : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qC' g'),
      IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f) (toAlgebra qC' g') P ∧
        IsInducedModuleMap qC qC' g g' v S ∧
        J ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        J ≫ pullback.snd _ _ = pullback.snd _ _ ≫ S ∧
        IsExteriorProduct qB qC qE f g hB hC p (J ≫ P) := by
  obtain ⟨hf, hg, hhB, hhC, hfg, hPeq⟩ := hP₀
  have hg' : IsMonoidalFunctor p qC' g' := by
    subst hgv
    exact ⟨hg.comp_proj hv, fun e he => hv.2 _ (hg.2 e he)⟩
  have hA := hp.isCoCartesianFibration
  obtain ⟨S, hS, hSl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor hA
    hqC.isCoCartesianFibration hqC'.isCoCartesianFibration hg hv hgv
  obtain ⟨P, hP, hJP⟩ := hR₀.exists_of_linearEquivalence
    (hf.isCoCartesianFibration_rightModule hA hqB.isCoCartesianFibration)
    (fun e => hf.isCoCartesianEdge_rightModule_toAlgebra hA hqB.isCoCartesianFibration)
    (hg.isLeftTensored_module hp hqC) (hg'.isLeftTensored_module hp hqC') hSl
    (hS.isEquivalence_underlying hp hqC hqC' hg hv hgv hSl he)
  refine ⟨P, barMap _ S hS.1, S, hP, hS, barMap_fst _ _, barMap_snd _ _,
    hf, hg, hhB, hhC, hfg, ?_⟩
  have := quasicategory_nDelta_one.{u}
  have := hqE.isCoCartesianFibration.1
  have : Quasicategory E := quasicategory_of_innerFibration qE
  exact ((hJP.comp_right (deltaUnderlying 1 qE).ι).comp_left _).trans hPeq

omit hqE in
open leftModuleOfFunctor in
/-- **An exterior product exhibiting a relative tensor product restricts along an equivalence
into the second factor.** -/
theorem IsExteriorProduct.exists_restriction {hC' : C' ⟶ E} (hg : IsMonoidalFunctor p qC g)
    {P' : functorBar qB qC' f g' ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP' : IsExteriorProduct qB qC' qE f g' hB hC' p P')
    (hR' : IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f) (toAlgebra qC' g')
      P') :
    ∃ P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u}),
      IsExteriorProduct qB qC qE f g hB (v ≫ hC') p P ∧
        IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f) (toAlgebra qC g) P := by
  obtain ⟨hf, hg', hhB, hhC', hfg, W, W₀, W₁, hW⟩ := hP'
  have hA := hp.isCoCartesianFibration
  obtain ⟨S, hS, hSl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor hA
    hqC.isCoCartesianFibration hqC'.isCoCartesianFibration hg hv hgv
  have hN := hg.isLeftTensored_module hp hqC
  have hN' := hg'.isLeftTensored_module hp hqC'
  obtain ⟨G, hG, H, K, hGe, ⟨H₀, H₁, hH, hHi⟩, -⟩ := hSl.exists_linear_inverse hN hN'
    (hS.isEquivalence_underlying hp hqC hqC' hg hv hgv hSl he)
  obtain ⟨P, hP, hJP⟩ := hR'.exists_of_linearEquivalence
    (hf.isCoCartesianFibration_rightModule hA hqB.isCoCartesianFibration)
    (fun e => hf.isCoCartesianEdge_rightModule_toAlgebra hA hqB.isCoCartesianFibration)
    hN' hN hG hGe
  obtain ⟨hT, -⟩ := hR'.1
  have := hN.isIsofibration.2.2.1
  have hGS := areNaturallyEquivalent_barMap_comp (r := rightModuleOfFunctor.toAlgebra qB f)
    hSl.1 hG.1 H₀ H₁ hH hHi
  refine ⟨barMap _ S hS.1 ≫ P', ⟨hf, hg, hhB,
    ⟨hv.comp_proj hhC', fun e he => hhC'.2 _ (hv.2 e he)⟩,
    by rw [reassoc_of% hgv, hfg], ?_⟩, hP.of_areNaturallyEquivalent ?_⟩
  · let k := pullback.map (functorBar.sides qB qC f g hB (v ≫ hC')) (exteriorSquares.sides qE)
      (functorBar.sides qB qC' f g' hB hC') (exteriorSquares.sides qE) (barMap _ S hS.1) (𝟙 _)
      (𝟙 _) (by rw [Category.comp_id, functorBar.barMap_sides hS])
      (by rw [Category.comp_id, Category.id_comp])
    have h := AreNaturallyEquivalent.comp_left (⟨W, W₀, W₁, hW⟩ : AreNaturallyEquivalent _ _) k
    simp only [k, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
      Category.comp_id] at h
    simpa only [Category.assoc] using h
  · have h := hGS.comp_right P
    rw [Category.assoc, Category.id_comp] at h
    exact h.symm.trans (hJP.comp_left _)

end InfinityCat

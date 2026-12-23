import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeLeftAdjoint
import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.Presentable
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.Bilinear
import Canon.Bridge.Proofs.InfinityCat.TensorPairing.FreeComparisonUnit
import Canon.InfinityCat.TensorPairing.Statements
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.InfinityCat.ModuleFunctorComposition
import Canon.Lemmas.InfinityCat.RelativeTensor.ModuleInvariance
import Canon.Lemmas.InfinityCat.TensorPairingExistence.BarConstruction
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Existence
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.TensorProduct
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.Transposed

/-!
# Tensoring with a category of modules: proof

The free left adjoints to the underlying functors of left modules and the freeness of the pairing
on free modules are fed into the recognition of tensor products by adjunctions (Lurie, *Higher
algebra*, Theorem 4.8.4.6).

## Main results

* `InfinityCat.leftModules_moduleTensorProduct_proved`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- An underlying functor of left modules has a left adjoint over both bases that preserves
coCartesian edges. -/
theorem leftModuleFamily.exists_leftAdjoint_underlying {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)
    (h : IsCommutativeModule q s r) :
    ∃ (U : leftModuleFamily q s r A ⟶ M)
      (F : (⟨M, h.quasicategory⟩ : SSet.QCat.{u}) ⟶
          ⟨leftModuleFamily q s r A, quasicategory A h⟩)
      (adj : InfinityCat.Adjunction F (ObjectProperty.homMk U)),
      IsUnderlyingFunctor q s r A U ∧
      adj.IsOver (lift s r) (lift (toBase q s r A) (toAlgebra q s r A)) ∧
      ∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge (toBase q s r A) (F.hom.app _ e) := by
  obtain ⟨U, hU⟩ := exists_underlyingFunctor (A := A) h
  obtain ⟨F, adj, hadj, hF, -⟩ := hU.exists_adjunction_isOver h
  refine ⟨U, F, adj, hU, ?_, hF⟩
  have := hadj.comp_base (lift (pullback.snd q NMarked.collapse) (pullback.fst q NMarked.collapse))
  simpa only [comp_lift, pullback.lift_snd, pullback.lift_fst] using this

/-- Tensoring with a category of modules (Lurie, *Higher algebra*, Theorem 4.8.4.6).

Route: Lurie's comparison of the two forgetful functors, read through the universal property of
the tensor product in `FurtherNotions.isModuleTensorProduct_of_adjunctions`; by result cited:
* the functor of Construction 4.8.4.4: `IsCommutativeModule.nonempty_tensorPairing`; by
  `IsTensorPairing.areNaturallyEquivalent` it is the balanced value of the functor of pairs of
  `pairingPairs.exists_isTensor`, for which the theorem is proved; the tensor product is given by
  Lemma 4.8.4.3, so, a departure, the comparison is made between the functor categories out of both
  sides and the existence of the tensor product is not used.
* Lemma 4.8.4.10 and Corollary 4.2.4.8 (free modules, a linear left adjoint relative to the
  bases): `SectionKan.exists_free_arrow`, `leftModuleFamily.exists_leftAdjoint_underlying`,
  `Adjunction.IsOver.isCocontinuousModuleFunctor`.
* Corollaries 4.2.3.2 and 4.2.3.5 (conservative forgetful functors preserving colimits):
  `leftModuleFamily.IsUnderlyingFunctor.isConservative_fibreMap`,
  `leftModuleFamily.IsUnderlyingFunctor.isCocontinuousModuleFunctor`,
  `leftModuleFamily.isPresentableCommutativeModule`.
* `M` as its own tensor product with `C`:
  `FurtherNotions.isEquivalence_balancedRestriction_of_isSelfAction`.
* Corollary 4.7.3.16: `isEquivalence_sectionsPrecomposition_of_adjunctions`, in place of
  monadicity of the tensor product over `M`.  Step (d) of the proof, with bar resolutions, is
  replaced by generation under colimits by free modules,
  `FurtherNotions.isConservative_balancedFunctors_barMap`; step (e) is that the pairing takes a free
  module and an object to a free module, `pairingPairs.IsTensor.isFreeArrow_zeroValue`, read as
  the universality in `pairingPairs.IsTensor.exists_transformation_universal`. -/
theorem leftModules_moduleTensorProduct_proved
    (C : SymmetricMonoidalInfinityCategory.{w + 1})
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {M : SSet.{w + 1}}
    (s : M ⟶ NMarked.{w + 1} Unit) (r : M ⟶ C.total)
    (hM : IsPresentableCommutativeModule.{w} C.proj s r)
    (A : (algebraObjects (associativeMonoidal C.proj)) _⦋0⦌) :
    Nonempty (TensorPairing C.proj s r A) ∧
      ∀ P : TensorPairing C.proj s r A,
        IsModuleTensorProduct.{w} C.proj
          (leftModuleFamily.toBase C.proj (selfModule.toBase C.proj)
            (selfModule.toAlgebra C.proj) A)
          (leftModuleFamily.toAlgebra C.proj (selfModule.toBase C.proj)
            (selfModule.toAlgebra C.proj) A)
          s r
          (leftModuleFamily.toBase C.proj s r A) (leftModuleFamily.toAlgebra C.proj s r A)
          P.map := by
  refine ⟨hM.1.nonempty_tensorPairing A, fun T => ?_⟩
  -- a functor of pairs with the same balanced value
  obtain ⟨P, hP⟩ := pairingPairs.exists_isTensor A hM.1
  have hS := selfModule.isPresentableCommutativeModule C hC
  have hN := leftModuleFamily.isPresentableCommutativeModule C A hC hS
  have hT := leftModuleFamily.isPresentableCommutativeModule C A hC hM
  obtain ⟨U, F, adj, hU, hadj, hFc⟩ := leftModuleFamily.exists_leftAdjoint_underlying A hM.1
  obtain ⟨U₁, F₁, adj₁, hU₁, hadj₁, hF₁c⟩ := leftModuleFamily.exists_leftAdjoint_underlying A hS.1
  -- the infinity-categories involved
  have := hM.1.quasicategory
  have := hS.1.quasicategory
  have := leftModuleFamily.quasicategory A hM.1
  have : Quasicategory (algebraModules C.proj A) := leftModuleFamily.quasicategory A hS.1
  have : Quasicategory NFin.{w + 1} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{w + 1} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{w + 1} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have := hM.1.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have := hM.1.isCoCartesianFibration.1
  have := hS.1.isCoCartesianFibration.1
  have := hN.1.isCoCartesianFibration.1
  have := hT.1.isCoCartesianFibration.1
  have := hM.1.innerFibration_lift
  have := hT.1.innerFibration_lift
  have hds := bilinearDomain.isCoCartesianFibration_toBase hS.1.comp_eq hS.1.isCoCartesianFibration
    hS.1.isCoCartesianEdge_map hM.1
  have hdn := bilinearDomain.isCoCartesianFibration_toBase hN.1.comp_eq hN.1.isCoCartesianFibration
    hN.1.isCoCartesianEdge_map hM.1
  have : Quasicategory (selfDomain C.proj s r) :=
    @quasicategory_of_innerFibration _ _ _ hds.1 inferInstance
  have : Quasicategory (pairingPairs C.proj s r A) :=
    @quasicategory_of_innerFibration _ _ _ hdn.1 inferInstance
  have := quasicategory_fibre (leftModuleFamily.toBase C.proj s r A) (NMarked.pt 0)
  -- the underlying functors and the free ones
  have hFl := hadj.isCocontinuousModuleFunctor.{w} hFc
  have hF₁l := hadj₁.isCocontinuousModuleFunctor.{w} hF₁c
  have hUl := hU.isCocontinuousModuleFunctor hM
  have hU₁l := hU₁.isCocontinuousModuleFunctor hS
  obtain ⟨_, hUs, _, hUp⟩ := id hUl
  obtain ⟨_, hU₁s, _, hU₁p⟩ := id hU₁l
  have hUc := hU.isConservative_fibreMap hM.1
  have hU₁c := hU₁.isConservative_fibreMap hS.1
  have hPb := hP.isBilinearFunctor hM hN.1 hU hU₁ hUc hUp hU₁p
    (FurtherTheory.hasSmallColimits_of_hasColimitsOfShape fun _ hK =>
      hT.hasColimitsOfShape_fibre hK)
  obtain ⟨hPr, hPs, -⟩ := modulePairs.isBilinearFunctor_iff.1 hPb
  -- the pairing restricts to the action on free modules
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action hM.1
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθi, hu⟩ := hP.exists_transformation_universal hM.1 ha hU hU₁ hadj hFc
    hadj₁ hF₁c
  obtain ⟨ν, hν₀, hν₁, hν, hνi, hmate⟩ := FurtherNotions.exists_transformation_of_free (act := act)
    (P := P) hadj (bilinearDomain.isOver_mapFstAdjunction_keepBoth s r hadj₁)
    (by rw [comp_lift, ha.comp_base, ha.comp_algebra])
    (by rw [comp_lift, hPs, hPr]) hθ hθ₀ hθ₁ hθi hu
  have hprod := FurtherNotions.isModuleTensorProduct_of_adjunctions hN hM hT hadj₁ hF₁l hU₁l hU₁s hU₁c
    hS hadj hFl hUl hUs hUc ha hPb hν hν₀ hν₁ hνi fun l _ => hmate l
  obtain ⟨_, hT₀, hT₁⟩ := T.isTensorPairing
  exact hprod.of_areNaturallyEquivalent T.map_toAlgebra T.map_toBase T.isCoCartesianEdge_map hT₀
    fun _ hQ => (hP.isTensorPairing hQ).areNaturallyEquivalent hT₁

end InfinityCat

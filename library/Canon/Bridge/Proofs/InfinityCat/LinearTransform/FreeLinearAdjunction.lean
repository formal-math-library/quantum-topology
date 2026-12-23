import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfDualisables
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeAdjoint
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.PresentableModule
import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.LinearAdjoint.ColimitMate
import Canon.Lemmas.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Linear adjunctions of free functors

Let `g : A ⟶ C` be a monoidal functor of presentably symmetric monoidal infinity-categories, `A`
generated under colimits by dualisable objects, whose right adjoint `g_*` preserves small colimits.
For `c` dualisable in `C` the free linear functor `a ↦ g a ⊗ c` is left adjoint, among linear
functors over `A`, to `w ↦ g_* (c^∨ ⊗ w)` (Ben-Zvi–Francis–Nadler, *Integral transforms and
Drinfeld centers*, proof of Theorem 4.7).

## Main results

* `InfinityCat.exists_free_linearAdjunction`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- The identity restricts to the identity of a fibre. -/
private theorem fibreMap_id {X S : SSet.{u}} (q : X ⟶ S) (s : S _⦋0⦌) (h : 𝟙 X ≫ q = q) :
    fibreMap (𝟙 X) h s = 𝟙 _ := by
  rw [← cancel_mono (fibre q s).ι, fibreMap, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]

variable {𝒜 C : SymmetricMonoidalInfinityCategory.{u}}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal C.proj}

open leftModuleOfFunctor in
/-- **The linear adjunction of a free functor at a dualisable object.** -/
theorem exists_free_linearAdjunction
    (hg : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal C.proj) g)
    (hA : 𝒜.IsPresentablySymmetricMonoidal.{w}) (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (InfinityCat.underlying 𝒜.proj : SSet.{u}))
    (hdual : ∀ x : (InfinityCat.underlying 𝒜.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable 𝒜.proj x)
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT : C.IsTensorProduct T)
    [hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _))]
    [hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g)]
    [hA₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u})]
    {gs : C.underlyingQCat ⟶ (⟨_, hA₀⟩ : QCat.{u})}
    (adjg : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap g hg.1 (NDelta.corolla 1) ≫ associativeUnderlying C.proj) :
        (⟨_, hA₀⟩ : QCat.{u}) ⟶ C.underlyingQCat) gs)
    (hgs : SSet.PreservesSmallColimits.{w} gs.hom)
    {c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (hc : IsDualisable C.proj ((associativeUnderlying C.proj).app _ c)) :
    ∃ (c' : (underlying C.proj : SSet.{u}) _⦋0⦌)
      (F : (⟨_, hM⟩ : QCat.{u}) ⟶ ⟨_, hN⟩) (G : (⟨_, hN⟩ : QCat.{u}) ⟶ ⟨_, hM⟩)
      (hF : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _)) (toAlgebra _ g)
        F.hom)
      (hG : IsLinearFunctor (associativeMonoidal 𝒜.proj) (toAlgebra _ g) (toAlgebra _ (𝟙 _))
        G.hom)
      (adj : InfinityCat.Adjunction F G),
      IsLinearAdjunction (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _)) (toAlgebra _ g) adj ∧
      IsDualPair (homotopyIndex C.proj)
          (Truncated.HomotopyCategory.mk ((associativeUnderlying C.proj).app _ c).1)
          (Truncated.HomotopyCategory.mk c'.1) ∧
      (∀ {T₂ : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⊗
          (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⟶
          (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})},
        IsMonoidalProduct (associativeMonoidal C.proj) T₂ →
          AreNaturallyEquivalent (hF.underlying ≫ fibreSource hg.1 0)
            (lift (fibreSource (IsMonoidalFunctor.id _).1 0 ≫
              fibreMap g hg.1 (NDelta.corolla 1)) (SSet.const c) ≫ T₂)) ∧
      SSet.PreservesSmallColimits.{w} hG.underlying ∧
      AreNaturallyEquivalent (hG.underlying ≫ fibreSource (IsMonoidalFunctor.id _).1 0)
        ((fibreSource hg.1 0 ≫ associativeUnderlying C.proj) ≫
          (lift (SSet.const c') (𝟙 _) ≫ T) ≫ gs.hom) := by
  have := 𝒜.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have hp := isDeltaMonoidal_associativeMonoidal 𝒜.proj
  have hq := isDeltaMonoidal_associativeMonoidal C.proj
  have hid := IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)
  have hlM := hid.isLeftTensored_module hp hp
  have hlN := hg.isLeftTensored_module hp hq
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  have := hlM.isCoCartesianFibration.1
  have := hlN.isCoCartesianFibration.1
  have := quasicategory_fibre (associativeMonoidal C.proj) (NDelta.corolla.{u} 1)
  have : Quasicategory (underlying C.proj : SSet.{u}) := C.underlyingQCat.property
  have : Quasicategory (underlying 𝒜.proj : SSet.{u}) := 𝒜.underlyingQCat.property
  let hM₀ : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) := quasicategory_fibre _ _
  let hN₀ : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨_, PA, hAP, hPA, hPAc⟩ := hA.exists_product
  obtain ⟨_, PC, hCP, hPC, hPCc⟩ := hC.exists_product
  have heC : IsEquivalence (associativeUnderlying C.proj) :=
    @isEquivalence_of_isIso _ _ _ (isIso_associativeUnderlying C.proj) inferInstance
  have hpM : IsPresentablyLeftTensored.{w} (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) := by
    refine hid.isPresentablyLeftTensored_module hp hAP ?_ hPA hPAc
    rw [fibreMap_id]
    exact (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits
  have hpN : IsPresentablyLeftTensored.{w} (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal C.proj) g) :=
    hg.isPresentablyLeftTensored_module hp hCP
      (preservesSmallColimits_of_comp_isEquivalence heC fun _ _ _ _ h => adjg.mapsToColimit h)
      hPC hPCc
  obtain ⟨P, hP, -, hPc⟩ := exists_freeFunctors hp hq hg
  obtain ⟨c', G, hcc', ⟨adj⟩, hG⟩ :=
    exists_underlying_rightAdjoint_free hp hg hT adjg hc (hP c) fun h => hPc h c
  have hAcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}) :=
    fun K hK => hAP.hasColimitsOfShape hK
  have hS : IsEquivalence (fibreSource hid.1 0 : (tensoredUnderlying _
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) ⟶ _) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hp hid)
  have hS' : IsEquivalence (fibreSource hg.1 0 : (tensoredUnderlying _
      (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) ⟶ _) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hq hg)
  have hGc : SSet.PreservesSmallColimits.{w} G.hom :=
    preservesSmallColimits_of_comp_isEquivalence hS
      (preservesSmallColimits_of_areNaturallyEquivalent hAcol
        (PresentableObj.preservesSmallColimits_comp
          (hS'.comp heC).preservesSmallColimits
          (PresentableObj.preservesSmallColimits_comp ((hC.2 T hT).2 c') hgs)) hG.symm)
  obtain ⟨G', adj', hadj, hG', e⟩ :=
    IsLinearFunctor.exists_linear_rightAdjoint_of_mates (M := (⟨_, hM⟩ : QCat.{u}))
      (N := (⟨_, hN⟩ : QCat.{u})) (F := ObjectProperty.homMk _) hlM hlN (hP c) adj
      fun a _ adj₀ k => (hP c).isIso_rightMate hgen hdual hpM hpN adj hGc a adj₀ k
  have e' : AreNaturallyEquivalent hG'.underlying G.hom :=
    areNaturallyEquivalent_iff_natEquiv.2 e
  refine ⟨c', _, G', hP c, hG', adj', hadj, hcc', fun h => hPc h c,
    preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hpM.2.1.choose_spec.hasColimitsOfShape hK) hGc e'.symm,
    (e'.comp_right _).trans hG⟩

end InfinityCat

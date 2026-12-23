import Canon.Bridge.Proofs.InfinityCat.LinearTransform.DualExteriorDetection
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EquivalenceOfBaseChange
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeLinearAdjunction
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeUnitValue
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.Proofs.CompactlyGeneratedGeneration
import Canon.Lemmas.InfinityCat.Operators.DualSymm
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.InfinityCat.Operators.TensorDualisable
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Integral transforms between perfect symmetric monoidal infinity-categories are equivalences

Let `A ⟶ B ⟶ E` and `A ⟶ C ⟶ E` be a commutative square of symmetric monoidal functors of
presentably symmetric monoidal infinity-categories, the compact objects of `A` dualisable, `B`
compactly generated with the dualisable objects as compact ones and `E` stable.  If the functors
`A ⟶ B` and `C ⟶ E` have right adjoints preserving small colimits, the square has invertible
exchange maps, `C ⟶ E` satisfies the projection formula and tensor products of images from `B`
and `C` detect zero objects, then every integral transform from `E` to linear functors from `B`
to `C` is an equivalence (Ben-Zvi, Francis and Nadler, proof of Theorem 4.14).

## Main results

* `InfinityCat.IsIntegralTransform.isEquivalence_of_perfect`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

namespace InfinityCat

open SymmetricMonoidalInfinityCategory Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)
  {h : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj}
  (hh : h ≫ associativeMonoidal D.proj = associativeMonoidal C.proj)
  (hhf : h ≫ Limits.pullback.fst D.proj (NDelta.cut 1) =
    Limits.pullback.fst C.proj (NDelta.cut 1) ≫ f)

include hhf in
/-- The monoidal functor of a symmetric monoidal functor preserves small colimits over the
corolla when the underlying functor does. -/
theorem preservesSmallColimits_fibreMap_corolla
    (hc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hf).hom) :
    SSet.PreservesSmallColimits.{w} (fibreMap h hh (NDelta.corolla.{u} 1)) := by
  have := C.isSymmetricMonoidal
  have := D.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have := (isDeltaMonoidal_associativeMonoidal C.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal D.proj).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have : Quasicategory (underlying D.proj : SSet.{u}) := (underlyingQCat D).property
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying D.proj
  refine preservesSmallColimits_of_comp_isEquivalence
    (isEquivalence_of_isIso (associativeUnderlying D.proj)) ?_
  rw [fibreMap_associativeUnderlying hf hh hhf]
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso (associativeUnderlying C.proj)).preservesSmallColimits hc

include hhf in
/-- The monoidal functor of a symmetric monoidal functor has over the corolla a right adjoint
preserving small colimits when the underlying functor does, with the same values. -/
theorem exists_rightAdjoint_fibreMap_corolla
    (hC : IsPresentable.{w} (underlyingQCat C).obj)
    {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G)
    (hG : SSet.PreservesSmallColimits.{w} G.hom)
    [hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})]
    [hD₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u})] :
    (∃ G' : (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩, Nonempty (Adjunction (ObjectProperty.homMk
        (fibreMap h hh (NDelta.corolla 1)) : (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) G') ∧
      SSet.PreservesSmallColimits.{w} G'.hom) ∧
    ∃ G' : underlyingQCat D ⟶ (⟨_, hC₀⟩ : QCat.{u}), Nonempty (Adjunction (ObjectProperty.homMk
        (fibreMap h hh (NDelta.corolla 1) ≫ associativeUnderlying D.proj) :
          (⟨_, hC₀⟩ : QCat.{u}) ⟶ underlyingQCat D) G') ∧
      SSet.PreservesSmallColimits.{w} G'.hom ∧
      AreNaturallyEquivalent (G'.hom ≫ associativeUnderlying C.proj) G.hom := by
  have := C.isSymmetricMonoidal
  have := D.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying D.proj
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have : Quasicategory (underlyingQCat C).obj := (underlyingQCat C).property
  have : Quasicategory (underlying D.proj : SSet.{u}) := (underlyingQCat D).property
  let ΦC : (⟨_, hC₀⟩ : QCat.{u}) ⟶ underlyingQCat C :=
    ObjectProperty.homMk (associativeUnderlying C.proj)
  let ΦD : (⟨_, hD₀⟩ : QCat.{u}) ⟶ underlyingQCat D :=
    ObjectProperty.homMk (associativeUnderlying D.proj)
  have hΦC : IsEquivalence ΦC.hom := isEquivalence_of_isIso (associativeUnderlying C.proj)
  have hΦD : IsEquivalence ΦD.hom := isEquivalence_of_isIso (associativeUnderlying D.proj)
  have hcol := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) =>
    hC.hasColimitsOfShape hK
  have e := fibreMap_associativeUnderlying hf hh hhf
  constructor
  · obtain ⟨G', hG'a, hG'⟩ := exists_rightAdjoint_square (ObjectProperty.homMk
      (fibreMap h hh (NDelta.corolla 1)) : (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) adj hΦC hΦD
      (e ▸ areNaturallyEquivalent_refl _)
    exact ⟨G', hG'a, preservesSmallColimits_of_comp_isEquivalence hΦC
      (preservesSmallColimits_of_areNaturallyEquivalent hcol
        (PresentableObj.preservesSmallColimits_comp hΦD.preservesSmallColimits hG) hG'.symm)⟩
  · obtain ⟨G', hG'a, hG'⟩ := exists_rightAdjoint_square (ObjectProperty.homMk
      (fibreMap h hh (NDelta.corolla 1) ≫ associativeUnderlying D.proj) :
        (⟨_, hC₀⟩ : QCat.{u}) ⟶ underlyingQCat D) adj hΦC (ΦD := 𝟙 (underlyingQCat D))
      (isEquivalence_of_isIso (𝟙 _))
      ((Category.comp_id _).trans e ▸ areNaturallyEquivalent_refl _)
    exact ⟨G', hG'a, preservesSmallColimits_of_comp_isEquivalence hΦC
      (preservesSmallColimits_of_areNaturallyEquivalent hcol
        ((congrArg (fun m => SSet.PreservesSmallColimits.{w} m) (Category.id_comp G.hom)).mpr hG)
        hG'.symm), hG'⟩

variable {A B E : SymmetricMonoidalInfinityCategory.{u}}
  {af : A.total ⟶ B.total} {ag : A.total ⟶ C.total} {bf : B.total ⟶ E.total}
  {cf : C.total ⟶ E.total} (haf : IsSymmetricMonoidalFunctor A B af)
  (hag : IsSymmetricMonoidalFunctor A C ag) (hbf : IsSymmetricMonoidalFunctor B E bf)
  (hcf : IsSymmetricMonoidalFunctor C E cf)
  {fA : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj}
  {gA : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}

open leftModuleOfFunctor in
/-- **Free generators.**  Free linear adjunctions at compact generators of `B` have left adjoints
whose values at the unit are dualisable and generate.  Their right adjoints keep dualisable objects
when the right adjoint of `A ⟶ B` does. -/
theorem exists_free_generators_of_perfect
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) fA)
    (hfA : fA ≫ Limits.pullback.fst B.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hAp : A.IsPresentablySymmetricMonoidal.{w}) (hBp : B.IsPresentablySymmetricMonoidal.{w})
    (hAgen : IsCompactlyGenerated.{w} (underlyingSSet A))
    (hAd : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} ℵ₀ x → IsDualisable A.proj x)
    (hBgen : IsCompactlyGenerated.{w} (underlyingSSet B))
    (hBd : ∀ x : (underlying B.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable B.proj x)
    {Gf : underlyingQCat B ⟶ underlyingQCat A} (adjf : Adjunction (underlyingFunctor haf) Gf)
    (hGf : SSet.PreservesSmallColimits.{w} Gf.hom)
    [hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal A.proj) (𝟙 _))]
    [hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal B.proj) fA)]
    {U : (fibre (associativeMonoidal A.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u})}
    {y : (fibre (associativeMonoidal A.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal A.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor (associativeMonoidal A.proj)
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source (associativeMonoidal A.proj) (𝟙 _)).app _ u₀.1 = (U.app _ y).1) :
    ∃ (κ : Type w) (_ : Small.{u} κ) (F : κ → ((⟨_, hM⟩ : QCat.{u}) ⟶ ⟨_, hN⟩))
      (G : κ → ((⟨_, hN⟩ : QCat.{u}) ⟶ ⟨_, hM⟩)) (adj : ∀ i, Adjunction (F i) (G i))
      (hl : ∀ i, IsLinearAdjunction (associativeMonoidal A.proj) (toAlgebra _ (𝟙 _))
        (toAlgebra _ fA) (adj i)),
      (∀ i, SSet.PreservesSmallColimits.{w} (hl i).2.1.underlying) ∧
      (∀ i, IsDualisable B.proj ((associativeUnderlying B.proj).app _
        ((fibreSource hf.1 0).app _ ((hl i).1.underlying.app _ u₀)))) ∧
      GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
        (Set.range fun i => (hl i).1.underlying.app _ u₀) ∧
      ((∀ m, IsDualisable B.proj m → IsDualisable A.proj (Gf.hom.app _ m)) → ∀ i m,
        IsDualisable B.proj ((associativeUnderlying B.proj).app _ ((fibreSource hf.1 0).app _ m)) →
          IsDualisable A.proj ((associativeUnderlying A.proj).app _
            ((fibreSource (IsMonoidalFunctor.id _).1 0).app _
              ((hl i).2.1.underlying.app _ m)))) := by
  have := A.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hqA := isDeltaMonoidal_associativeMonoidal A.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have := hqA.isCoCartesianFibration.1
  have := hqB.isCoCartesianFibration.1
  have hA₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (underlying B.proj : SSet.{u}) := (underlyingQCat B).property
  have := (hf.isLeftTensored_module hqA hqB).isCoCartesianFibration.1
  have hTU : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) fA) : SSet.{u}) := quasicategory_fibre _ _
  have := isIso_associativeUnderlying B.proj
  have hS := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hqA hqB hf)
  have hΦ := isEquivalence_of_isIso (associativeUnderlying B.proj)
  have hgen : IsCompactlyGenerated.{w} (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) fA) : SSet.{u}) :=
    ⟨hTU, (hS.isPresentableRelativeTo_iff _).2 ((hΦ.isPresentableRelativeTo_iff _).2 hBgen.2)⟩
  have hcpt : ∀ m, IsCardinalCompact.{w} ℵ₀ m ↔ IsDualisable B.proj
      ((associativeUnderlying B.proj).app _ ((fibreSource hf.1 0).app _ m)) := fun m =>
    (hS.isCardinalCompact_iff _ m).symm.trans ((hΦ.isCardinalCompact_iff _ _).symm.trans (hBd _))
  obtain ⟨S, hSsmall, hSc, hSgen⟩ := hgen.exists_generatesUnderColimits
  obtain ⟨T, hT⟩ : ∃ T, B.IsTensorProduct T := by
    obtain ⟨⟨_, -⟩, -⟩ := id hBp
    exact B.exists_isTensorProduct_of_isPresentable
  obtain ⟨-, gs, ⟨adjg⟩, hgs, hgs'⟩ :=
    exists_rightAdjoint_fibreMap_corolla haf hf.1 hfA hAp.1.2 adjf hGf
  let e := equivShrink.{w} S
  choose c' F G hF hG adj hl hcc' hFc hGc hGv using fun i =>
    exists_free_linearAdjunction (𝒜 := A) (C := B) hf hAp hBp hAgen hAd hT adjg hgs
      ((hcpt _).1 (hSc _ (e.symm i).2))
  have hval : ∀ i, ∃ v : Edge ((hl i).1.underlying.app _ u₀) (e.symm i).1, IsInvertibleEdge v :=
    fun i => hf.exists_invertibleEdge_free_unit hqA hqB hU hu hT.isMonoidalProduct (hl i).1
      (hFc i hT.isMonoidalProduct)
  refine ⟨_, small_map e.symm, F, G, adj, hl, hGc, fun i => ?_, ?_, fun hGd i m hm => ?_⟩
  · obtain ⟨v, hv⟩ := hval i
    have := (isInvertibleEdge_iff_isIso_class v).1 hv
    let j := asIso (HomotopyCategory.homMk v.toTruncated)
    exact (hcpt _).1 (isCardinalCompact_of_retract ⟨j.hom, j.inv, j.hom_inv_id⟩
      (hSc _ (e.symm i).2))
  · refine hSgen.of_invertible_edges fun s hs => ?_
    obtain ⟨v, hv⟩ := hval (e ⟨s, hs⟩)
    have hes : (e.symm (e ⟨s, hs⟩)).1 = s := congrArg Subtype.val (e.symm_apply_apply _)
    exact ⟨_, v.ofEq rfl hes, ⟨e ⟨s, hs⟩, rfl⟩, isInvertibleEdge_of_edge_eq (f := v) rfl hv⟩
  · have : Quasicategory (underlying A.proj : SSet.{u}) := (underlyingQCat A).property
    obtain ⟨j⟩ := (((hGv i).comp_right (associativeUnderlying A.proj)).trans
      (hgs'.comp_left ((fibreSource hf.1 0 ≫ associativeUnderlying B.proj) ≫
        lift (SSet.const (c' i)) (𝟙 _) ≫ T))).nonempty_iso_hoFunctor
    have hd := isDualisable_app_lift_tensor hT (SSet.const (c' i)) (𝟙 _)
      ((associativeUnderlying B.proj).app _ ((fibreSource hf.1 0).app _ m))
      (by
        rw [const_app_vertex]
        exact ⟨_, (hcc' i).symm (isOperatorCategory_homotopyIndex B)⟩) hm
    exact isDualisable_of_iso (j.app (hoObj m)) (hGd _ hd)

open leftModuleOfFunctor in
/-- **Integral transforms between perfect symmetric monoidal infinity-categories are
equivalences.** -/
theorem IsIntegralTransform.isEquivalence_of_perfect
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) fA)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) gA)
    (hhB : IsMonoidalFunctor (associativeMonoidal B.proj) (associativeMonoidal E.proj) hB)
    (hhC : IsMonoidalFunctor (associativeMonoidal C.proj) (associativeMonoidal E.proj) hC)
    (hfA : fA ≫ Limits.pullback.fst B.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hgA : gA ≫ Limits.pullback.fst C.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ ag)
    (hBb : hB ≫ Limits.pullback.fst E.proj (NDelta.cut 1) =
      Limits.pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ Limits.pullback.fst E.proj (NDelta.cut 1) =
      Limits.pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hfg : fA ≫ hB = gA ≫ hC)
    (hAp : A.IsPresentablySymmetricMonoidal.{w}) (hBp : B.IsPresentablySymmetricMonoidal.{w})
    (hCp : C.IsPresentablySymmetricMonoidal.{w}) (hEp : E.IsPresentablySymmetricMonoidal.{w})
    (hEs : IsStableCategory (underlyingSSet E))
    (hAgen : IsCompactlyGenerated.{w} (underlyingSSet A))
    (hAd : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} ℵ₀ x → IsDualisable A.proj x)
    (hBgen : IsCompactlyGenerated.{w} (underlyingSSet B))
    (hBd : ∀ x : (underlying B.proj : SSet.{u}) _⦋0⦌,
      IsCardinalCompact.{w} ℵ₀ x ↔ IsDualisable B.proj x)
    (hagc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hag).hom)
    (hbfc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hbf).hom)
    {Gf : underlyingQCat B ⟶ underlyingQCat A} (adjf : Adjunction (underlyingFunctor haf) Gf)
    (hGf : SSet.PreservesSmallColimits.{w} Gf.hom)
    {Gc : underlyingQCat E ⟶ underlyingQCat C} (adjc : Adjunction (underlyingFunctor hcf) Gc)
    (hGc : SSet.PreservesSmallColimits.{w} Gc.hom)
    (hpf : SatisfiesProjectionFormula hcf adjc)
    (hexch : ∀ {g'} (adjg : entryColours hf.1 ⊣ g') {p'} (adjp : colourMap hcf ⊣ p')
      (h : entryColours hg.1 ⋙ colourMap hcf = entryColours hf.1 ⋙ colourMap hbf) x,
      IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom h) x))
    (hdet : ∀ Z : Colours (isOperatorCategory_homotopyIndex E),
      (∀ (m : Colours (isOperatorCategory_homotopyIndex B))
        (n : Colours (isOperatorCategory_homotopyIndex C)),
        (∃ d, Nonempty (ExactPairing m d)) →
          Subsingleton ((colourMap hbf).obj m ⊗ (colourMap hcf).obj n ⟶ Z)) →
      Limits.IsZero Z)
    {Ψ : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} (associativeMonoidal A.proj)
        (toAlgebra (associativeMonoidal B.proj) fA) (toAlgebra (associativeMonoidal C.proj) gA)}
    (hΨ : IsIntegralTransform.{w} (associativeMonoidal A.proj) (associativeMonoidal B.proj)
      fA gA hB hC hhC.1 Ψ) :
    IsEquivalence Ψ := by
  have := A.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hqA := isDeltaMonoidal_associativeMonoidal A.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have := hqA.isCoCartesianFibration.1
  have := hqB.isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal C.proj).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal E.proj).isCoCartesianFibration.1
  have := ((IsMonoidalFunctor.id _).isCoCartesianFibration_module hqA.isCoCartesianFibration
    hqA.isCoCartesianFibration).1
  have := (hf.isCoCartesianFibration_module hqA.isCoCartesianFibration
    hqB.isCoCartesianFibration).1
  have hA₁ := quasicategory_of_innerFibration
    (toAlgebra (associativeMonoidal A.proj) (𝟙 _) ≫ associativeMonoidal A.proj)
  have hB₁ := quasicategory_of_innerFibration
    (toAlgebra (associativeMonoidal B.proj) fA ≫ associativeMonoidal A.proj)
  have hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  obtain ⟨U, y, u₀, hUa, hu⟩ := hqA.exists_unit_underlying
  obtain ⟨κ, _, F, G, adj, hl, hGlc, hFd, hgen, -⟩ :=
    exists_free_generators_of_perfect.{w} haf hf hfA hAp hBp hAgen hAd hBgen hBd adjf hGf hUa hu
  obtain ⟨⟨GC, ⟨adjC⟩, hGC⟩, -⟩ :=
    exists_rightAdjoint_fibreMap_corolla hcf hhC.1 hCc hCp.1.2 adjc hGc
  have := isIso_associativeUnderlying E.proj
  obtain ⟨T, hT⟩ : ∃ T, E.IsTensorProduct T := by
    obtain ⟨⟨_, -⟩, -⟩ := id hEp
    exact E.exists_isTensorProduct_of_isPresentable
  obtain ⟨S, hSdet, hS⟩ :=
    exists_detectsInvertible_dual_images hbf hcf hf hhB.1 hhC.1 hBb hCc hT hEs hdet
  have : (colourMap hcf).IsLeftAdjoint := isLeftAdjoint_colourFunctor _ adjc
  have : (colourMap haf).IsLeftAdjoint := isLeftAdjoint_colourFunctor _ adjf
  have : (assocColours A).IsEquivalence := isEquivalence_assocColours _
  have : (entryColours hf.1).IsLeftAdjoint :=
    (congrArg CategoryTheory.Functor.IsLeftAdjoint
      (assocColours_comp_colourFunctor haf hf.1 hfA)).mp
        (inferInstanceAs (assocColours A ⋙ colourMap haf).IsLeftAdjoint)
  let adjg := CategoryTheory.Adjunction.ofIsLeftAdjoint (entryColours hf.1)
  let adjp := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourMap hcf)
  refine IsIntegralTransform.isEquivalence_of_baseChange hAgen hAd hCp hEp hf hg hhB hhC hfg
    (preservesSmallColimits_fibreMap_corolla hag hg.1 hgA hagc)
    (preservesSmallColimits_fibreMap_corolla hbf hhB.1 hBb hbfc)
    adjC hGC hT hUa hu hl hGlc (fun i => ?_) hgen hSdet hS hbf hcf hBb hCc adjg adjp
    (hexch adjg adjp _) (fun M N => isIso_projectionMapRight _ adjc hpf adjp _ N) hFd hΨ
  have h := isDualisable_map (C := B) (D := E) hbf (hFd i)
  have e := congrArg (fun m => m.app _ ((fibreSource hf.1 0).app _
    ((hl i).1.underlying.app _ u₀))) (fibreMap_associativeUnderlying hbf hhB.1 hBb)
  exact (congrArg (fun z => IsDualisable E.proj z) e).mpr h

end InfinityCat

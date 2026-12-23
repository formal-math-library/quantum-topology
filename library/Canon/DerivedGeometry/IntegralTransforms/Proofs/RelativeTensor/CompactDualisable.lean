import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.DualisableValues
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.SymmetricTarget
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.PartialEvaluation
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeLinearAdjunction
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.FreeSections
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Operators.AssociativeUnderlyingMap
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass
import Canon.Lemmas.InfinityCat.Proofs.TensorClosure
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Exterior products of categories with compact dualisable generators are universal

Let `A`, `B`, `C` and `E` be presentably symmetric monoidal infinity-categories in which the
compact objects are the dualisable ones, `B` and `E` stable, in a square of colimit preserving
symmetric monoidal functors.  If the right adjoint of `A ⟶ C` preserves colimits, the square
satisfies base change and the projection formula and exterior products generate `E`, every
exterior product is balanced and universal among the balanced functors into infinity-categories
with small colimits.

## Main results

* `InfinityCat.IsExteriorProduct.isEquivalence_balancedRestriction_of_compact_dualisable`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

variable {𝒜 B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal B.proj}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal C.proj}
  {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total} {gf : 𝒜.total ⟶ C.total}

open functorBar in
/-- **An exterior product is universal among all balanced functors** when compact and dualisable
objects agree, the base acts through a functor with cocontinuous right adjoint, base change and
the projection formula hold and values generate. -/
theorem IsExteriorProduct.isEquivalence_balancedRestriction_of_compact_dualisable
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC (associativeMonoidal 𝒜.proj) P)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hgg : g ≫ pullback.fst C.proj (NDelta.cut 1) = pullback.fst 𝒜.proj (NDelta.cut 1) ≫ gf)
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hgf : IsSymmetricMonoidalFunctor 𝒜 C gf)
    (hA : 𝒜.IsPresentablySymmetricMonoidal.{w})
    (hAg : IsCompactlyGenerated.{w} (underlying 𝒜.proj : SSet.{u}))
    (hAd : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ x → IsDualisable 𝒜.proj x)
    (hBg : IsCompactlyGenerated.{w} (underlying B.proj : SSet.{u}))
    (hBs : IsStableCategory (underlying B.proj : SSet.{u}))
    (hBd : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ x → IsDualisable B.proj x)
    (hCp : C.IsPresentablySymmetricMonoidal.{w})
    (hCg : IsCompactlyGenerated.{w} (underlying C.proj : SSet.{u}))
    (hCd : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ x → IsDualisable C.proj x)
    (hEp : E.IsPresentablySymmetricMonoidal.{w})
    (hEg : IsCompactlyGenerated.{w} (underlying E.proj : SSet.{u}))
    (hEs : IsStableCategory (underlying E.proj : SSet.{u}))
    (hEd : ∀ x, IsDualisable E.proj x → SSet.IsCardinalCompact.{w} ℵ₀ x)
    (hbc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hbf).hom)
    (hcc : SSet.PreservesSmallColimits.{w} (underlyingFunctor hcf).hom)
    {G : C.underlyingQCat ⟶ 𝒜.underlyingQCat}
    (adj : InfinityCat.Adjunction (underlyingFunctor hgf) G)
    (hG : SSet.PreservesSmallColimits.{w} G.hom)
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s | ∃ (v : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌)
        (e : Edge (P.app _ v) s), IsInvertibleEdge e})
    {g'} (adjg : entryColours hP.2.1.1 ⊣ g') {p'} (adjp : colourMap hbf ⊣ p')
    (he : entryColours hP.1.1 ⋙ colourMap hbf = entryColours hP.2.1.1 ⋙ colourMap hcf)
    [∀ X, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom he) X)]
    [∀ X Y, IsIso (adjp.projectionMap X Y)] :
    ∃ hbal : IsBalancedCocontinuous.{w} (associativeMonoidal 𝒜.proj)
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) P,
      ∀ (Z : SSet.{u}) [Quasicategory Z],
        (∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K Z) →
          IsEquivalence (balancedRestriction hbal Z) := by
  obtain ⟨hf, hg, hhB, hhC, -⟩ := id hP
  have := 𝒜.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hp := isDeltaMonoidal_associativeMonoidal 𝒜.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have hqC := isDeltaMonoidal_associativeMonoidal C.proj
  have hqE := isDeltaMonoidal_associativeMonoidal E.proj
  have := hp.isCoCartesianFibration.1
  have := hqB.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := hqE.isCoCartesianFibration.1
  have hA₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := hAg.1
  have := hBg.1
  have := hCg.1
  have := hEg.1
  have := isIso_associativeUnderlying 𝒜.proj
  have := isIso_associativeUnderlying B.proj
  have := isIso_associativeUnderlying C.proj
  have := isIso_associativeUnderlying E.proj
  have hαA := isEquivalence_of_isIso (associativeUnderlying 𝒜.proj)
  have hαB := isEquivalence_of_isIso (associativeUnderlying B.proj)
  have hαC := isEquivalence_of_isIso (associativeUnderlying C.proj)
  have hαE := isEquivalence_of_isIso (associativeUnderlying E.proj)
  -- compact generation and stability on the monoidal forms
  have hBg' : IsCompactlyGenerated.{w}
      (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    ⟨hαB.1, (hαB.isPresentableRelativeTo_iff _).2 hBg.2⟩
  have hEg' : IsCompactlyGenerated.{w}
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    ⟨hαE.1, (hαE.isPresentableRelativeTo_iff _).2 hEg.2⟩
  have hBs' : IsStableCategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) :=
    isStableCategory_of_iso (asIso (associativeUnderlying B.proj)).symm hBs
  have hEs' : IsStableCategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    isStableCategory_of_iso (asIso (associativeUnderlying E.proj)).symm hEs
  -- generators
  have hlC := (hg.isLeftTensored_module hp hqC)
  have := hlC.isCoCartesianFibration.1
  have hlA := (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).isLeftTensored_module hp hp
  have := hlA.isCoCartesianFibration.1
  have hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _)) :=
    quasicategory_of_innerFibration
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫
        associativeMonoidal 𝒜.proj)
  have hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g) :=
    quasicategory_of_innerFibration
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g ≫ associativeMonoidal 𝒜.proj)
  have hsC := leftModuleOfFunctor.isEquivalence_fibreSource hp hqC hg
  have hsB := rightModuleOfFunctor.isEquivalence_fibreSource hp hqB hf
  have := hsC.1
  have := hsB.1
  have hCg₁ : IsCompactlyGenerated.{w}
      (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    ⟨hαC.1, (hαC.isPresentableRelativeTo_iff _).2 hCg.2⟩
  have hCg' : IsCompactlyGenerated.{w} (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) :=
    ⟨hsC.1, (hsC.isPresentableRelativeTo_iff _).2 hCg₁.2⟩
  obtain ⟨Sb, -, hSb, hSbgen⟩ := hBg'.exists_generators
  obtain ⟨S, hSsmall, hSc, hSgen⟩ := hCg'.exists_generators
  -- the tensor products and balancedness
  obtain ⟨⟨_, hEp₀⟩, hEc⟩ := hEp
  obtain ⟨⟨_, hAp⟩, -⟩ := id hA
  obtain ⟨T, hT⟩ := C.exists_isTensorProduct_of_isPresentable
  obtain ⟨TE, hTE⟩ := E.exists_isTensorProduct_of_isPresentable
  have hpres : ∀ {D D' : SymmetricMonoidalInfinityCategory.{u}} {h : D.total ⟶ D'.total}
      (hh : IsSymmetricMonoidalFunctor D D' h)
      {k : associativeMonoidalTotal D.proj ⟶ associativeMonoidalTotal D'.proj}
      (hk : k ≫ associativeMonoidal D'.proj = associativeMonoidal D.proj),
      k ≫ pullback.fst D'.proj (NDelta.cut 1) = pullback.fst D.proj (NDelta.cut 1) ≫ h →
      ∀ [Quasicategory (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u})]
        [Quasicategory (deltaUnderlying 1 (associativeMonoidal D'.proj) : SSet.{u})],
      SSet.PreservesSmallColimits.{w} (underlyingFunctor hh).hom →
        SSet.PreservesSmallColimits.{w} (fibreMap k hk (NDelta.corolla 1)) := by
    intro D D' h hh k hk hkh _ _ hc
    have := isIso_associativeUnderlying D.proj
    have := isIso_associativeUnderlying D'.proj
    have : Quasicategory (underlying D.proj : SSet.{u}) := D.underlyingQCat.property
    have : Quasicategory (underlying D'.proj : SSet.{u}) := D'.underlyingQCat.property
    rw [← Category.comp_id (fibreMap _ _ _), ← IsIso.hom_inv_id (associativeUnderlying D'.proj),
      ← Category.assoc, fibreMap_associativeUnderlying hh hk hkh, Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso (associativeUnderlying D.proj)).preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hc
        (isEquivalence_of_isIso (inv (associativeUnderlying D'.proj))).preservesSmallColimits)
  have hbal := hP.isBalancedCocontinuous hp hqB hqC hqE
    (fun K hK => HasColimitsOfShape.of_iso (asIso (associativeUnderlying E.proj)).symm
      (hEp₀.hasColimitsOfShape hK))
    (hpres hbf hhB.1 hBb hbc) (hpres hcf hhC.1 hCc hcc)
    (exists_tensor_associativeMonoidal E hTE (hEc TE hTE))
  -- values at compact objects are compact
  have hcpt : ∀ v,
      SSet.IsCardinalCompact.{w} ℵ₀
        ((fibreFst (associativeMonoidal 𝒜.proj) f g (NDelta.pt fun _ => ⦋0⦌)).app _ v) →
      SSet.IsCardinalCompact.{w} ℵ₀
        ((fibreSnd (associativeMonoidal 𝒜.proj) f g (NDelta.pt fun _ => ⦋0⦌)).app _ v) →
      SSet.IsCardinalCompact.{w} ℵ₀ (((fibre _ _).ι ≫ P).app _ v) := fun v h₁ h₂ =>
    (hαE.isCardinalCompact_iff _ _).1 (hEd _ (IsExteriorProduct.isDualisable_value hP hBb hCc
      hbf hcf v (hBd _ ((hαB.isCardinalCompact_iff _ _).2 ((hsB.isCardinalCompact_iff _ _).2 h₁)))
      (hCd _ ((hαC.isCardinalCompact_iff _ _).2 ((hsC.isCardinalCompact_iff _ _).2 h₂)))))
  -- the right adjoint of the action
  obtain ⟨gs, ⟨adjs⟩, hsq⟩ := exists_rightAdjoint_square
    (ObjectProperty.homMk (fibreMap g hg.1 (NDelta.corolla 1) ≫ associativeUnderlying C.proj) :
      (⟨_, hA₀⟩ : QCat.{u}) ⟶ C.underlyingQCat) adj
    (ΦC := (ObjectProperty.homMk (associativeUnderlying 𝒜.proj) :
      (⟨_, hA₀⟩ : QCat.{u}) ⟶ 𝒜.underlyingQCat)) hαA
    (ΦD := 𝟙 C.underlyingQCat) (isEquivalence_of_isIso (𝟙 _))
    ((Category.comp_id _).trans (fibreMap_associativeUnderlying hgf hg.1 hgg) ▸
      areNaturallyEquivalent_refl _)
  have hgs : SSet.PreservesSmallColimits.{w} gs.hom :=
    preservesSmallColimits_of_comp_isEquivalence hαA
      (preservesSmallColimits_of_areNaturallyEquivalent
        (fun K hK => hAp.hasColimitsOfShape hK)
        ((congrArg (fun m => SSet.PreservesSmallColimits.{w} m) (Category.id_comp G.hom)).mpr hG)
        hsq.symm)
  refine ⟨hbal, fun Z _ hZ => hP.isEquivalence_balancedRestriction_of_free hBb hCc hbf hcf hbal
    hBg' hBs' hSb (DetectsInvertible.of_smallColimitClosure hSbgen) hEg' hEs'
    (generatesUnderColimits_of_smallColimitClosure hSgen) hSc hcpt hgen (fun n hn => ?_)
    adjg adjp he Z hZ⟩
  have hn' := hCd _ ((hαC.isCardinalCompact_iff _ _).2
    ((hsC.isCardinalCompact_iff _ _).2 (hSc n hn)))
  obtain ⟨-, F, R, hF, hR, adjL, hL, -, hFc, hRc, -⟩ :=
    exists_free_linearAdjunction hg hA hCp hAg hAd hT adjs hgs (hM := hM) (hN := hN)
      (c := (leftModuleOfFunctor.fibreSource hg.1 0).app _ n) hn'
  obtain ⟨n', hn''⟩ := (isDualisable_iff_exactPairing (C := C)).1 hn'
  exact ⟨n', F, R, adjL, hL, hn'', hFc, hRc⟩

end InfinityCat

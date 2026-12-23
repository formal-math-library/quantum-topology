/-
Vacuum sectors of composites of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.TensorFusions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.VerticalUnits
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchComposite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.VerticalInterchange

/-!
# Vacuum sectors of composites of tensor products

The vacuum sector of a composite of tensor products is the tensor product of the vacuum sectors of
the composites, and so is its standard form, over the comparison of composites. Identifications of
sectors over these comparisons intertwine the right actions of the middle defect with those of
the factors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.vacuumTensorSpace_vacuumIso`: vacuum sectors of tensor
  products on standard forms.
* `FieldTheoryResults.ConformalNets.Operations.exists_compositeVacuumSpace`: those of composites.
* `FieldTheoryResults.ConformalNets.IsTensorSplit.comp`: splittings moved along canonical unitaries.
* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit.exists_split`: composites with vacuum sectors on
  top are split through their unitors.
* `FieldTheoryResults.ConformalNets.IsHorizontalValue.apply_of_src`: values over the identity of the middle
  net.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (standard)

/-- A splitting moved along a canonical unitary is a splitting. -/
theorem IsTensorSplit.comp {N N' N₁ N₂ : VonNeumannAlgCat.{0}}
    {e : NormalStarAlgHom N'.alg (spatialTensor N₁.alg N₂.alg)}
    {σ : NormalStarAlgHom N.alg N'.alg} {S₁ : StandardForm N₁.alg} {S₂ : StandardForm N₂.alg}
    {S : StandardForm N.alg} {S' : StandardForm N'.alg}
    {w : S'.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space} (hw : IsTensorSplit e w)
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (hW : IsCanonicalUnitary S S' σ W) :
    IsTensorSplit (e.comp σ) (W.trans w) :=
  ⟨fun z x hz => ⟨fun v => (congrArg w (hW.1 z v)).trans ((hw.1 (σ z) x hz).1 _),
    fun v => (congrArg w (hW.right z v)).trans ((hw.1 (σ z) x hz).2 _)⟩,
  fun z y hz => ⟨fun v => (congrArg w (hW.1 z v)).trans ((hw.2 (σ z) y hz).1 _),
    fun v => (congrArg w (hW.right z v)).trans ((hw.2 (σ z) y hz).2 _)⟩⟩

namespace Operations

variable {O : Operations}

/-- The identification of the vacuum sector of a tensor product, read on standard forms, is the
tensor product of the identifications. -/
theorem vacuumTensorSpace_vacuumIso (X Y : DefectObj)
    (v : (O.standard (DefectObj.tensor X Y).defect).space) :
    O.vacuumTensorSpace X Y (O.vacuumIso (DefectObj.tensor X Y).defect v) =
      map (O.vacuumIso X.defect : (O.standard X.defect).space →L[ℂ]
          (O.vacuum X.defect).sector.space)
        (O.vacuumIso Y.defect : (O.standard Y.defect).space →L[ℂ]
          (O.vacuum Y.defect).sector.space) (O.tensorStandardIso X Y v) :=
  (LinearIsometryEquiv.symm_apply_eq _).1 ((O.vacuumTensorSpace_symm X Y _).trans
    ((vacuumComparison_map X Y (O.tensorStandardIso X Y v)).trans
      (congrArg (O.vacuumIso (DefectObj.tensor X Y).defect)
        ((O.tensorStandardIso X Y).symm_apply_apply v)))) |>.symm

variable {X Y X' Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)

/-- **The vacuum sector and the standard form of a composite of tensor products are tensor
products**, over the comparison of composites. -/
theorem exists_compositeVacuumSpace :
    ∃ (eZ : (O.vacuum (O.compObj (DefectObj.tensor X X') (DefectObj.tensor Y Y')
          (tensor_composable e e')).defect).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.vacuum (O.compObj X Y e).defect).sector.space
          (O.vacuum (O.compObj X' Y' e').defect).sector.space)
      (W : (O.standard (O.compObj (DefectObj.tensor X X') (DefectObj.tensor Y Y')
          (tensor_composable e e')).defect).space ≃ₗᵢ[ℂ]
        (O.standard (DefectObj.tensor (O.compObj X Y e) (O.compObj X' Y' e')).defect).space),
      IsCanonicalUnitary _ _ ((O.splitTensor e e').iso.hom BiInterval.standard) W ∧
      (∀ x, eZ x = O.vacuumTensorSpace (O.compObj X Y e) (O.compObj X' Y' e')
        ((O.vacuumFunctor.map (O.splitTensor e e')).toCLM x)) ∧
      ∀ v, eZ (O.vacuumIso _ v) =
        map (O.vacuumIso (O.compObj X Y e).defect : (O.standard (O.compObj X Y e).defect).space
            →L[ℂ] (O.vacuum (O.compObj X Y e).defect).sector.space)
          (O.vacuumIso (O.compObj X' Y' e').defect :
            (O.standard (O.compObj X' Y' e').defect).space →L[ℂ]
              (O.vacuum (O.compObj X' Y' e').defect).sector.space)
          (O.tensorStandardIso (O.compObj X Y e) (O.compObj X' Y' e') (W v)) := by
  obtain ⟨W, hW, hT⟩ := (O.isVacuumMap_vacuumFunctor (O.splitTensor e e')).exists_isCanonicalUnitary
  let T := O.vacuumTensorSpace (O.compObj X Y e) (O.compObj X' Y' e')
  let u := O.vacuumIso (O.compObj (DefectObj.tensor X X') (DefectObj.tensor Y Y')
    (tensor_composable e e')).defect
  let u' := O.vacuumIso (DefectObj.tensor (O.compObj X Y e) (O.compObj X' Y' e')).defect
  refine ⟨((u.symm.trans W).trans u').trans T, W, hW, fun x => congrArg T ?_, fun v => ?_⟩
  · exact ((congrArg _ (u.apply_symm_apply x).symm).trans (hT (u.symm x))).symm
  · exact (congrArg (fun t => T (u' (W t))) (u.symm_apply_apply v)).trans
      (vacuumTensorSpace_vacuumIso _ _ (W v))

end Operations

/-- An identification through a morphism into a tensor product of sectors intertwines the right
action of the lower defect with those of the factors. -/
theorem right_factor_of_morphism {Z H H' : SectorObj} (f : Z ⟶ SectorObj.tensor H H')
    {eZ : Z.sector.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.sector.space H'.sector.sector.space}
    (he : ∀ v, eZ v = SectorObj.space H H' (f.toCLM v))
    {σ : NormalStarAlgHom (Z.lower.net.alg standard).alg
      ((SectorObj.tensor H H').lower.net.alg standard).alg}
    (hσ : ∀ z, (SectorHom.lower f).hom standard z = σ z) :
    (∀ z x, ((DefectObj.tensorProduct (lowerFunctor.obj H) (lowerFunctor.obj H')).iso standard).comp
        σ z = leftFactor _ x → ∀ v, eZ ((Z.sector.sector.toBimodule.right z).unop v) =
          leftAmp (H.sector.sector.toBimodule.right x).unop (eZ v)) ∧
      ∀ z y,
        ((DefectObj.tensorProduct (lowerFunctor.obj H) (lowerFunctor.obj H')).iso standard).comp
        σ z = rightFactor _ y → ∀ v, eZ ((Z.sector.sector.toBimodule.right z).unop v) =
          rightAmp (H'.sector.sector.toBimodule.right y).unop (eZ v) := by
  have key : ∀ z v, eZ ((Z.sector.sector.toBimodule.right z).unop v) = SectorObj.space H H'
      (((SectorObj.tensor H H').sector.sector.toBimodule.right (σ z)).unop (f.toCLM v)) :=
    fun z v => (he _).trans (congrArg _ ((DFunLike.congr_fun (SectorHom.comm_right f z) v).trans
      (congrArg (fun y => ((SectorObj.tensor H H').sector.sector.toBimodule.right y).unop
        (f.toCLM v)) (hσ z))))
  exact ⟨fun z x hz v => (key z v).trans (((SectorObj.isTensor H H').right_leftFactor hz _).trans
      (congrArg _ (he v).symm)),
    fun z y hz v => (key z v).trans (((SectorObj.isTensor H H').right_rightFactor hz _).trans
      (congrArg _ (he v).symm))⟩

/-- A horizontal value over the identity of the middle net carries fused products to fused
products. -/
theorem IsHorizontalValue.apply_of_src {A B C : FiniteNet} {D₁ E₁ D₁' E₁' : Defect A B}
    {D₂ E₂ D₂' E₂' : Defect B C} {F₁ F₂ F₁' F₂' : Defect A C}
    {S : StandardForm (B.net.alg gluingInterval).alg}
    {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {φ' : BicolouredNet.Fusion D₁'.net D₂'.net F₁'.net}
    {ψ' : BicolouredNet.Fusion E₁'.net E₂'.net F₂'.net}
    {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
    {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' : DefectSector F₁' F₂'}
    {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
    {c' : HorizontalFusion S φ' ψ' H'.sector K'.sector L'.sector}
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A, B, D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B, C, D₂', E₂', K'⟩}
    {T : L.sector.space →L[ℂ] L'.sector.space} (h : IsHorizontalValue c c' f g T)
    (hs : g.src = NetIso.id B.net) (ξ : S.boundedVectors H.sector.firstBimodule)
    (ξ' : S.boundedVectors H'.sector.firstBimodule) (η : K.sector.space)
    (hξ : ∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) :
    T (c.iso (c.product.tmul ξ η)) = c'.iso (c'.product.tmul ξ' (g.toCLM η)) := by
  obtain ⟨W, hT⟩ := h
  rw [hs] at hT
  obtain rfl := hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id _)
  exact c'.iso.symm_apply_eq.1 (hT.map_tmul ξ ξ' η hξ)

namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {D E F : Defect A B} {D' E' F' : Defect A' B'}

/-- A comparison of vertical composites with tensor products is a unitary. -/
theorem exists_unitary_verticalSplit {H : DefectSector D E} {K : DefectSector E F}
    {H' : DefectSector D' E'} {K' : DefectSector E' F'}
    {Θ : (O.vertical (tensorSector H H') (tensorSector K K')).sector.space →L[ℂ]
      (tensorSector (O.vertical H K) (O.vertical H' K')).sector.space}
    (hΘ : IsVerticalInterchange (O.verticalFusion H K) (O.verticalFusion H' K')
      (O.verticalFusion (tensorSector H H') (tensorSector K K'))
      (O.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (tensorSpace H H') (tensorSpace K K')
      (tensorSpace (O.vertical H K) (O.vertical H' K')) Θ) :
    ∃ eV : (O.vertical (tensorSector H H') (tensorSector K K')).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.vertical H K).sector.space (O.vertical H' K').sector.space,
      ∀ v, eV v = tensorSpace (O.vertical H K) (O.vertical H' K') (Θ v) := by
  obtain ⟨k, W, hW, hk⟩ := exists_isVerticalInterchange (A.tensor A').isConformal
    (B.tensor B').isConformal (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect.isDefect
    (DefectObj.tensor ⟨A, B, F⟩ ⟨A', B', F'⟩).defect.isDefect
    (SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (SectorObj.isTensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩)
    (SectorObj.isTensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) (O.verticalFusion H K)
    (O.verticalFusion H' K') (O.verticalFusion (tensorSector H H') (tensorSector K K'))
  refine ⟨W.trans (tensorSpace (O.vertical H K) (O.vertical H' K')),
    fun v => congrArg (tensorSpace (O.vertical H K) (O.vertical H' K'))
      ((hW v).symm.trans ?_)⟩
  exact DFunLike.congr_fun (IsVerticalInterchange.eq
    (SectorObj.isTensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    (O.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩) hk hΘ) v

/-- **A composite with a vacuum sector on top is split through the unitors.** -/
theorem IsTopUnit.exists_split {A₀ B₀ : FiniteNet} {X G : Defect A₀ B₀} {L : DefectSector X G}
    {K : DefectSector E F} {K' : DefectSector E' F'}
    (eK : L.sector.space ≃ₗᵢ[ℂ] HilbertTensor K.sector.space K'.sector.space)
    (eZ : (O.vacuum X).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum E).sector.space (O.vacuum E').sector.space) {e e' e''}
    (he : O.IsTopUnit K e) (he' : O.IsTopUnit K' e') (he'' : O.IsTopUnit L e'') :
    ∃ eW : (O.vertical (O.vacuum X) L).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.vertical (O.vacuum E) K).sector.space
          (O.vertical (O.vacuum E') K').sector.space,
      SlicesSplit (O.verticalFusion (O.vacuum E) K) (O.verticalFusion (O.vacuum E') K')
        (O.verticalFusion (O.vacuum X) L) (O.vacuumIso E) (O.vacuumIso E') (O.vacuumIso X) eZ eK
        (eW : (O.vertical (O.vacuum X) L).sector.space →L[ℂ] _) eZ ∧
      ∀ η₁ η₂, SectorHom.toCLM e''.hom (eW.symm (tensorVector η₁ η₂)) =
        eK.symm (tensorVector (SectorHom.toCLM e.hom η₁) (SectorHom.toCLM e'.hom η₂)) := by
  obtain ⟨Υ₁, h₁, i₁⟩ := he.inv_apply
  obtain ⟨Υ₂, h₂, i₂⟩ := he'.inv_apply
  obtain ⟨Υ, h, i⟩ := he''.inv_apply
  obtain ⟨m, hm⟩ := exists_unitary_eq_map Υ₁ Υ₂
  let eW : (O.vertical (O.vacuum X) L).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical (O.vacuum E) K).sector.space
        (O.vertical (O.vacuum E') K').sector.space := (Υ.symm.trans eK).trans m
  refine ⟨eW, slicesSplit_of_firstUnit (O.isBimoduleUnitary_vacuumIso E)
    (O.isBimoduleUnitary_vacuumIso E') (O.isBimoduleUnitary_vacuumIso X) h₁ h₂ h
    fun η => (congrArg (fun z => m (eK z)) (Υ.symm_apply_apply η)).trans (hm _), fun η₁ η₂ => ?_⟩
  have key : Υ.symm (eW.symm (tensorVector η₁ η₂)) =
      eK.symm (tensorVector (Υ₁.symm η₁) (Υ₂.symm η₂)) := by
    refine eK.injective (m.injective ?_)
    refine Eq.trans ?_ (congrArg m (eK.apply_symm_apply _)).symm
    refine Eq.trans ?_ ((hm _).trans (map_tensorVector _ _ _ _)).symm
    exact (eW.apply_symm_apply _).trans (congrArg₂ tensorVector
      (Υ₁.apply_symm_apply η₁).symm (Υ₂.apply_symm_apply η₂).symm)
  exact ((inv_toCLM_eq e''.symm Υ i _).trans key).trans (congrArg eK.symm (congrArg₂ tensorVector
    (inv_toCLM_eq e.symm Υ₁ i₁ η₁).symm (inv_toCLM_eq e'.symm Υ₂ i₂ η₂).symm))

end Operations

namespace Operations

variable {O : Operations} {M : O.MiddleSplitting} {H H' : SectorObj} {Y Y' : DefectObj}

/-- The comparison of right whiskers with tensor products is a unitary. -/
theorem exists_unitary_splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    ∃ u : (O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
          (tensor_whiskerable e e')).sector.sector.space ≃ₗᵢ[ℂ]
      (SectorObj.tensor (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')).sector.sector.space,
      ∀ v, u v = (O.splitWhiskerRight M e e').toCLM v := by
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange (SectorObj.isTensor H H')
    (O.isTensor_castVacuumSpace e e') (M.isTensorSplit H.tgt H'.tgt)
    (SectorObj.space (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e'))
    (O.rightFusion H.sector (castSrc e)) (O.rightFusion H'.sector (castSrc e'))
    (O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e')))
  exact ⟨u, fun v => (DFunLike.congr_fun (IsHorizontalInterchange.eq (SectorObj.isTensor H H')
    (M.isTensorSplit H.tgt H'.tgt) hu (O.isRightWhiskerSplit_splitWhiskerRight M e e')) v)⟩

/-- The comparison of left whiskers with tensor products is a unitary. -/
theorem exists_unitary_splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    ∃ u : (O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
          (tensor_leftWhiskerable e e')).sector.sector.space ≃ₗᵢ[ℂ]
        (SectorObj.tensor (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')).sector.sector.space,
      ∀ v, u v = (O.splitWhiskerLeft M e e').toCLM v := by
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange (O.isTensor_vacuumTensorSpace Y Y')
    (isTensor_castSectorSpace e e') (M.isTensorSplit Y.tgt Y'.tgt)
    (SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e'))
    (O.leftFusion Y.defect (castSector e)) (O.leftFusion Y'.defect (castSector e'))
    (O.leftFusion (DefectObj.tensor Y Y').defect (castSector (tensor_leftWhiskerable e e')))
  exact ⟨u, fun v => (DFunLike.congr_fun (IsHorizontalInterchange.eq
    (O.isTensor_vacuumTensorSpace Y Y') (M.isTensorSplit Y.tgt Y'.tgt) hu
    (O.isLeftWhiskerSplit_splitWhiskerLeft M e e')) v)⟩

end Operations

end FieldTheoryResults.ConformalNets

end

/-
The right dewhisker at tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.SplitFusions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Dewhisker

/-!
# The right dewhisker at tensor products

When the presentations of fused vacuum sectors split, the right dewhisker at tensor products is
the tensor product of the dewhiskers at the factors, through the comparisons of whiskers and of
vertical composites with tensor products: all fusions in sight split, so the interchange does.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_tensor`: the statement.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations} (M : O.MiddleSplitting) {A B C A' B' C' : FiniteNet}
  {D D₂ D₃ : Defect A B} (E : Defect B C) {D' D₂' D₃' : Defect A' B'} (E' : Defect B' C')
  (H : DefectSector D D₂) (I : DefectSector D₂ D₃) (H' : DefectSector D' D₂')
  (I' : DefectSector D₂' D₃')

/-- The comparison of right whiskers of tensor products, at sectors between given defects. -/
abbrev splitRight :
    (⟨_, _, _, _, O.whiskerRight (tensorSector H H') (tensorDefect E E')⟩ : SectorObj) ⟶
      ⟨_, _, _, _, tensorSector (O.whiskerRight H E) (O.whiskerRight H' E')⟩ :=
  O.splitWhiskerRight M (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', D', D₂', H'⟩) (Y := ⟨B, C, E⟩)
    (Y' := ⟨B', C', E'⟩) rfl rfl

variable {M} {E E'}

/-- It carries fused products of tensor products to tensor products of fused products. -/
theorem splitRight_spec :
    IsHorizontalInterchange (O.rightFusion H E) (O.rightFusion H' E')
      (O.rightFusion (tensorSector H H') (tensorDefect E E')) (M.iso B B') (tensorSpace H H')
      (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩)
      (tensorSpace (O.whiskerRight H E) (O.whiskerRight H' E'))
      (splitRight M E E' H H').toCLM :=
  O.isRightWhiskerSplit_splitWhiskerRight M (H := ⟨A, B, D, D₂, H⟩)
    (H' := ⟨A', B', D', D₂', H'⟩) (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩) rfl rfl

/-- Its upper defect is the comparison of composites. -/
theorem upper_splitRight :
    upperFunctor.map (splitRight M E E' H H') = O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩)
      (X' := ⟨A', B', D'⟩) (Y' := ⟨B', C', E'⟩) rfl rfl :=
  O.upper_splitWhiskerRight M (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', D', D₂', H'⟩)
    (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩) rfl rfl

/-- Its lower defect is the comparison of composites. -/
theorem lower_splitRight :
    lowerFunctor.map (splitRight M E E' H H') = O.splitTensor (X := ⟨A, B, D₂⟩) (Y := ⟨B, C, E⟩)
      (X' := ⟨A', B', D₂'⟩) (Y' := ⟨B', C', E'⟩) rfl rfl :=
  O.lower_splitWhiskerRight M (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', D', D₂', H'⟩)
    (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩) rfl rfl

/-- It is read as an identification of the whisker as a tensor product. -/
theorem exists_splitRightSpace :
    ∃ e : (O.whiskerRight (tensorSector H H') (tensorDefect E E')).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.whiskerRight H E).sector.space (O.whiskerRight H' E').sector.space,
      ∀ x, e x = tensorSpace (O.whiskerRight H E) (O.whiskerRight H' E')
        ((splitRight M E E' H H').toCLM x) := by
  obtain ⟨u, hu⟩ := O.exists_unitary_splitWhiskerRight (M := M) (H := ⟨A, B, D, D₂, H⟩)
    (H' := ⟨A', B', D', D₂', H'⟩) (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩) rfl rfl
  refine ⟨u.trans (tensorSpace (O.whiskerRight H E) (O.whiskerRight H' E')), fun x => ?_⟩
  exact congrArg (tensorSpace (O.whiskerRight H E) (O.whiskerRight H' E')) (hu x)

variable {p : O.VacuumPresentation D₂ E} {p' : O.VacuumPresentation D₂' E'}
  {pT : O.VacuumPresentation (tensorDefect D₂ D₂') (tensorDefect E E')}

/-- Right whiskers and split presentations have fused maps that split. -/
theorem pairMapsSplit_presentationRight (hp : O.IsTensorPresentation M p p' pT)
    {eN : (O.whiskerRight (tensorSector I I') (tensorDefect E E')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.whiskerRight I E).sector.space (O.whiskerRight I' E').sector.space}
    (heN : ∀ x, eN x = tensorSpace (O.whiskerRight I E) (O.whiskerRight I' E')
      ((splitRight M E E' I I').toCLM x))
    {eZ : (O.vacuum (O.comp (tensorDefect D₂ D₂') (tensorDefect E E'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum (O.comp D₂ E)).sector.space (O.vacuum (O.comp D₂' E')).sector.space}
    (heZ : ∀ x, eZ x = O.vacuumTensorSpace ⟨A, C, O.comp D₂ E⟩ ⟨A', C', O.comp D₂' E'⟩
      ((O.vacuumFunctor.map (O.splitTensor (X := ⟨A, B, D₂⟩) (Y := ⟨B, C, E⟩)
        (X' := ⟨A', B', D₂'⟩) (Y' := ⟨B', C', E'⟩) rfl rfl)).toCLM x)) :
    PairMapsSplit (O.rightFusion I E) (O.rightFusion I' E')
      (O.rightFusion (tensorSector I I') (tensorDefect E E')) p p' pT (tensorSpace I I')
      (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩)
      (eN : (O.whiskerRight (tensorSector I I') (tensorDefect E E')).sector.space →L[ℂ] _)
      (O.vacuumTensorSpace ⟨A, B, D₂⟩ ⟨A', B', D₂'⟩) (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩)
      eZ := by
  have hTI := SectorObj.isTensor ⟨A, B, D₂, D₃, I⟩ ⟨A', B', D₂', D₃', I'⟩
  let X₂ : DefectObj := ⟨A, B, D₂⟩
  let X₂' : DefectObj := ⟨A', B', D₂'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T
  exact
    pairMapsSplit_of_interchange (d₁ := O.rightFusion I E) (d₂ := O.rightFusion I' E')
      (d := O.rightFusion (tensorSector I I') (tensorDefect E E')) (c₁ := p) (c₂ := p') (c := pT)
      (w := M.iso B B') (eX := tensorSpace I I') (eY := O.vacuumTensorSpace Y Y')
      (eM := (eN : (O.whiskerRight (tensorSector I I') (tensorDefect E E')).sector.space →L[ℂ] _))
      (eH := O.vacuumTensorSpace X₂ X₂') (eK := O.vacuumTensorSpace Y Y') (eL := eZ)
      (M.isTensorSplit B B')
      (fun z x hz v => (hTI.2.1 _ _ _ v).1 _
        ((B.tensorProduct B').map_left toGluingBlack z x hz))
      (fun z y hz v => (hTI.2.1 _ _ _ v).2 _
        ((B.tensorProduct B').map_right toGluingBlack z y hz))
      (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heN _).trans (splitRight_spec I I' ξ₁ ξ₂ ξ η₁ η₂ hξ))
      fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heZ _).trans (hp ξ₁ ξ₂ ξ η₁ η₂ hξ)

/-- The fusion of the dewhisker at a tensor product has fused maps that split. -/
theorem pairMapsSplit_dewhiskerRightFusion
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector H H') (tensorSector I I')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, D₃, O.vertical H I⟩ ⟨A', B', D', D₃', O.vertical H' I'⟩)
    (tΘ : Θ.tgt = NetIso.id (B.tensor B').net)
    (k₁ : (⟨_, _, _, _, O.whiskerRight (O.vertical (tensorSector H H') (tensorSector I I'))
        (tensorDefect E E')⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.whiskerRight (tensorSector (O.vertical H I) (O.vertical H' I'))
        (tensorDefect E E')⟩)
    (hk₁ : IsHorizontalValue
      (O.rightFusion (O.vertical (tensorSector H H') (tensorSector I I')) (tensorDefect E E'))
      (O.rightFusion (tensorSector (O.vertical H I) (O.vertical H' I')) (tensorDefect E E'))
      Θ (SectorHom.id _) k₁.toCLM)
    {eV : (O.vertical (tensorSector H H') (tensorSector I I')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical H I).sector.space (O.vertical H' I').sector.space}
    (heV : ∀ v, eV v = tensorSpace (O.vertical H I) (O.vertical H' I') (Θ.toCLM v))
    {eW : (O.vertical (O.vacuum (tensorDefect E E'))
        (O.vacuum (tensorDefect E E'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical (O.vacuum E) (O.vacuum E)).sector.space
        (O.vertical (O.vacuum E') (O.vacuum E')).sector.space}
    (hW : ∀ η₁ η₂, SectorHom.toCLM (O.exists_isTopUnit (O.vacuum (tensorDefect E E'))).choose.hom
        (eW.symm (tensorVector η₁ η₂)) = (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩).symm
      (tensorVector (SectorHom.toCLM (O.exists_isTopUnit (O.vacuum E)).choose.hom η₁)
        (SectorHom.toCLM (O.exists_isTopUnit (O.vacuum E')).choose.hom η₂)))
    {eL : (O.whiskerRight (tensorSector H H') (tensorDefect E E')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.whiskerRight H E).sector.space (O.whiskerRight H' E').sector.space}
    (heL : ∀ x, eL x = tensorSpace (O.whiskerRight H E) (O.whiskerRight H' E')
      ((splitRight M E E' H H').toCLM x)) :
    PairMapsSplit (exists_dewhiskerRightFusion H I E).choose
      (exists_dewhiskerRightFusion H' I' E').choose
      (exists_dewhiskerRightFusion (tensorSector H H') (tensorSector I I')
        (tensorDefect E E')).choose
      (O.rightFusion H E) (O.rightFusion H' E')
      (O.rightFusion (tensorSector H H') (tensorDefect E E')) eV eW
      ((tensorSpace (O.whiskerRight (O.vertical H I) E)
        (O.whiskerRight (O.vertical H' I') E')).toLinearIsometry.toContinuousLinearMap ∘L
          (splitRight M E E' (O.vertical H I) (O.vertical H' I')).toCLM ∘L k₁.toCLM)
      (tensorSpace H H') (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩) eL := by
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  let sV := splitRight M E E' (O.vertical H I) (O.vertical H' I')
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T
  obtain ⟨hl, hr⟩ := firstBimodule_factor Θ tΘ heV
  refine pairMapsSplit_of_interchange (M.isTensorSplit B B') hl hr
    (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heL _).trans
      (splitRight_spec H H' ξ₁ ξ₂ ξ η₁ η₂ hξ)
  have hd₀ := isHorizontalValue_comp
    (exists_dewhiskerRightFusion _ _ _).choose_spec.1 hk₁
  show tensorSpace (O.whiskerRight (O.vertical H I) E) (O.whiskerRight (O.vertical H' I') E')
    (sV.toCLM (k₁.toCLM _)) = _
  exact interchange_of_values
    (g := SectorHom.id _) (g' := SectorHom.id _) (g₀ := SectorHom.comp (SectorHom.id _) Θ)
    (u := (O.exists_isTopUnit (O.vacuum E)).choose.hom)
    (u' := (O.exists_isTopUnit (O.vacuum E')).choose.hom)
    (u₀ := SectorHom.comp (O.exists_isTopUnit (O.vacuum (tensorDefect E E'))).choose.hom
      (SectorHom.id _))
    (k := k₁.toCLM ∘L ContinuousLinearMap.id ℂ _) (T := sV.toCLM) (eH := eV) (eK := eW)
    (w := M.iso B B') (r := O.rightFusion (O.vertical H I) E)
    (r' := O.rightFusion (O.vertical H' I') E')
    (r₀ := O.rightFusion (tensorSector (O.vertical H I) (O.vertical H' I')) (tensorDefect E E'))
    (eH₁ := tensorSpace (O.vertical H I) (O.vertical H' I'))
    (eK₁ := O.vacuumTensorSpace Y Y') rfl rfl
    (congrArg (fun q => (NetIso.id _).comp q) tΘ)
    (congrArg DefectHom.src (O.exists_isTopUnit (O.vacuum E)).choose_spec.1 :)
    (congrArg DefectHom.src (O.exists_isTopUnit (O.vacuum E')).choose_spec.1 :)
    ((congrArg (fun q : NetIso _ _ => q.comp (NetIso.id _)) (congrArg DefectHom.src
      (O.exists_isTopUnit (O.vacuum (tensorDefect E E'))).choose_spec.1 :)).trans rfl)
    (exists_dewhiskerRightFusion H I E).choose_spec.1
    (exists_dewhiskerRightFusion H' I' E').choose_spec.1
    hd₀
    (fun x => (heV x).symm.trans (DFunLike.congr_fun HilbertTensor.map_one (eV x)).symm) hW
    (splitRight_spec (O.vertical H I) (O.vertical H' I')) ξ₁ ξ₂ ξ η₁ η₂ hξ

/-- **The right dewhisker at tensor products, on operators**: when the presentations split, it is
the tensor product of the two, through morphisms with the values of the comparisons. -/
theorem dewhiskerRight_tensor_apply (hp : O.IsTensorPresentation M p p' pT)
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector H H') (tensorSector I I')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, D₃, O.vertical H I⟩ ⟨A', B', D', D₃', O.vertical H' I'⟩)
    (tΘ : Θ.tgt = NetIso.id (B.tensor B').net)
    (hΘ : O.IsVerticalSplit H I H' I' Θ.toCLM)
    (k₁ : (⟨_, _, _, _, O.whiskerRight (O.vertical (tensorSector H H') (tensorSector I I'))
        (tensorDefect E E')⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.whiskerRight (tensorSector (O.vertical H I) (O.vertical H' I'))
        (tensorDefect E E')⟩)
    (hk₁ : IsHorizontalValue
      (O.rightFusion (O.vertical (tensorSector H H') (tensorSector I I')) (tensorDefect E E'))
      (O.rightFusion (tensorSector (O.vertical H I) (O.vertical H' I')) (tensorDefect E E'))
      Θ (SectorHom.id _) k₁.toCLM)
    (k₂ : (⟨_, _, _, _, O.vertical (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
        (O.whiskerRight (tensorSector I I') (tensorDefect E E'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerRight I E) (O.whiskerRight I' E'))⟩)
    (hk₂ : O.IsVerticalValue (splitRight M E E' H H') (splitRight M E E' I I') k₂.toCLM)
    (Θ₂ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerRight I E) (O.whiskerRight I' E'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight I E)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerRight H' E') (O.whiskerRight I' E')⟩)
    (hΘ₂ : O.IsVerticalSplit (O.whiskerRight H E) (O.whiskerRight I E) (O.whiskerRight H' E')
      (O.whiskerRight I' E') Θ₂.toCLM)
    (v : (O.whiskerRight (O.vertical (tensorSector H H') (tensorSector I I'))
      (tensorDefect E E')).sector.space) :
    (SectorObj.tensorMap (dewhiskerRight H I p).hom (dewhiskerRight H' I' p').hom).toCLM
        ((splitRight M E E' (O.vertical H I) (O.vertical H' I')).toCLM (k₁.toCLM v)) =
      Θ₂.toCLM (k₂.toCLM ((dewhiskerRight (tensorSector H H') (tensorSector I I') pT).hom.toCLM
        v)) := by
  let X₂ : DefectObj := ⟨A, B, D₂⟩
  let X₂' : DefectObj := ⟨A', B', D₂'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  let sV := splitRight M E E' (O.vertical H I) (O.vertical H' I')
  have hTI := SectorObj.isTensor ⟨A, B, D₂, D₃, I⟩ ⟨A', B', D₂', D₃', I'⟩
  have hTH := SectorObj.isTensor ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩
  have hTE := O.isTensor_vacuumTensorSpace X₂ X₂'
  have hTE' := O.isTensor_vacuumTensorSpace Y Y'
  -- the identifications of the fusions
  obtain ⟨eV, heV, sVert⟩ := exists_slicesSplit_vertical hΘ
  obtain ⟨eL, heL⟩ := exists_splitRightSpace (M := M) (E := E) (E' := E') H H'
  obtain ⟨eN, heN⟩ := exists_splitRightSpace (M := M) (E := E) (E' := E') I I'
  obtain ⟨eW, sW, hW⟩ := IsTopUnit.exists_split (O.vacuumTensorSpace Y Y')
    (O.vacuumTensorSpace Y Y') (O.exists_isTopUnit (O.vacuum E)).choose_spec
    (O.exists_isTopUnit (O.vacuum E')).choose_spec
    (O.exists_isTopUnit (O.vacuum (tensorDefect E E'))).choose_spec
  obtain ⟨eZ, w₀, hw₀, heZ, hu₀⟩ :=
    O.exists_compositeVacuumSpace (X := X₂) (Y := Y) (X' := X₂') (Y' := Y') rfl rfl
  let eX : (O.vertical (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
      (O.whiskerRight (tensorSector I I') (tensorDefect E E'))).sector.space →L[ℂ]
      HilbertTensor (O.vertical (O.whiskerRight H E) (O.whiskerRight I E)).sector.space
        (O.vertical (O.whiskerRight H' E') (O.whiskerRight I' E')).sector.space :=
    (tensorSpace (O.vertical (O.whiskerRight H E) (O.whiskerRight I E))
      (O.vertical (O.whiskerRight H' E')
        (O.whiskerRight I' E'))).toLinearIsometry.toContinuousLinearMap ∘L Θ₂.toCLM ∘L k₂.toCLM
  let eY : (O.whiskerRight (O.vertical (tensorSector H H') (tensorSector I I'))
      (tensorDefect E E')).sector.space →L[ℂ]
      HilbertTensor (O.whiskerRight (O.vertical H I) E).sector.space
        (O.whiskerRight (O.vertical H' I') E').sector.space :=
    (tensorSpace (O.whiskerRight (O.vertical H I) E)
      (O.whiskerRight (O.vertical H' I') E')).toLinearIsometry.toContinuousLinearMap ∘L
        sV.toCLM ∘L k₁.toCLM
  -- the split slices and fused maps
  have sX : SlicesSplit (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight I E))
      (O.verticalFusion (O.whiskerRight H' E') (O.whiskerRight I' E'))
      (O.verticalFusion (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
        (O.whiskerRight (tensorSector I I') (tensorDefect E E')))
      (O.vacuumIso (O.comp D₂ E)) (O.vacuumIso (O.comp D₂' E'))
      (O.vacuumIso (O.comp (tensorDefect D₂ D₂') (tensorDefect E E'))) eL eN eX eZ :=
    slicesSplit_of_morphisms (O := O)
      (G := O.comp D₂ E) (G' := O.comp D₂' E')
      (G₀ := O.comp (tensorDefect D₂ D₂') (tensorDefect E E'))
      (L := O.whiskerRight (tensorSector H H') (tensorDefect E E'))
      (N := O.whiskerRight (tensorSector I I') (tensorDefect E E'))
      (L₁ := O.whiskerRight H E) (L₂ := O.whiskerRight H' E') (N₁ := O.whiskerRight I E)
      (N₂ := O.whiskerRight I' E') (eL := eL) (eN := eN) (W := w₀) (eZ := eZ)
      (Θ := Θ₂.toCLM) (k := k₂.toCLM) (s := splitRight M E E' H H')
      (t := splitRight M E E' I I')
      (O.splitTensor (X := X₂) (Y := Y) (X' := X₂') (Y' := Y') rfl rfl)
      (lower_splitRight H H') (upper_splitRight I I') heL heN hw₀ hu₀ hΘ₂ hk₂
  have sN : PairMapsSplit (O.rightFusion I E) (O.rightFusion I' E')
      (O.rightFusion (tensorSector I I') (tensorDefect E E')) p p' pT (tensorSpace I I')
      (O.vacuumTensorSpace Y Y')
      (eN : (O.whiskerRight (tensorSector I I') (tensorDefect E E')).sector.space →L[ℂ] _)
      (O.vacuumTensorSpace X₂ X₂') (O.vacuumTensorSpace Y Y') eZ :=
    pairMapsSplit_presentationRight I I' hp heN heZ
  have sY : PairMapsSplit (exists_dewhiskerRightFusion H I E).choose
      (exists_dewhiskerRightFusion H' I' E').choose
      (exists_dewhiskerRightFusion (tensorSector H H') (tensorSector I I')
        (tensorDefect E E')).choose
      (O.rightFusion H E) (O.rightFusion H' E')
      (O.rightFusion (tensorSector H H') (tensorDefect E E')) eV eW eY (tensorSpace H H')
      (O.vacuumTensorSpace Y Y') eL :=
    pairMapsSplit_dewhiskerRightFusion H I H' I' Θ tΘ k₁ hk₁ heV hW heL
  have key := IsInterchangeIso.map_tensor
    (exists_isInterchangeIso (O.rightFusion H E) (O.rightFusion I E)
      (exists_dewhiskerRightFusion H I E).choose p).choose_spec
    (exists_isInterchangeIso (O.rightFusion H' E') (O.rightFusion I' E')
      (exists_dewhiskerRightFusion H' I' E').choose p').choose_spec
    (exists_isInterchangeIso (O.rightFusion (tensorSector H H') (tensorDefect E E'))
      (O.rightFusion (tensorSector I I') (tensorDefect E E'))
      (exists_dewhiskerRightFusion (tensorSector H H') (tensorSector I I')
        (tensorDefect E E')).choose pT).choose_spec
    (fun h₁ h₂ => h₁.tensor hTI hTE h₂) (fun h₁ h₂ => h₁.tensor hTE' hTE' h₂)
    sVert sW sX sN sY v
  exact (SectorObj.space _ _).injective ((space_tensorMap _ _ _).trans key.symm)

/-- **The right dewhisker at tensor products**: when the presentations split, it is the tensor
product of the two, through morphisms with the values and defects of the comparisons. -/
theorem dewhiskerRight_tensor (hp : O.IsTensorPresentation M p p' pT)
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector H H') (tensorSector I I')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, B, D, D₃, O.vertical H I⟩ ⟨A', B', D', D₃', O.vertical H' I'⟩)
    (uΘ : upperFunctor.map Θ = 𝟙 _) (hΘ : O.IsVerticalSplit H I H' I' Θ.toCLM)
    (k₁ : (⟨_, _, _, _, O.whiskerRight (O.vertical (tensorSector H H') (tensorSector I I'))
        (tensorDefect E E')⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.whiskerRight (tensorSector (O.vertical H I) (O.vertical H' I'))
        (tensorDefect E E')⟩)
    (u₁ : upperFunctor.map k₁ = 𝟙 _) (l₁ : lowerFunctor.map k₁ = 𝟙 _)
    (hk₁ : IsHorizontalValue
      (O.rightFusion (O.vertical (tensorSector H H') (tensorSector I I')) (tensorDefect E E'))
      (O.rightFusion (tensorSector (O.vertical H I) (O.vertical H' I')) (tensorDefect E E'))
      Θ (SectorHom.id _) k₁.toCLM)
    (k₂ : (⟨_, _, _, _, O.vertical (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
        (O.whiskerRight (tensorSector I I') (tensorDefect E E'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerRight I E) (O.whiskerRight I' E'))⟩)
    (u₂ : upperFunctor.map k₂ = upperFunctor.map (splitRight M E E' H H'))
    (l₂ : lowerFunctor.map k₂ = lowerFunctor.map (splitRight M E E' I I'))
    (hk₂ : O.IsVerticalValue (splitRight M E E' H H') (splitRight M E E' I I') k₂.toCLM)
    (Θ₂ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerRight I E) (O.whiskerRight I' E'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight I E)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerRight H' E') (O.whiskerRight I' E')⟩)
    (su : upperFunctor.map Θ₂ = 𝟙 _) (sl : lowerFunctor.map Θ₂ = 𝟙 _)
    (hΘ₂ : O.IsVerticalSplit (O.whiskerRight H E) (O.whiskerRight I E) (O.whiskerRight H' E')
      (O.whiskerRight I' E') Θ₂.toCLM) :
    k₁ ≫ splitRight M E E' (O.vertical H I) (O.vertical H' I') ≫
        SectorObj.tensorMap (dewhiskerRight H I p).hom (dewhiskerRight H' I' p').hom =
      (dewhiskerRight (tensorSector H H') (tensorSector I I') pT).hom ≫ k₂ ≫ Θ₂ := by
  obtain ⟨eu, el⟩ := dewhiskerRight_boundary (tensorSector H H') (tensorSector I I') pT
  obtain ⟨eu₁, el₁⟩ := dewhiskerRight_boundary H I p
  obtain ⟨eu₂, el₂⟩ := dewhiskerRight_boundary H' I' p'
  refine SectorObj.hom_ext ?_ ?_ (ContinuousLinearMap.ext fun v =>
    dewhiskerRight_tensor_apply H I H' I' hp Θ (congrArg DefectHom.tgt uΘ :) hΘ k₁ hk₁ k₂ hk₂
      Θ₂ hΘ₂ v)
  · refine (map_comp₃_eq upperFunctor u₁ (upper_splitRight (O.vertical H I) (O.vertical H' I'))
      ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap eu₁ eu₂).trans
        (DefectObj.tensorMap_id _ _)))).trans
      (Eq.trans ?_ (map_comp₃_eq upperFunctor eu (u₂.trans (upper_splitRight H H')) su).symm)
    exact rfl
  · refine (map_comp₃_eq lowerFunctor l₁ (lower_splitRight (O.vertical H I) (O.vertical H' I'))
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap el₁ el₂).trans
        (DefectObj.tensorMap_id _ _)))).trans
      (Eq.trans ?_ (map_comp₃_eq lowerFunctor el (l₂.trans (lower_splitRight I I')) sl).symm)
    exact rfl

end Operations

end FieldTheoryResults.ConformalNets

end

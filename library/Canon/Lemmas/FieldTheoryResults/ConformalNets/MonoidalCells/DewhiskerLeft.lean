/-
The left dewhisker at tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.UnitorSplit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Dewhisker

/-!
# The left dewhisker at tensor products

When the presentations of fused vacuum sectors split, the left dewhisker at tensor products is
the tensor product of the dewhiskers at the factors, through the comparisons of whiskers and of
vertical composites with tensor products.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_tensor`: the statement.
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
  (D : Defect A B) (D' : Defect A' B') {E E₂ E₃ : Defect B C} {E' E₂' E₃' : Defect B' C'}
  (K : DefectSector E E₂) (L : DefectSector E₂ E₃) (K' : DefectSector E' E₂')
  (L' : DefectSector E₂' E₃')

/-- The comparison of left whiskers of tensor products, at sectors between given defects. -/
abbrev splitLeft :
    (⟨_, _, _, _, O.whiskerLeft (tensorDefect D D') (tensorSector K K')⟩ : SectorObj) ⟶
      ⟨_, _, _, _, tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K')⟩ :=
  O.splitWhiskerLeft M (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', D'⟩) (H := ⟨B, C, E, E₂, K⟩)
    (H' := ⟨B', C', E', E₂', K'⟩) rfl rfl

variable {M} {D D'}

/-- It carries fused products of tensor products to tensor products of fused products. -/
theorem splitLeft_spec :
    IsHorizontalInterchange (O.leftFusion D K) (O.leftFusion D' K')
      (O.leftFusion (tensorDefect D D') (tensorSector K K')) (M.iso B B')
      (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩) (tensorSpace K K')
      (tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K'))
      (splitLeft M D D' K K').toCLM :=
  O.isLeftWhiskerSplit_splitWhiskerLeft M (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', D'⟩)
    (H := ⟨B, C, E, E₂, K⟩) (H' := ⟨B', C', E', E₂', K'⟩) rfl rfl

/-- Its upper defect is the comparison of composites. -/
theorem upper_splitLeft :
    upperFunctor.map (splitLeft M D D' K K') = O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩)
      (X' := ⟨A', B', D'⟩) (Y' := ⟨B', C', E'⟩) rfl rfl :=
  O.upper_splitWhiskerLeft M (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', D'⟩) (H := ⟨B, C, E, E₂, K⟩)
    (H' := ⟨B', C', E', E₂', K'⟩) rfl rfl

/-- Its lower defect is the comparison of composites. -/
theorem lower_splitLeft :
    lowerFunctor.map (splitLeft M D D' K K') = O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E₂⟩)
      (X' := ⟨A', B', D'⟩) (Y' := ⟨B', C', E₂'⟩) rfl rfl :=
  O.lower_splitWhiskerLeft M (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', D'⟩) (H := ⟨B, C, E, E₂, K⟩)
    (H' := ⟨B', C', E', E₂', K'⟩) rfl rfl

/-- It is read as an identification of the whisker as a tensor product. -/
theorem exists_splitLeftSpace :
    ∃ e : (O.whiskerLeft (tensorDefect D D') (tensorSector K K')).sector.space ≃ₗᵢ[ℂ]
        HilbertTensor (O.whiskerLeft D K).sector.space (O.whiskerLeft D' K').sector.space,
      ∀ x, e x = tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K')
        ((splitLeft M D D' K K').toCLM x) := by
  have hV := SectorObj.isTensor ⟨B, C, E, E₂, K⟩ ⟨B', C', E', E₂', K'⟩
  have hU := O.isTensor_vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange hU hV (M.isTensorSplit B B')
    (tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K')) (O.leftFusion D K)
    (O.leftFusion D' K') (O.leftFusion (tensorDefect D D') (tensorSector K K'))
  have h := IsHorizontalInterchange.eq hU (M.isTensorSplit B B') hu (splitLeft_spec K K')
  exact ⟨u.trans (tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K')),
    fun x => congrArg (tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K'))
      (DFunLike.congr_fun h x)⟩

variable {p : O.VacuumPresentation D E₂} {p' : O.VacuumPresentation D' E₂'}
  {pT : O.VacuumPresentation (tensorDefect D D') (tensorDefect E₂ E₂')}

/-- Left whiskers and split presentations have fused maps that split. -/
theorem pairMapsSplit_presentationLeft (hp : O.IsTensorPresentation M p p' pT)
    {eN : (O.whiskerLeft (tensorDefect D D') (tensorSector L L')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.whiskerLeft D L).sector.space (O.whiskerLeft D' L').sector.space}
    (heN : ∀ x, eN x = tensorSpace (O.whiskerLeft D L) (O.whiskerLeft D' L')
      ((splitLeft M D D' L L').toCLM x))
    {eZ : (O.vacuum (O.comp (tensorDefect D D') (tensorDefect E₂ E₂'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum (O.comp D E₂)).sector.space (O.vacuum (O.comp D' E₂')).sector.space}
    (heZ : ∀ x, eZ x = O.vacuumTensorSpace ⟨A, C, O.comp D E₂⟩ ⟨A', C', O.comp D' E₂'⟩
      ((O.vacuumFunctor.map (O.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, C, E₂⟩)
        (X' := ⟨A', B', D'⟩) (Y' := ⟨B', C', E₂'⟩) rfl rfl)).toCLM x)) :
    PairMapsSplit (O.leftFusion D L) (O.leftFusion D' L')
      (O.leftFusion (tensorDefect D D') (tensorSector L L')) p p' pT
      (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩) (tensorSpace L L')
      (eN : (O.whiskerLeft (tensorDefect D D') (tensorSector L L')).sector.space →L[ℂ] _)
      (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (O.vacuumTensorSpace ⟨B, C, E₂⟩ ⟨B', C', E₂'⟩) eZ := by
  have hTD := O.isTensor_vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T
  exact
    pairMapsSplit_of_interchange (d₁ := O.leftFusion D L) (d₂ := O.leftFusion D' L')
      (d := O.leftFusion (tensorDefect D D') (tensorSector L L')) (c₁ := p) (c₂ := p') (c := pT)
      (w := M.iso B B') (eX := O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩) (eY := tensorSpace L L')
      (eM := (eN : (O.whiskerLeft (tensorDefect D D') (tensorSector L L')).sector.space →L[ℂ] _))
      (eH := O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩)
      (eK := O.vacuumTensorSpace ⟨B, C, E₂⟩ ⟨B', C', E₂'⟩) (eL := eZ)
      (M.isTensorSplit B B')
      (fun z x hz v => (hTD.2.1 _ _ _ v).1 _
        ((B.tensorProduct B').map_left toGluingBlack z x hz))
      (fun z y hz v => (hTD.2.1 _ _ _ v).2 _
        ((B.tensorProduct B').map_right toGluingBlack z y hz))
      (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heN _).trans (splitLeft_spec L L' ξ₁ ξ₂ ξ η₁ η₂ hξ))
      fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heZ _).trans (hp ξ₁ ξ₂ ξ η₁ η₂ hξ)

/-- The fusion of the dewhisker at a tensor product has fused maps that split. -/
theorem pairMapsSplit_dewhiskerLeftFusion
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector K K') (tensorSector L L')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨B, C, E, E₃, O.vertical K L⟩ ⟨B', C', E', E₃', O.vertical K' L'⟩)
    (sΘ : Θ.src = NetIso.id (B.tensor B').net)
    (k₁ : (⟨_, _, _, _, O.whiskerLeft (tensorDefect D D')
        (O.vertical (tensorSector K K') (tensorSector L L'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.whiskerLeft (tensorDefect D D')
        (tensorSector (O.vertical K L) (O.vertical K' L'))⟩)
    (hk₁ : IsHorizontalValue
      (O.leftFusion (tensorDefect D D') (O.vertical (tensorSector K K') (tensorSector L L')))
      (O.leftFusion (tensorDefect D D') (tensorSector (O.vertical K L) (O.vertical K' L')))
      (SectorHom.id _) Θ k₁.toCLM)
    {eW : (O.vertical (tensorSector K K') (tensorSector L L')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical K L).sector.space (O.vertical K' L').sector.space}
    (heW : ∀ v, eW v = tensorSpace (O.vertical K L) (O.vertical K' L') (Θ.toCLM v))
    {eV : (O.vertical (O.vacuum (tensorDefect D D'))
        (O.vacuum (tensorDefect D D'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical (O.vacuum D) (O.vacuum D)).sector.space
        (O.vertical (O.vacuum D') (O.vacuum D')).sector.space}
    (hV : ∀ η₁ η₂, SectorHom.toCLM (O.exists_isTopUnit (O.vacuum (tensorDefect D D'))).choose.hom
        (eV.symm (tensorVector η₁ η₂)) = (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩).symm
      (tensorVector (SectorHom.toCLM (O.exists_isTopUnit (O.vacuum D)).choose.hom η₁)
        (SectorHom.toCLM (O.exists_isTopUnit (O.vacuum D')).choose.hom η₂)))
    {eL : (O.whiskerLeft (tensorDefect D D') (tensorSector K K')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.whiskerLeft D K).sector.space (O.whiskerLeft D' K').sector.space}
    (heL : ∀ x, eL x = tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K')
      ((splitLeft M D D' K K').toCLM x)) :
    PairMapsSplit (exists_dewhiskerLeftFusion D K L).choose
      (exists_dewhiskerLeftFusion D' K' L').choose
      (exists_dewhiskerLeftFusion (tensorDefect D D') (tensorSector K K')
        (tensorSector L L')).choose
      (O.leftFusion D K) (O.leftFusion D' K')
      (O.leftFusion (tensorDefect D D') (tensorSector K K')) eV eW
      ((tensorSpace (O.whiskerLeft D (O.vertical K L))
        (O.whiskerLeft D' (O.vertical K' L'))).toLinearIsometry.toContinuousLinearMap ∘L
          (splitLeft M D D' (O.vertical K L) (O.vertical K' L')).toCLM ∘L k₁.toCLM)
      (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩) (tensorSpace K K') eL := by
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let sV := splitLeft M D D' (O.vertical K L) (O.vertical K' L')
  have tu : ∀ {P Q : FiniteNet} (G : Defect P Q),
      SectorHom.tgt (O.exists_isTopUnit (O.vacuum G)).choose.hom = NetIso.id Q.net := fun G =>
    (congrArg DefectHom.tgt (O.exists_isTopUnit (O.vacuum G)).choose_spec.1 :)
  have hg := apply_eq_map_of_symm hV
  obtain ⟨hl, hr⟩ := firstBimodule_factor_of_iso (O.isTensor_vacuumTensorSpace X X')
    (O.exists_isTopUnit (O.vacuum (tensorDefect D D'))).choose
    (O.exists_isTopUnit (O.vacuum (tensorDefect D D'))).choose_spec.1
    (O.exists_isTopUnit (O.vacuum D)).choose (O.exists_isTopUnit (O.vacuum D)).choose_spec.1
    (O.exists_isTopUnit (O.vacuum D')).choose (O.exists_isTopUnit (O.vacuum D')).choose_spec.1 hV
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T
  refine pairMapsSplit_of_interchange (M.isTensorSplit B B') hl hr
    (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heL _).trans
      (splitLeft_spec K K' ξ₁ ξ₂ ξ η₁ η₂ hξ)
  have hd₀ := isHorizontalValue_comp
    (exists_dewhiskerLeftFusion _ _ _).choose_spec.1 hk₁
  show tensorSpace (O.whiskerLeft D (O.vertical K L)) (O.whiskerLeft D' (O.vertical K' L'))
    (sV.toCLM (k₁.toCLM _)) = _
  exact interchange_of_values
    (g := (O.exists_isTopUnit (O.vacuum D)).choose.hom)
    (g' := (O.exists_isTopUnit (O.vacuum D')).choose.hom)
    (g₀ := SectorHom.comp (O.exists_isTopUnit (O.vacuum (tensorDefect D D'))).choose.hom
      (SectorHom.id _))
    (u := SectorHom.id _) (u' := SectorHom.id _) (u₀ := SectorHom.comp (SectorHom.id _) Θ)
    (k := k₁.toCLM ∘L ContinuousLinearMap.id ℂ _) (T := sV.toCLM) (eH := eV) (eK := eW)
    (w := M.iso B B') (r := O.leftFusion D (O.vertical K L))
    (r' := O.leftFusion D' (O.vertical K' L'))
    (r₀ := O.leftFusion (tensorDefect D D') (tensorSector (O.vertical K L) (O.vertical K' L')))
    (eH₁ := O.vacuumTensorSpace X X')
    (eK₁ := tensorSpace (O.vertical K L) (O.vertical K' L')) (tu D) (tu D')
    ((congrArg (fun q : NetIso _ _ => q.comp (NetIso.id _)) (tu (tensorDefect D D'))).trans rfl)
    rfl rfl (congrArg (fun q => (NetIso.id _).comp q) sΘ)
    (exists_dewhiskerLeftFusion D K L).choose_spec.1
    (exists_dewhiskerLeftFusion D' K' L').choose_spec.1 hd₀ hg
    (fun η₁ η₂ => (LinearIsometryEquiv.eq_symm_apply _).2
      ((heW _).symm.trans (eW.apply_symm_apply _)))
    (splitLeft_spec (O.vertical K L) (O.vertical K' L')) ξ₁ ξ₂ ξ η₁ η₂ hξ

/-- **The left dewhisker at tensor products, on operators**: when the presentations split, it is
the tensor product of the two, through morphisms with the values of the comparisons. -/
theorem dewhiskerLeft_tensor_apply (hp : O.IsTensorPresentation M p p' pT)
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector K K') (tensorSector L L')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨B, C, E, E₃, O.vertical K L⟩ ⟨B', C', E', E₃', O.vertical K' L'⟩)
    (sΘ : Θ.src = NetIso.id (B.tensor B').net)
    (hΘ : O.IsVerticalSplit K L K' L' Θ.toCLM)
    (k₁ : (⟨_, _, _, _, O.whiskerLeft (tensorDefect D D')
        (O.vertical (tensorSector K K') (tensorSector L L'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.whiskerLeft (tensorDefect D D')
        (tensorSector (O.vertical K L) (O.vertical K' L'))⟩)
    (hk₁ : IsHorizontalValue
      (O.leftFusion (tensorDefect D D') (O.vertical (tensorSector K K') (tensorSector L L')))
      (O.leftFusion (tensorDefect D D') (tensorSector (O.vertical K L) (O.vertical K' L')))
      (SectorHom.id _) Θ k₁.toCLM)
    (k₂ : (⟨_, _, _, _, O.vertical (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
        (O.whiskerLeft (tensorDefect D D') (tensorSector L L'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerLeft D L) (O.whiskerLeft D' L'))⟩)
    (hk₂ : O.IsVerticalValue (splitLeft M D D' K K') (splitLeft M D D' L L') k₂.toCLM)
    (Θ₂ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerLeft D L) (O.whiskerLeft D' L'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerLeft D L)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerLeft D' K') (O.whiskerLeft D' L')⟩)
    (hΘ₂ : O.IsVerticalSplit (O.whiskerLeft D K) (O.whiskerLeft D L) (O.whiskerLeft D' K')
      (O.whiskerLeft D' L') Θ₂.toCLM)
    (v : (O.whiskerLeft (tensorDefect D D')
      (O.vertical (tensorSector K K') (tensorSector L L'))).sector.space) :
    (SectorObj.tensorMap (dewhiskerLeft K L p).hom (dewhiskerLeft K' L' p').hom).toCLM
        ((splitLeft M D D' (O.vertical K L) (O.vertical K' L')).toCLM (k₁.toCLM v)) =
      Θ₂.toCLM (k₂.toCLM ((dewhiskerLeft (tensorSector K K') (tensorSector L L') pT).hom.toCLM
        v)) := by
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y₂ : DefectObj := ⟨B, C, E₂⟩
  let Y₂' : DefectObj := ⟨B', C', E₂'⟩
  let sV := splitLeft M D D' (O.vertical K L) (O.vertical K' L')
  have hTL := SectorObj.isTensor ⟨B, C, E₂, E₃, L⟩ ⟨B', C', E₂', E₃', L'⟩
  have hTD := O.isTensor_vacuumTensorSpace X X'
  have hTE := O.isTensor_vacuumTensorSpace Y₂ Y₂'
  -- the identifications of the fusions
  obtain ⟨eW, heW, sW⟩ := exists_slicesSplit_vertical hΘ
  obtain ⟨eL, heL⟩ := exists_splitLeftSpace (M := M) (D := D) (D' := D') K K'
  obtain ⟨eN, heN⟩ := exists_splitLeftSpace (M := M) (D := D) (D' := D') L L'
  obtain ⟨eV, sVert, hV⟩ := IsTopUnit.exists_split (O.vacuumTensorSpace X X')
    (O.vacuumTensorSpace X X') (O.exists_isTopUnit (O.vacuum D)).choose_spec
    (O.exists_isTopUnit (O.vacuum D')).choose_spec
    (O.exists_isTopUnit (O.vacuum (tensorDefect D D'))).choose_spec
  obtain ⟨eZ, w₀, hw₀, heZ, hu₀⟩ :=
    O.exists_compositeVacuumSpace (X := X) (Y := Y₂) (X' := X') (Y' := Y₂') rfl rfl
  let eX : (O.vertical (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
      (O.whiskerLeft (tensorDefect D D') (tensorSector L L'))).sector.space →L[ℂ]
      HilbertTensor (O.vertical (O.whiskerLeft D K) (O.whiskerLeft D L)).sector.space
        (O.vertical (O.whiskerLeft D' K') (O.whiskerLeft D' L')).sector.space :=
    (tensorSpace (O.vertical (O.whiskerLeft D K) (O.whiskerLeft D L))
      (O.vertical (O.whiskerLeft D' K')
        (O.whiskerLeft D' L'))).toLinearIsometry.toContinuousLinearMap ∘L Θ₂.toCLM ∘L k₂.toCLM
  let eY : (O.whiskerLeft (tensorDefect D D')
      (O.vertical (tensorSector K K') (tensorSector L L'))).sector.space →L[ℂ]
      HilbertTensor (O.whiskerLeft D (O.vertical K L)).sector.space
        (O.whiskerLeft D' (O.vertical K' L')).sector.space :=
    (tensorSpace (O.whiskerLeft D (O.vertical K L))
      (O.whiskerLeft D' (O.vertical K' L'))).toLinearIsometry.toContinuousLinearMap ∘L
        sV.toCLM ∘L k₁.toCLM
  -- the split slices and fused maps
  have sX : SlicesSplit (O.verticalFusion (O.whiskerLeft D K) (O.whiskerLeft D L))
      (O.verticalFusion (O.whiskerLeft D' K') (O.whiskerLeft D' L'))
      (O.verticalFusion (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
        (O.whiskerLeft (tensorDefect D D') (tensorSector L L')))
      (O.vacuumIso (O.comp D E₂)) (O.vacuumIso (O.comp D' E₂'))
      (O.vacuumIso (O.comp (tensorDefect D D') (tensorDefect E₂ E₂'))) eL eN eX eZ :=
    slicesSplit_of_morphisms (O := O)
      (G := O.comp D E₂) (G' := O.comp D' E₂')
      (G₀ := O.comp (tensorDefect D D') (tensorDefect E₂ E₂'))
      (L := O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
      (N := O.whiskerLeft (tensorDefect D D') (tensorSector L L'))
      (L₁ := O.whiskerLeft D K) (L₂ := O.whiskerLeft D' K') (N₁ := O.whiskerLeft D L)
      (N₂ := O.whiskerLeft D' L') (eL := eL) (eN := eN) (W := w₀) (eZ := eZ)
      (Θ := Θ₂.toCLM) (k := k₂.toCLM) (s := splitLeft M D D' K K')
      (t := splitLeft M D D' L L')
      (O.splitTensor (X := X) (Y := Y₂) (X' := X') (Y' := Y₂') rfl rfl)
      (lower_splitLeft K K') (upper_splitLeft L L') heL heN hw₀ hu₀ hΘ₂ hk₂
  have sN : PairMapsSplit (O.leftFusion D L) (O.leftFusion D' L')
      (O.leftFusion (tensorDefect D D') (tensorSector L L')) p p' pT (O.vacuumTensorSpace X X')
      (tensorSpace L L')
      (eN : (O.whiskerLeft (tensorDefect D D') (tensorSector L L')).sector.space →L[ℂ] _)
      (O.vacuumTensorSpace X X') (O.vacuumTensorSpace Y₂ Y₂') eZ :=
    pairMapsSplit_presentationLeft L L' hp heN heZ
  have sY : PairMapsSplit (exists_dewhiskerLeftFusion D K L).choose
      (exists_dewhiskerLeftFusion D' K' L').choose
      (exists_dewhiskerLeftFusion (tensorDefect D D') (tensorSector K K')
        (tensorSector L L')).choose
      (O.leftFusion D K) (O.leftFusion D' K')
      (O.leftFusion (tensorDefect D D') (tensorSector K K')) eV eW eY
      (O.vacuumTensorSpace X X') (tensorSpace K K') eL :=
    pairMapsSplit_dewhiskerLeftFusion K L K' L' Θ sΘ k₁ hk₁ heW hV heL
  have key := IsInterchangeIso.map_tensor
    (exists_isInterchangeIso (O.leftFusion D K) (O.leftFusion D L)
      (exists_dewhiskerLeftFusion D K L).choose p).choose_spec
    (exists_isInterchangeIso (O.leftFusion D' K') (O.leftFusion D' L')
      (exists_dewhiskerLeftFusion D' K' L').choose p').choose_spec
    (exists_isInterchangeIso (O.leftFusion (tensorDefect D D') (tensorSector K K'))
      (O.leftFusion (tensorDefect D D') (tensorSector L L'))
      (exists_dewhiskerLeftFusion (tensorDefect D D') (tensorSector K K')
        (tensorSector L L')).choose pT).choose_spec
    (fun h₁ h₂ => h₁.tensor hTD hTD h₂) (fun h₁ h₂ => h₁.tensor hTL hTE h₂)
    sVert sW sX sN sY v
  exact (SectorObj.space _ _).injective ((space_tensorMap _ _ _).trans key.symm)

/-- **The left dewhisker at tensor products**: when the presentations split, it is the tensor
product of the two, through morphisms with the values and defects of the comparisons. -/
theorem dewhiskerLeft_tensor (hp : O.IsTensorPresentation M p p' pT)
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector K K') (tensorSector L L')⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨B, C, E, E₃, O.vertical K L⟩ ⟨B', C', E', E₃', O.vertical K' L'⟩)
    (uΘ : upperFunctor.map Θ = 𝟙 _) (hΘ : O.IsVerticalSplit K L K' L' Θ.toCLM)
    (k₁ : (⟨_, _, _, _, O.whiskerLeft (tensorDefect D D')
        (O.vertical (tensorSector K K') (tensorSector L L'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.whiskerLeft (tensorDefect D D')
        (tensorSector (O.vertical K L) (O.vertical K' L'))⟩)
    (u₁ : upperFunctor.map k₁ = 𝟙 _) (l₁ : lowerFunctor.map k₁ = 𝟙 _)
    (hk₁ : IsHorizontalValue
      (O.leftFusion (tensorDefect D D') (O.vertical (tensorSector K K') (tensorSector L L')))
      (O.leftFusion (tensorDefect D D') (tensorSector (O.vertical K L) (O.vertical K' L')))
      (SectorHom.id _) Θ k₁.toCLM)
    (k₂ : (⟨_, _, _, _, O.vertical (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
        (O.whiskerLeft (tensorDefect D D') (tensorSector L L'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerLeft D L) (O.whiskerLeft D' L'))⟩)
    (u₂ : upperFunctor.map k₂ = upperFunctor.map (splitLeft M D D' K K'))
    (l₂ : lowerFunctor.map k₂ = lowerFunctor.map (splitLeft M D D' L L'))
    (hk₂ : O.IsVerticalValue (splitLeft M D D' K K') (splitLeft M D D' L L') k₂.toCLM)
    (Θ₂ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerLeft D L) (O.whiskerLeft D' L'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerLeft D L)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerLeft D' K') (O.whiskerLeft D' L')⟩)
    (su : upperFunctor.map Θ₂ = 𝟙 _) (sl : lowerFunctor.map Θ₂ = 𝟙 _)
    (hΘ₂ : O.IsVerticalSplit (O.whiskerLeft D K) (O.whiskerLeft D L) (O.whiskerLeft D' K')
      (O.whiskerLeft D' L') Θ₂.toCLM) :
    k₁ ≫ splitLeft M D D' (O.vertical K L) (O.vertical K' L') ≫
        SectorObj.tensorMap (dewhiskerLeft K L p).hom (dewhiskerLeft K' L' p').hom =
      (dewhiskerLeft (tensorSector K K') (tensorSector L L') pT).hom ≫ k₂ ≫ Θ₂ := by
  obtain ⟨eu, el⟩ := dewhiskerLeft_boundary (tensorSector K K') (tensorSector L L') pT
  obtain ⟨eu₁, el₁⟩ := dewhiskerLeft_boundary K L p
  obtain ⟨eu₂, el₂⟩ := dewhiskerLeft_boundary K' L' p'
  refine SectorObj.hom_ext ?_ ?_ (ContinuousLinearMap.ext fun v =>
    dewhiskerLeft_tensor_apply K L K' L' hp Θ (congrArg DefectHom.src uΘ :) hΘ k₁ hk₁ k₂ hk₂
      Θ₂ hΘ₂ v)
  · refine (map_comp₃_eq upperFunctor u₁ (upper_splitLeft (O.vertical K L) (O.vertical K' L'))
      ((SectorObj.upper_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap eu₁ eu₂).trans
        (DefectObj.tensorMap_id _ _)))).trans
      (Eq.trans ?_ (map_comp₃_eq upperFunctor eu (u₂.trans (upper_splitLeft K K')) su).symm)
    exact rfl
  · refine (map_comp₃_eq lowerFunctor l₁ (lower_splitLeft (O.vertical K L) (O.vertical K' L'))
      ((SectorObj.lower_tensorMap _ _).trans ((congrArg₂ DefectObj.tensorMap el₁ el₂).trans
        (DefectObj.tensorMap_id _ _)))).trans
      (Eq.trans ?_ (map_comp₃_eq lowerFunctor el (l₂.trans (lower_splitLeft L L')) sl).symm)
    exact rfl

end Operations

end FieldTheoryResults.ConformalNets

end

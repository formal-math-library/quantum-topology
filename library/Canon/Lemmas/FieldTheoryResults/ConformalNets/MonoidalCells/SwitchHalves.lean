/-
The two halves of the switch at tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.DewhiskerLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.DewhiskerRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch

/-!
# The two halves of the switch at tensor products

A horizontal fusion is either order of the whiskers of its factors. When the presentations split
and a comparison of a fusion of tensor products with two fusions is given, both readings at the
tensor products are the tensor products of the readings at the factors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchFirst_tensor_apply`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_tensor_apply`: the statements on operators.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations} {M : O.MiddleSplitting} {A B C A' B' C' : FiniteNet}
  {D D₂ : Defect A B} {E E₂ : Defect B C} {D' D₂' : Defect A' B'} {E' E₂' : Defect B' C'}
  {H : DefectSector D D₂} {K : DefectSector E E₂} {H' : DefectSector D' D₂'}
  {K' : DefectSector E' E₂'} {Z : DefectSector (O.comp D E) (O.comp D₂ E₂)}
  {Z' : DefectSector (O.comp D' E') (O.comp D₂' E₂')}
  {Z'' : DefectSector (O.comp (tensorDefect D D') (tensorDefect E E'))
    (O.comp (tensorDefect D₂ D₂') (tensorDefect E₂ E₂'))}
  {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D₂ E₂) H.sector K.sector Z.sector}
  {c' : HorizontalFusion (O.middle B') (O.fusion D' E') (O.fusion D₂' E₂') H'.sector K'.sector
    Z'.sector}
  {c'' : HorizontalFusion (O.middle (B.tensor B'))
    (O.fusion (tensorDefect D D') (tensorDefect E E'))
    (O.fusion (tensorDefect D₂ D₂') (tensorDefect E₂ E₂')) (tensorSector H H').sector
    (tensorSector K K').sector Z''.sector}
  {m : Z''.sector.space →L[ℂ] (tensorSector Z Z').sector.space}

/-- The fusion of the first half at a tensor product has fused maps that split. -/
theorem pairMapsSplit_switchFusionFirst
    (hm : IsHorizontalInterchange c c' c'' (M.iso B B') (tensorSpace H H') (tensorSpace K K')
      (tensorSpace Z Z') m)
    {eV : (O.vertical (tensorSector H H') (O.vacuum (tensorDefect D₂ D₂'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical H (O.vacuum D₂)).sector.space
        (O.vertical H' (O.vacuum D₂')).sector.space}
    (hV : ∀ x y, SectorHom.toCLM (O.exists_isBottomUnit (tensorSector H H')).choose.hom
        (eV.symm (tensorVector x y)) = (tensorSpace H H').symm
      (tensorVector (SectorHom.toCLM (O.exists_isBottomUnit H).choose.hom x)
        (SectorHom.toCLM (O.exists_isBottomUnit H').choose.hom y)))
    {eW : (O.vertical (O.vacuum (tensorDefect E E')) (tensorSector K K')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical (O.vacuum E) K).sector.space
        (O.vertical (O.vacuum E') K').sector.space}
    (hW : ∀ x y, SectorHom.toCLM (O.exists_isTopUnit (tensorSector K K')).choose.hom
        (eW.symm (tensorVector x y)) = (tensorSpace K K').symm
      (tensorVector (SectorHom.toCLM (O.exists_isTopUnit K).choose.hom x)
        (SectorHom.toCLM (O.exists_isTopUnit K').choose.hom y)))
    {eL : (O.whiskerRight (tensorSector H H') (tensorDefect E E')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.whiskerRight H E).sector.space (O.whiskerRight H' E').sector.space}
    (heL : ∀ x, eL x = tensorSpace (O.whiskerRight H E) (O.whiskerRight H' E')
      ((splitRight M E E' H H').toCLM x)) :
    PairMapsSplit (exists_switchFusionFirst c).choose (exists_switchFusionFirst c').choose
      (exists_switchFusionFirst c'').choose (O.rightFusion H E) (O.rightFusion H' E')
      (O.rightFusion (tensorSector H H') (tensorDefect E E')) eV eW
      ((tensorSpace Z Z').toLinearIsometry.toContinuousLinearMap ∘L m) (tensorSpace H H')
      (O.vacuumTensorSpace ⟨B, C, E⟩ ⟨B', C', E'⟩) eL := by
  have hb : ∀ {P Q : FiniteNet} {F G : Defect P Q} (X : DefectSector F G),
      SectorHom.tgt (O.exists_isBottomUnit X).choose.hom = NetIso.id Q.net := fun X =>
    (congrArg DefectHom.tgt (O.exists_isBottomUnit X).choose_spec.1 :)
  have ht : ∀ {P Q : FiniteNet} {F G : Defect P Q} (X : DefectSector F G),
      SectorHom.src (O.exists_isTopUnit X).choose.hom = NetIso.id P.net := fun X =>
    (congrArg DefectHom.src (O.exists_isTopUnit X).choose_spec.1 :)
  obtain ⟨hl, hr⟩ := firstBimodule_factor_of_iso
    (SectorObj.isTensor ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩)
    (O.exists_isBottomUnit (tensorSector H H')).choose
    (O.exists_isBottomUnit (tensorSector H H')).choose_spec.1
    (O.exists_isBottomUnit H).choose (O.exists_isBottomUnit H).choose_spec.1
    (O.exists_isBottomUnit H').choose (O.exists_isBottomUnit H').choose_spec.1 hV
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T
  refine pairMapsSplit_of_interchange (M.isTensorSplit B B') hl hr
    (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heL _).trans
      (splitRight_spec H H' ξ₁ ξ₂ ξ η₁ η₂ hξ)
  exact interchange_of_values (g := (O.exists_isBottomUnit H).choose.hom)
    (g' := (O.exists_isBottomUnit H').choose.hom)
    (g₀ := (O.exists_isBottomUnit (tensorSector H H')).choose.hom)
    (u := (O.exists_isTopUnit K).choose.hom) (u' := (O.exists_isTopUnit K').choose.hom)
    (u₀ := (O.exists_isTopUnit (tensorSector K K')).choose.hom)
    (k := ContinuousLinearMap.id ℂ _) (T := m) (eH := eV) (eK := eW) (w := M.iso B B')
    (r := c) (r' := c') (r₀ := c'') (eH₁ := tensorSpace H H') (eK₁ := tensorSpace K K')
    (hb H) (hb H') (hb _) (ht K) (ht K') (ht _)
    (exists_switchFusionFirst c).choose_spec.1 (exists_switchFusionFirst c').choose_spec.1
    (exists_switchFusionFirst c'').choose_spec.1 (apply_eq_map_of_symm hV) hW hm ξ₁ ξ₂ ξ η₁ η₂ hξ

/-- The fusion of the second half at a tensor product has fused maps that split. -/
theorem pairMapsSplit_switchFusionSecond
    (hm : IsHorizontalInterchange c c' c'' (M.iso B B') (tensorSpace H H') (tensorSpace K K')
      (tensorSpace Z Z') m)
    {eV : (O.vertical (O.vacuum (tensorDefect D D')) (tensorSector H H')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical (O.vacuum D) H).sector.space
        (O.vertical (O.vacuum D') H').sector.space}
    (hV : ∀ x y, SectorHom.toCLM (O.exists_isTopUnit (tensorSector H H')).choose.hom
        (eV.symm (tensorVector x y)) = (tensorSpace H H').symm
      (tensorVector (SectorHom.toCLM (O.exists_isTopUnit H).choose.hom x)
        (SectorHom.toCLM (O.exists_isTopUnit H').choose.hom y)))
    {eW : (O.vertical (tensorSector K K') (O.vacuum (tensorDefect E₂ E₂'))).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vertical K (O.vacuum E₂)).sector.space
        (O.vertical K' (O.vacuum E₂')).sector.space}
    (hW : ∀ x y, SectorHom.toCLM (O.exists_isBottomUnit (tensorSector K K')).choose.hom
        (eW.symm (tensorVector x y)) = (tensorSpace K K').symm
      (tensorVector (SectorHom.toCLM (O.exists_isBottomUnit K).choose.hom x)
        (SectorHom.toCLM (O.exists_isBottomUnit K').choose.hom y)))
    {eL : (O.whiskerLeft (tensorDefect D D') (tensorSector K K')).sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.whiskerLeft D K).sector.space (O.whiskerLeft D' K').sector.space}
    (heL : ∀ x, eL x = tensorSpace (O.whiskerLeft D K) (O.whiskerLeft D' K')
      ((splitLeft M D D' K K').toCLM x)) :
    PairMapsSplit (exists_switchFusionSecond c).choose (exists_switchFusionSecond c').choose
      (exists_switchFusionSecond c'').choose (O.leftFusion D K) (O.leftFusion D' K')
      (O.leftFusion (tensorDefect D D') (tensorSector K K')) eV eW
      ((tensorSpace Z Z').toLinearIsometry.toContinuousLinearMap ∘L m)
      (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩) (tensorSpace K K') eL := by
  have ht : ∀ {P Q : FiniteNet} {F G : Defect P Q} (X : DefectSector F G),
      SectorHom.tgt (O.exists_isTopUnit X).choose.hom = NetIso.id Q.net := fun X =>
    (congrArg DefectHom.tgt (O.exists_isTopUnit X).choose_spec.1 :)
  have hb : ∀ {P Q : FiniteNet} {F G : Defect P Q} (X : DefectSector F G),
      SectorHom.src (O.exists_isBottomUnit X).choose.hom = NetIso.id P.net := fun X =>
    (congrArg DefectHom.src (O.exists_isBottomUnit X).choose_spec.1 :)
  obtain ⟨hl, hr⟩ := firstBimodule_factor_of_iso
    (SectorObj.isTensor ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩)
    (O.exists_isTopUnit (tensorSector H H')).choose
    (O.exists_isTopUnit (tensorSector H H')).choose_spec.1
    (O.exists_isTopUnit H).choose (O.exists_isTopUnit H).choose_spec.1
    (O.exists_isTopUnit H').choose (O.exists_isTopUnit H').choose_spec.1 hV
  intro a₁ a₂ a b₁ b₂ b T₁ T₂ T
  refine pairMapsSplit_of_interchange (M.isTensorSplit B B') hl hr
    (fun ξ₁ ξ₂ ξ η₁ η₂ hξ => ?_) fun ξ₁ ξ₂ ξ η₁ η₂ hξ => (heL _).trans
      (splitLeft_spec K K' ξ₁ ξ₂ ξ η₁ η₂ hξ)
  exact interchange_of_values (g := (O.exists_isTopUnit H).choose.hom)
    (g' := (O.exists_isTopUnit H').choose.hom)
    (g₀ := (O.exists_isTopUnit (tensorSector H H')).choose.hom)
    (u := (O.exists_isBottomUnit K).choose.hom) (u' := (O.exists_isBottomUnit K').choose.hom)
    (u₀ := (O.exists_isBottomUnit (tensorSector K K')).choose.hom)
    (k := ContinuousLinearMap.id ℂ _) (T := m) (eH := eV) (eK := eW) (w := M.iso B B')
    (r := c) (r' := c') (r₀ := c'') (eH₁ := tensorSpace H H') (eK₁ := tensorSpace K K')
    (ht H) (ht H') (ht _) (hb K) (hb K') (hb _)
    (exists_switchFusionSecond c).choose_spec.1 (exists_switchFusionSecond c').choose_spec.1
    (exists_switchFusionSecond c'').choose_spec.1 (apply_eq_map_of_symm hV) hW hm
    ξ₁ ξ₂ ξ η₁ η₂ hξ

/-- **The first half of the switch at tensor products, on operators.** -/
theorem switchFirst_tensor_apply
    (hm : IsHorizontalInterchange c c' c'' (M.iso B B') (tensorSpace H H') (tensorSpace K K')
      (tensorSpace Z Z') m)
    {p : O.VacuumPresentation D₂ E} {p' : O.VacuumPresentation D₂' E'}
    {pT : O.VacuumPresentation (tensorDefect D₂ D₂') (tensorDefect E E')}
    (hp : O.IsTensorPresentation M p p' pT)
    (k : (⟨_, _, _, _, O.vertical (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
        (O.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerLeft D₂ K) (O.whiskerLeft D₂' K'))⟩)
    (hk : O.IsVerticalValue (splitRight M E E' H H') (splitLeft M D₂ D₂' K K') k.toCLM)
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerRight H E) (O.whiskerRight H' E'))
        (tensorSector (O.whiskerLeft D₂ K) (O.whiskerLeft D₂' K'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D₂ K)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerRight H' E') (O.whiskerLeft D₂' K')⟩)
    (hΘ : O.IsVerticalSplit (O.whiskerRight H E) (O.whiskerLeft D₂ K) (O.whiskerRight H' E')
      (O.whiskerLeft D₂' K') Θ.toCLM)
    (v : Z''.sector.space) :
    (SectorObj.tensorMap (switchFirst c p).hom (switchFirst c' p').hom).toCLM (m v) =
      Θ.toCLM (k.toCLM ((switchFirst c'' pT).hom.toCLM v)) := by
  let X₂ : DefectObj := ⟨A, B, D₂⟩
  let X₂' : DefectObj := ⟨A', B', D₂'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', E'⟩
  have hTK := SectorObj.isTensor ⟨B, C, E, E₂, K⟩ ⟨B', C', E', E₂', K'⟩
  have hTX := O.isTensor_vacuumTensorSpace X₂ X₂'
  have hTY := O.isTensor_vacuumTensorSpace Y Y'
  obtain ⟨eV, sV, hV⟩ := IsBottomUnit.exists_split H H' (O.exists_isBottomUnit H).choose_spec
    (O.exists_isBottomUnit H').choose_spec
    (O.exists_isBottomUnit (tensorSector H H')).choose_spec
  obtain ⟨eW, sW, hW⟩ := IsTopUnit.exists_split (tensorSpace K K') (O.vacuumTensorSpace Y Y')
    (O.exists_isTopUnit K).choose_spec (O.exists_isTopUnit K').choose_spec
    (O.exists_isTopUnit (tensorSector K K')).choose_spec
  obtain ⟨eL, heL⟩ := exists_splitRightSpace (M := M) (E := E) (E' := E') H H'
  obtain ⟨eN, heN⟩ := exists_splitLeftSpace (M := M) (D := D₂) (D' := D₂') K K'
  obtain ⟨eZ, w₀, hw₀, heZ, hu₀⟩ :=
    O.exists_compositeVacuumSpace (X := X₂) (Y := Y) (X' := X₂') (Y' := Y') rfl rfl
  have sX : SlicesSplit (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D₂ K))
      (O.verticalFusion (O.whiskerRight H' E') (O.whiskerLeft D₂' K'))
      (O.verticalFusion (O.whiskerRight (tensorSector H H') (tensorDefect E E'))
        (O.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K')))
      (O.vacuumIso (O.comp D₂ E)) (O.vacuumIso (O.comp D₂' E'))
      (O.vacuumIso (O.comp (tensorDefect D₂ D₂') (tensorDefect E E'))) eL eN
      ((tensorSpace (O.vertical (O.whiskerRight H E) (O.whiskerLeft D₂ K))
        (O.vertical (O.whiskerRight H' E')
          (O.whiskerLeft D₂' K'))).toLinearIsometry.toContinuousLinearMap ∘L Θ.toCLM ∘L k.toCLM)
      eZ :=
    slicesSplit_of_morphisms (O := O)
      (G := O.comp D₂ E) (G' := O.comp D₂' E')
      (G₀ := O.comp (tensorDefect D₂ D₂') (tensorDefect E E'))
      (L := O.whiskerRight (tensorSector H H') (tensorDefect E E'))
      (N := O.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K'))
      (L₁ := O.whiskerRight H E) (L₂ := O.whiskerRight H' E') (N₁ := O.whiskerLeft D₂ K)
      (N₂ := O.whiskerLeft D₂' K') (eL := eL) (eN := eN) (W := w₀) (eZ := eZ)
      (Θ := Θ.toCLM) (k := k.toCLM) (s := splitRight M E E' H H')
      (t := splitLeft M D₂ D₂' K K')
      (O.splitTensor (X := X₂) (Y := Y) (X' := X₂') (Y' := Y') rfl rfl)
      (lower_splitRight H H') (upper_splitLeft K K') heL heN hw₀ hu₀ hΘ hk
  have sN : PairMapsSplit (O.leftFusion D₂ K) (O.leftFusion D₂' K')
      (O.leftFusion (tensorDefect D₂ D₂') (tensorSector K K')) p p' pT
      (O.vacuumTensorSpace X₂ X₂') (tensorSpace K K')
      (eN : (O.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K')).sector.space →L[ℂ] _)
      (O.vacuumTensorSpace X₂ X₂') (O.vacuumTensorSpace Y Y') eZ :=
    pairMapsSplit_presentationLeft K K' hp heN heZ
  have key := IsInterchangeIso.map_tensor
    (exists_isInterchangeIso (O.rightFusion H E) (O.leftFusion D₂ K)
      (exists_switchFusionFirst c).choose p).choose_spec
    (exists_isInterchangeIso (O.rightFusion H' E') (O.leftFusion D₂' K')
      (exists_switchFusionFirst c').choose p').choose_spec
    (exists_isInterchangeIso (O.rightFusion (tensorSector H H') (tensorDefect E E'))
      (O.leftFusion (tensorDefect D₂ D₂') (tensorSector K K'))
      (exists_switchFusionFirst c'').choose pT).choose_spec
    (fun h₁ h₂ => h₁.tensor hTX hTX h₂) (fun h₁ h₂ => h₁.tensor hTK hTY h₂)
    sV sW sX sN (pairMapsSplit_switchFusionFirst hm hV hW heL) v
  exact (SectorObj.space _ _).injective ((space_tensorMap _ _ _).trans key.symm)

/-- **The second half of the switch at tensor products, on operators.** -/
theorem switchSecond_tensor_apply
    (hm : IsHorizontalInterchange c c' c'' (M.iso B B') (tensorSpace H H') (tensorSpace K K')
      (tensorSpace Z Z') m)
    {p : O.VacuumPresentation D E₂} {p' : O.VacuumPresentation D' E₂'}
    {pT : O.VacuumPresentation (tensorDefect D D') (tensorDefect E₂ E₂')}
    (hp : O.IsTensorPresentation M p p' pT)
    (k : (⟨_, _, _, _, O.vertical (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
        (O.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂'))⟩ : SectorObj) ⟶
      ⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerRight H E₂) (O.whiskerRight H' E₂'))⟩)
    (hk : O.IsVerticalValue (splitLeft M D D' K K') (splitRight M E₂ E₂' H H') k.toCLM)
    (Θ : (⟨_, _, _, _, O.vertical (tensorSector (O.whiskerLeft D K) (O.whiskerLeft D' K'))
        (tensorSector (O.whiskerRight H E₂) (O.whiskerRight H' E₂'))⟩ : SectorObj) ⟶
      SectorObj.tensor ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E₂)⟩
        ⟨A', C', _, _, O.vertical (O.whiskerLeft D' K') (O.whiskerRight H' E₂')⟩)
    (hΘ : O.IsVerticalSplit (O.whiskerLeft D K) (O.whiskerRight H E₂) (O.whiskerLeft D' K')
      (O.whiskerRight H' E₂') Θ.toCLM)
    (v : Z''.sector.space) :
    (SectorObj.tensorMap (switchSecond c p).hom (switchSecond c' p').hom).toCLM (m v) =
      Θ.toCLM (k.toCLM ((switchSecond c'' pT).hom.toCLM v)) := by
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', D'⟩
  let Y₂ : DefectObj := ⟨B, C, E₂⟩
  let Y₂' : DefectObj := ⟨B', C', E₂'⟩
  have hTH := SectorObj.isTensor ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩
  have hTX := O.isTensor_vacuumTensorSpace X X'
  have hTY := O.isTensor_vacuumTensorSpace Y₂ Y₂'
  obtain ⟨eV, sV, hV⟩ := IsTopUnit.exists_split (tensorSpace H H') (O.vacuumTensorSpace X X')
    (O.exists_isTopUnit H).choose_spec (O.exists_isTopUnit H').choose_spec
    (O.exists_isTopUnit (tensorSector H H')).choose_spec
  obtain ⟨eW, sW, hW⟩ := IsBottomUnit.exists_split K K' (O.exists_isBottomUnit K).choose_spec
    (O.exists_isBottomUnit K').choose_spec
    (O.exists_isBottomUnit (tensorSector K K')).choose_spec
  obtain ⟨eL, heL⟩ := exists_splitLeftSpace (M := M) (D := D) (D' := D') K K'
  obtain ⟨eN, heN⟩ := exists_splitRightSpace (M := M) (E := E₂) (E' := E₂') H H'
  obtain ⟨eZ, w₀, hw₀, heZ, hu₀⟩ :=
    O.exists_compositeVacuumSpace (X := X) (Y := Y₂) (X' := X') (Y' := Y₂') rfl rfl
  have sX : SlicesSplit (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E₂))
      (O.verticalFusion (O.whiskerLeft D' K') (O.whiskerRight H' E₂'))
      (O.verticalFusion (O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
        (O.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂')))
      (O.vacuumIso (O.comp D E₂)) (O.vacuumIso (O.comp D' E₂'))
      (O.vacuumIso (O.comp (tensorDefect D D') (tensorDefect E₂ E₂'))) eL eN
      ((tensorSpace (O.vertical (O.whiskerLeft D K) (O.whiskerRight H E₂))
        (O.vertical (O.whiskerLeft D' K')
          (O.whiskerRight H' E₂'))).toLinearIsometry.toContinuousLinearMap ∘L Θ.toCLM ∘L k.toCLM)
      eZ :=
    slicesSplit_of_morphisms (O := O)
      (G := O.comp D E₂) (G' := O.comp D' E₂')
      (G₀ := O.comp (tensorDefect D D') (tensorDefect E₂ E₂'))
      (L := O.whiskerLeft (tensorDefect D D') (tensorSector K K'))
      (N := O.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂'))
      (L₁ := O.whiskerLeft D K) (L₂ := O.whiskerLeft D' K') (N₁ := O.whiskerRight H E₂)
      (N₂ := O.whiskerRight H' E₂') (eL := eL) (eN := eN) (W := w₀) (eZ := eZ)
      (Θ := Θ.toCLM) (k := k.toCLM) (s := splitLeft M D D' K K')
      (t := splitRight M E₂ E₂' H H')
      (O.splitTensor (X := X) (Y := Y₂) (X' := X') (Y' := Y₂') rfl rfl)
      (lower_splitLeft K K') (upper_splitRight H H') heL heN hw₀ hu₀ hΘ hk
  have sN : PairMapsSplit (O.rightFusion H E₂) (O.rightFusion H' E₂')
      (O.rightFusion (tensorSector H H') (tensorDefect E₂ E₂')) p p' pT (tensorSpace H H')
      (O.vacuumTensorSpace Y₂ Y₂')
      (eN : (O.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂')).sector.space →L[ℂ] _)
      (O.vacuumTensorSpace X X') (O.vacuumTensorSpace Y₂ Y₂') eZ :=
    pairMapsSplit_presentationRight H H' hp heN heZ
  have key := IsInterchangeIso.map_tensor
    (exists_isInterchangeIso (O.leftFusion D K) (O.rightFusion H E₂)
      (exists_switchFusionSecond c).choose p).choose_spec
    (exists_isInterchangeIso (O.leftFusion D' K') (O.rightFusion H' E₂')
      (exists_switchFusionSecond c').choose p').choose_spec
    (exists_isInterchangeIso (O.leftFusion (tensorDefect D D') (tensorSector K K'))
      (O.rightFusion (tensorSector H H') (tensorDefect E₂ E₂'))
      (exists_switchFusionSecond c'').choose pT).choose_spec
    (fun h₁ h₂ => h₁.tensor hTH hTX h₂) (fun h₁ h₂ => h₁.tensor hTY hTY h₂)
    sV sW sX sN (pairMapsSplit_switchFusionSecond hm hV hW heL) v
  exact (SectorObj.space _ _).injective ((space_tensorMap _ _ _).trans key.symm)

end Operations

end FieldTheoryResults.ConformalNets

end

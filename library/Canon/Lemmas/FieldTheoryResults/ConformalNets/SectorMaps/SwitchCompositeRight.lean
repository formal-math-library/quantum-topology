/-
The switch and vertical composition in the second sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchComposite

/-!
# The switch past a composite on the right

A fusion of a sector with a vertical composite is split in three ways into three whiskers, with
the two intermediate splittings into a fusion and a whisker. The hexagons of the interchange
compare neighbours, so switching past a composite is switching past its factors in turn.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchFirst_hexagon_right`,
  `FieldTheoryResults.ConformalNets.Operations.switchMiddle_hexagon_right`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_hexagon_right`: the three comparisons.
* `FieldTheoryResults.ConformalNets.Operations.switchIso_vertical_right`: the switch past a composite.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C : FiniteNet}

section

variable {D D' : Defect A B} {E E₂ E₃ : Defect B C} {H : DefectSector D D'}
  {K : DefectSector E E₂} {K' : DefectSector E₂ E₃}
  {Z : DefectSector (op.comp D E) (op.comp D' E₃)}
  {Y : DefectSector (op.comp D E) (op.comp D' E₂)}
  {Y' : DefectSector (op.comp D E₂) (op.comp D' E₃)}
  {c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E₃) H.sector
    (op.vertical K K').sector Z.sector}
  {cY : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E₂) H.sector K.sector
    Y.sector}
  {cY' : HorizontalFusion (op.middle B) (op.fusion D E₂) (op.fusion D' E₃) H.sector K'.sector
    Y'.sector}
  {c₁ : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E₃)
    (op.vertical H (op.vacuum D')).sector (op.vertical K K').sector Z.sector}
  {c₂ : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E₃)
    (op.vertical (op.vacuum D) H).sector (op.vertical K K').sector Z.sector}

/-- **The first order and the dewhisker**: splitting off the lower whisker and then the upper
fusion is splitting off the left factor and then the composite. -/
theorem switchFirst_hexagon_right {u₀ : op.VacuumPresentation D' E}
    {u₁ : op.VacuumPresentation D' E₂}
    (hc₁ : IsHorizontalValue c c₁ (op.exists_isBottomUnit H).choose.inv
      (Iso.refl (⟨B, C, E, E₃, op.vertical K K'⟩ : SectorObj)).inv (ContinuousLinearMap.id ℂ _))
    {e₁} (he₁ : IsInterchangeIso cY (op.leftFusion D' K') c₁ u₁ e₁) {a}
    (ha : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerLeft D' K) (op.whiskerLeft D' K') a)
    {k : (⟨A, C, _, _, op.vertical Y (op.whiskerLeft D' K')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K))
        (op.whiskerLeft D' K')⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (hk : op.IsVerticalValue (switchFirst cY u₀).hom (SectorHom.id _) (SectorHom.toCLM k))
    {g : (⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.whiskerLeft D' (op.vertical K K'))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerLeft D' K) (op.whiskerLeft D' K'))⟩}
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (hg : op.IsVerticalValue (SectorHom.id _) (dewhiskerLeft K K' u₁).hom (SectorHom.toCLM g)) :
    e₁.hom ≫ k ≫ a.hom = (switchFirst c u₀).hom ≫ g := by
  have hbH := (op.exists_isBottomUnit H).choose_spec
  have htW := (op.exists_isTopUnit (op.vertical K K')).choose_spec
  have htD := (op.exists_isTopUnit (op.vacuum D')).choose_spec
  have htK := (op.exists_isTopUnit K).choose_spec
  obtain ⟨VD, hVD⟩ := htD.exists_unitary_hom
  obtain ⟨VH, hVH⟩ := hbH.exists_unitary_hom
  obtain ⟨VK, hVK⟩ := htK.exists_unitary_hom
  obtain ⟨kA, kA₁, kA₂, vA, UA, hUA⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨A, B, D', D', op.vacuum D'⟩ : SectorObj)) hbH.1 hbH.2.1 rfl rfl VH hVH
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kW, kW₁, kW₂, vW, UW, hUW⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨B, C, E₂, E₃, K'⟩ : SectorObj)) htK.1 htK.2.1 rfl rfl VK hVK
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kH, kH₁, kH₂, vH, UH, hUH⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨A, B, D, D', H⟩ : SectorObj)) _ rfl rfl htD.1 htD.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VD hVD
  obtain ⟨aH, haH⟩ := op.exists_isAssociatorIso H (op.vacuum D') (op.vacuum D')
  obtain ⟨aK, haK⟩ := op.exists_isAssociatorIso (op.vacuum E) K K'
  have eH : aH.hom ≫ kH.hom = kA.hom := haH.triangle htD hbH kH₁ kH₂ vH kA₁ kA₂ vA
  have eK : aK.hom ≫ (op.exists_isTopUnit (op.vertical K K')).choose.hom = kW.hom :=
    haK.comp_topUnit htK htW kW₁ kW₂ vW
  let bH := (op.exists_isBottomUnit H).choose
  obtain ⟨cA, hA, -⟩ := exists_fusion_congr c (kA ≪≫ bH) kW
    (boundary_trans kA bH kA₁ kA₂ hbH.1 hbH.2.1).1 (boundary_trans kA bH kA₁ kA₂ hbH.1 hbH.2.1).2
    kW₁ kW₂ ⟨UA.trans VH, fun v => (hVH _).trans (congrArg VH (hUA v))⟩ ⟨UW, hUW⟩
  obtain ⟨cA', hA', hA''⟩ := exists_fusion_congr c (kH ≪≫ bH)
    (op.exists_isTopUnit (op.vertical K K')).choose
    (boundary_trans kH bH kH₁ kH₂ hbH.1 hbH.2.1).1 (boundary_trans kH bH kH₁ kH₂ hbH.1 hbH.2.1).2
    htW.1 htW.2.1 ⟨UH.trans VH, fun v => (hVH _).trans (congrArg VH (hUH v))⟩
    htW.exists_unitary_hom
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_switchFusionFirst cY).choose
    (op.leftFusion D' K') cA u₁
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.rightFusion H E)
    (exists_dewhiskerLeftFusion D' K K').choose cA' u₀
  have na : ea = e₁ := hea.eq_of_value he₁ (f' := SectorHom.id _) (g' := SectorHom.id _)
    rfl htK.2.1 rfl (fV := kA.hom) (fW := kW.hom) (congrArg DefectHom.src kW₁ :) vA vW
    (exists_switchFusionFirst cY).choose_spec.1
    (isHorizontalValue_id (op.leftFusion D' K'))
    (isHorizontalValue_square hA hc₁ rfl (Category.comp_id _))
  have nb : eb = switchFirst c u₀ := heb.eq_of_value (exists_isInterchangeIso
      (op.rightFusion H E) (op.leftFusion D' (op.vertical K K'))
      (exists_switchFusionFirst c).choose u₀).choose_spec
    (f := SectorHom.id _) (g := SectorHom.id _) (g' := SectorHom.id _)
    htD.1 rfl rfl (fV := kH.hom) (fW := SectorHom.id _) rfl vH op.isVerticalValue_id
    (isHorizontalValue_id (op.rightFusion H E))
    (exists_dewhiskerLeftFusion D' K K').choose_spec.1
    (isHorizontalValue_square hA' (exists_switchFusionFirst c).choose_spec.2 rfl (Category.id_comp _))
  have h := IsInterchangeIso.hexagon (exists_isInterchangeIso _ _ _ u₀).choose_spec
    (exists_isInterchangeIso _ _ _ u₁).choose_spec hea heb haH haK ha hk₁ hk₂ hk hg₁ hg₂ hg
    (t := 𝟙 _) rfl rfl (isHorizontalValue_square hA hA''
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ bH.hom) eH)) eK)
  rw [na, nb, Category.id_comp] at h
  exact h

/-- **The two orders at the middle**: splitting off the lower whisker and then the switched upper
fusion is splitting off the upper whisker and then the lower fusion. -/
theorem switchMiddle_hexagon_right {u₁ : op.VacuumPresentation D' E₂}
    {v₁ : op.VacuumPresentation D E₂}
    (hc₁ : IsHorizontalValue c c₁ (op.exists_isBottomUnit H).choose.inv
      (Iso.refl (⟨B, C, E, E₃, op.vertical K K'⟩ : SectorObj)).inv (ContinuousLinearMap.id ℂ _))
    (hc₂ : IsHorizontalValue c c₂ (op.exists_isTopUnit H).choose.inv
      (Iso.refl (⟨B, C, E, E₃, op.vertical K K'⟩ : SectorObj)).inv (ContinuousLinearMap.id ℂ _))
    {e₁} (he₁ : IsInterchangeIso cY (op.leftFusion D' K') c₁ u₁ e₁)
    {e₂} (he₂ : IsInterchangeIso (op.leftFusion D K) cY' c₂ v₁ e₂) {a}
    (ha : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerRight H E₂) (op.whiskerLeft D' K') a)
    {k : (⟨A, C, _, _, op.vertical Y (op.whiskerLeft D' K')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E₂))
        (op.whiskerLeft D' K')⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (hk : op.IsVerticalValue (switchSecond cY v₁).hom (SectorHom.id _) (SectorHom.toCLM k))
    {g : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K) Y'⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerRight H E₂) (op.whiskerLeft D' K'))⟩}
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (hg : op.IsVerticalValue (SectorHom.id _) (switchFirst cY' u₁).hom (SectorHom.toCLM g)) :
    e₁.hom ≫ k ≫ a.hom = e₂.hom ≫ g := by
  have htH := (op.exists_isTopUnit H).choose_spec
  have hbH := (op.exists_isBottomUnit H).choose_spec
  have hbK := (op.exists_isBottomUnit K).choose_spec
  have htK := (op.exists_isTopUnit K').choose_spec
  obtain ⟨bW, hbW⟩ := op.exists_isBottomUnit (op.vertical (op.vacuum D) H)
  obtain ⟨VT, hVT⟩ := htH.exists_unitary_hom
  obtain ⟨VH, hVH⟩ := hbH.exists_unitary_hom
  obtain ⟨VB, hVB⟩ := hbK.exists_unitary_hom
  obtain ⟨VK, hVK⟩ := htK.exists_unitary_hom
  obtain ⟨VW, hVW⟩ := hbW.exists_unitary_hom
  obtain ⟨kA, kA₁, kA₂, vA, UA, hUA⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨B, C, E₂, E₃, K'⟩ : SectorObj)) hbK.1 hbK.2.1 rfl rfl VB hVB
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kK, kK₁, kK₂, vK, UK, hUK⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨B, C, E, E₂, K⟩ : SectorObj)) _ rfl rfl htK.1 htK.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VK hVK
  obtain ⟨kH, kH₁, kH₂, vH, UH, hUH⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨A, B, D, D, op.vacuum D⟩ : SectorObj)) _ rfl rfl hbH.1 hbH.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VH hVH
  obtain ⟨w, -, w₂, vw, hw⟩ := hbW.exists_value hbH _ htH.2.1
  rw [CategoryTheory.Functor.map_id] at vw
  obtain ⟨aH, haH⟩ := op.exists_isAssociatorIso (op.vacuum D) H (op.vacuum D')
  obtain ⟨aK, haK⟩ := op.exists_isAssociatorIso K (op.vacuum E₂) K'
  have eH : aH.hom ≫ kH.hom = bW.hom := haH.comp_bottomUnit hbH hbW kH₁ kH₂ vH
  have eK : aK.hom ≫ kK.hom = kA.hom := haK.triangle htK hbK kK₁ kK₂ vK kA₁ kA₂ vA
  let tH := (op.exists_isTopUnit H).choose
  let bH := (op.exists_isBottomUnit H).choose
  obtain ⟨cA, hA, -⟩ := exists_fusion_congr c (bW ≪≫ tH) kA
    (boundary_trans bW tH hbW.1 hbW.2.1 htH.1 htH.2.1).1
    (boundary_trans bW tH hbW.1 hbW.2.1 htH.1 htH.2.1).2 kA₁ kA₂
    ⟨VW.trans VT, fun v => (hVT _).trans (congrArg VT (hVW v))⟩ ⟨UA, hUA⟩
  obtain ⟨cA', hA', hA''⟩ := exists_fusion_congr c (kH ≪≫ tH) kK
    (boundary_trans kH tH kH₁ kH₂ htH.1 htH.2.1).1 (boundary_trans kH tH kH₁ kH₂ htH.1 htH.2.1).2
    kK₁ kK₂ ⟨UH.trans VT, fun v => (hVT _).trans (congrArg VT (hUH v))⟩ ⟨UK, hUK⟩
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_switchFusionSecond cY).choose
    (op.leftFusion D' K') cA u₁
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.leftFusion D K)
    (exists_switchFusionFirst cY').choose cA' v₁
  have hwH : SectorHom.comp w bH.hom = (bW ≪≫ tH).hom := by
    show (w : (⟨A, B, D, D', _⟩ : SectorObj) ⟶ _) ≫ bH.hom = bW.hom ≫ tH.hom
    rw [← hw, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hpA := boundary_trans bW tH hbW.1 hbW.2.1 htH.1 htH.2.1
  have hpA' := boundary_trans kH tH kH₁ kH₂ htH.1 htH.2.1
  have na : ea = e₁ := hea.eq_of_value he₁ (f' := SectorHom.id _) (g' := SectorHom.id _)
    rfl hbK.2.1 rfl (fV := w) (fW := kA.hom) (congrArg DefectHom.src kA₁ :) vw vA
    (exists_switchFusionSecond cY).choose_spec.1
    (isHorizontalValue_id (op.leftFusion D' K'))
    (isHorizontalValue_square hA hc₁ hwH (Category.comp_id _))
  have nb : eb = e₂ := heb.eq_of_value he₂ (f := SectorHom.id _) (g := SectorHom.id _)
    hbH.1 rfl htK.1 (fV := kH.hom) (fW := kK.hom) (congrArg DefectHom.src kK₁ :) vH vK
    (isHorizontalValue_id (op.leftFusion D K))
    (exists_switchFusionFirst cY').choose_spec.1
    (isHorizontalValue_square hA' hc₂ rfl (Category.comp_id _))
  have h := IsInterchangeIso.hexagon (exists_isInterchangeIso _ _ _ v₁).choose_spec
    (exists_isInterchangeIso _ _ _ u₁).choose_spec hea heb haH haK ha hk₁ hk₂ hk hg₁ hg₂ hg
    (t := 𝟙 _) rfl rfl (isHorizontalValue_square hA hA''
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tH.hom) eH)) eK)
  rw [na, nb, Category.id_comp] at h
  exact h

/-- **The second order and the dewhisker**: splitting off the left composite and then its two
factors is splitting off the upper whisker and then the switched lower fusion. -/
theorem switchSecond_hexagon_right {v₁ : op.VacuumPresentation D E₂}
    {v₂ : op.VacuumPresentation D E₃}
    (hc₂ : IsHorizontalValue c c₂ (op.exists_isTopUnit H).choose.inv
      (Iso.refl (⟨B, C, E, E₃, op.vertical K K'⟩ : SectorObj)).inv (ContinuousLinearMap.id ℂ _))
    {e₂} (he₂ : IsInterchangeIso (op.leftFusion D K) cY' c₂ v₁ e₂) {a}
    (ha : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerLeft D K') (op.whiskerRight H E₃) a)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.vertical K K'))
        (op.whiskerRight H E₃)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K'))
        (op.whiskerRight H E₃)⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (hk : op.IsVerticalValue (dewhiskerLeft K K' v₁).hom (SectorHom.id _) (SectorHom.toCLM k))
    {g : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K) Y'⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerLeft D K') (op.whiskerRight H E₃))⟩}
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (hg : op.IsVerticalValue (SectorHom.id _) (switchSecond cY' v₂).hom (SectorHom.toCLM g)) :
    (switchSecond c v₂).hom ≫ k ≫ a.hom = e₂.hom ≫ g := by
  have htD := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  have htH := (op.exists_isTopUnit H).choose_spec
  have hbK := (op.exists_isBottomUnit K').choose_spec
  have hbW := (op.exists_isBottomUnit (op.vertical K K')).choose_spec
  obtain ⟨VD, hVD⟩ := htD.exists_unitary_hom
  obtain ⟨VT, hVT⟩ := htH.exists_unitary_hom
  obtain ⟨VB, hVB⟩ := hbK.exists_unitary_hom
  obtain ⟨kA, kA₁, kA₂, vA, UA, hUA⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨A, B, D, D', H⟩ : SectorObj)) htD.1 htD.2.1 rfl rfl VD hVD
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kH, kH₁, kH₂, vH, UH, hUH⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨A, B, D, D, op.vacuum D⟩ : SectorObj)) _ rfl rfl htH.1 htH.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VT hVT
  obtain ⟨kK, kK₁, kK₂, vK, UK, hUK⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨B, C, E, E₂, K⟩ : SectorObj)) _ rfl rfl hbK.1 hbK.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VB hVB
  obtain ⟨aH, haH⟩ := op.exists_isAssociatorIso (op.vacuum D) (op.vacuum D) H
  obtain ⟨aK, haK⟩ := op.exists_isAssociatorIso K K' (op.vacuum E₃)
  have eH : aH.hom ≫ kH.hom = kA.hom :=
    haH.triangle htH htD.isBottomUnit_vacuum kH₁ kH₂ vH kA₁ kA₂ vA
  have eK : aK.hom ≫ kK.hom = (op.exists_isBottomUnit (op.vertical K K')).choose.hom :=
    haK.comp_bottomUnit hbK hbW kK₁ kK₂ vK
  let tH := (op.exists_isTopUnit H).choose
  have hpA := boundary_trans kA tH kA₁ kA₂ htH.1 htH.2.1
  have hpA' := boundary_trans kH tH kH₁ kH₂ htH.1 htH.2.1
  obtain ⟨cA, hA, -⟩ := exists_fusion_congr c (kA ≪≫ tH)
    (op.exists_isBottomUnit (op.vertical K K')).choose hpA.1 hpA.2 hbW.1 hbW.2.1
    ⟨UA.trans VT, fun v => (hVT _).trans (congrArg VT (hUA v))⟩ hbW.exists_unitary_hom
  obtain ⟨cA', hA', hA''⟩ := exists_fusion_congr c (kH ≪≫ tH) kK hpA'.1 hpA'.2 kK₁ kK₂
    ⟨UH.trans VT, fun v => (hVT _).trans (congrArg VT (hUH v))⟩ ⟨UK, hUK⟩
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_dewhiskerLeftFusion D K K').choose
    (op.rightFusion H E₃) cA v₂
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.leftFusion D K)
    (exists_switchFusionSecond cY').choose cA' v₁
  have na : ea = switchSecond c v₂ := hea.eq_of_value (exists_isInterchangeIso
      (op.leftFusion D (op.vertical K K')) (op.rightFusion H E₃)
      (exists_switchFusionSecond c).choose v₂).choose_spec
    (f' := SectorHom.id _) (g := SectorHom.id _) (g' := SectorHom.id _)
    rfl rfl rfl (fV := kA.hom) (fW := SectorHom.id _) rfl vA op.isVerticalValue_id
    (exists_dewhiskerLeftFusion D K K').choose_spec.1
    (isHorizontalValue_id (op.rightFusion H E₃))
    (isHorizontalValue_square hA (exists_switchFusionSecond c).choose_spec.2 rfl
      (Category.id_comp _))
  have nb : eb = e₂ := heb.eq_of_value he₂ (f := SectorHom.id _) (g := SectorHom.id _)
    htH.1 rfl hbK.1 (fV := kH.hom) (fW := kK.hom) (congrArg DefectHom.src kK₁ :) vH vK
    (isHorizontalValue_id (op.leftFusion D K))
    (exists_switchFusionSecond cY').choose_spec.1
    (isHorizontalValue_square hA' hc₂ rfl (Category.comp_id _))
  have h := IsInterchangeIso.hexagon (exists_isInterchangeIso _ _ _ v₁).choose_spec
    (exists_isInterchangeIso _ _ _ v₂).choose_spec hea heb haH haK ha hk₁ hk₂ hk hg₁ hg₂ hg
    (t := 𝟙 _) rfl rfl (isHorizontalValue_square hA hA''
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tH.hom) eH)) eK)
  rw [na, nb, Category.id_comp] at h
  exact h

end

/-- **Switching past a composite in the second sector** is switching past its factors in turn. -/
theorem switchIso_vertical_right {D D' : Defect A B} {E E₂ E₃ : Defect B C}
    {H : DefectSector D D'} {K : DefectSector E E₂} {K' : DefectSector E₂ E₃}
    (u₀ : op.VacuumPresentation D' E) (u₁ : op.VacuumPresentation D' E₂)
    (v₁ : op.VacuumPresentation D E₂) (v₂ : op.VacuumPresentation D E₃) {aA aB aC}
    (hA : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerLeft D' K) (op.whiskerLeft D' K') aA)
    (hB : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerRight H E₂) (op.whiskerLeft D' K') aB)
    (hC : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerLeft D K') (op.whiskerRight H E₃) aC)
    {kA : (⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.whiskerLeft D' (op.vertical K K'))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerLeft D' K) (op.whiskerLeft D' K'))⟩}
    (hA₁ : SectorObj.upperFunctor.map kA = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hA₂ : SectorObj.lowerFunctor.map kA = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (vA : op.IsVerticalValue (SectorHom.id _) (dewhiskerLeft K K' u₁).hom (SectorHom.toCLM kA))
    {kS : (⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K))
        (op.whiskerLeft D' K')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E₂))
        (op.whiskerLeft D' K')⟩}
    (hS₁ : SectorObj.upperFunctor.map kS = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hS₂ : SectorObj.lowerFunctor.map kS = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (vS : op.IsVerticalValue (switchIso H K u₀ v₁).hom (SectorHom.id _) (SectorHom.toCLM kS))
    {kM : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerRight H E₂) (op.whiskerLeft D' K'))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerLeft D K') (op.whiskerRight H E₃))⟩}
    (hM₁ : SectorObj.upperFunctor.map kM = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hM₂ : SectorObj.lowerFunctor.map kM = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (vM : op.IsVerticalValue (SectorHom.id _) (switchIso H K' u₁ v₂).hom (SectorHom.toCLM kM))
    {kC : (⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.vertical K K'))
        (op.whiskerRight H E₃)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K'))
        (op.whiskerRight H E₃)⟩}
    (hC₁ : SectorObj.upperFunctor.map kC = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hC₂ : SectorObj.lowerFunctor.map kC = 𝟙 (⟨A, C, op.comp D' E₃⟩ : DefectObj))
    (vC : op.IsVerticalValue (dewhiskerLeft K K' v₁).hom (SectorHom.id _) (SectorHom.toCLM kC)) :
    kA ≫ aA.inv ≫ kS ≫ aB.hom ≫ kM =
      (switchIso H (op.vertical K K') u₀ v₂).hom ≫ kC ≫ aC.hom := by
  let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E₃)
    H (op.vertical K K')).choose_spec.some
  let cY := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E₂)
    H K).choose_spec.some
  let cY' := (exists_horizontalFusion_over (op.middle B) (op.fusion D E₂) (op.fusion D' E₃)
    H K').choose_spec.some
  have htH := (op.exists_isTopUnit H).choose_spec
  have hbH := (op.exists_isBottomUnit H).choose_spec
  obtain ⟨c₁, -, hc₁⟩ := exists_fusion_congr c (op.exists_isBottomUnit H).choose
    (Iso.refl (⟨B, C, E, E₃, op.vertical K K'⟩ : SectorObj)) hbH.1 hbH.2.1 rfl rfl
    hbH.exists_unitary_hom (exists_unitary_refl _)
  obtain ⟨c₂, -, hc₂⟩ := exists_fusion_congr c (op.exists_isTopUnit H).choose
    (Iso.refl (⟨B, C, E, E₃, op.vertical K K'⟩ : SectorObj)) htH.1 htH.2.1 rfl rfl
    htH.exists_unitary_hom (exists_unitary_refl _)
  obtain ⟨e₁, he₁⟩ := exists_isInterchangeIso cY (op.leftFusion D' K') c₁ u₁
  obtain ⟨e₂, he₂⟩ := exists_isInterchangeIso (op.leftFusion D K) cY' c₂ v₁
  obtain ⟨f₁, f₁'⟩ := switchFirst_boundary cY u₀
  obtain ⟨s₁, s₁'⟩ := switchSecond_boundary cY v₁
  obtain ⟨f₂, f₂'⟩ := switchFirst_boundary cY' u₁
  obtain ⟨s₂, s₂'⟩ := switchSecond_boundary cY' v₂
  obtain ⟨kB, kB₁, kB₂, vkB⟩ := exists_verticalHom_id (op := op) (switchFirst cY u₀).hom
    (𝟙 (⟨A, C, _, _, op.whiskerLeft D' K'⟩ : SectorObj)) f₁ f₁' rfl rfl
  obtain ⟨kD, kD₁, kD₂, vkD⟩ := exists_verticalHom_id (op := op) (switchSecond cY v₁).hom
    (𝟙 (⟨A, C, _, _, op.whiskerLeft D' K'⟩ : SectorObj)) s₁ s₁' rfl rfl
  obtain ⟨gA, gA₁, gA₂, vgA⟩ := exists_verticalHom_id (op := op)
    (𝟙 (⟨A, C, _, _, op.whiskerLeft D K⟩ : SectorObj)) (switchFirst cY' u₁).hom rfl rfl f₂ f₂'
  obtain ⟨gB, gB₁, gB₂, vgB⟩ := exists_verticalHom_id (op := op)
    (𝟙 (⟨A, C, _, _, op.whiskerLeft D K⟩ : SectorObj)) (switchSecond cY' v₂).hom rfl rfl s₂ s₂'
  have hexA := switchFirst_hexagon_right hc₁ he₁ hA kB₁ kB₂ vkB hA₁ hA₂ vA
  have hexB := switchMiddle_hexagon_right hc₁ hc₂ he₁ he₂ hB kD₁ kD₂ vkD gA₁ gA₂ vgA
  have hexC := switchSecond_hexagon_right hc₂ he₂ hC hC₁ hC₂ vC gB₁ gB₂ vgB
  have upper : kB ≫ kS = kD := comp_verticalHom_eq
    (show (switchFirst cY u₀).hom ≫ (switchFirst cY u₀).inv ≫ (switchSecond cY v₁).hom =
      (switchSecond cY v₁).hom from Iso.hom_inv_id_assoc _ _) (Category.id_comp _) vkB vS vkD
    (by rw [CategoryTheory.Functor.map_comp, kB₁, hS₁, kD₁]; exact Category.id_comp _)
    (by rw [CategoryTheory.Functor.map_comp, kB₂, hS₂, kD₂]; exact Category.id_comp _)
  have mid : gA ≫ kM = gB := comp_verticalHom_eq (Category.id_comp _)
    (show (switchFirst cY' u₁).hom ≫ (switchFirst cY' u₁).inv ≫ (switchSecond cY' v₂).hom =
      (switchSecond cY' v₂).hom from Iso.hom_inv_id_assoc _ _) vgA vM vgB
    (by rw [CategoryTheory.Functor.map_comp, gA₁, hM₁, gB₁]; exact Category.id_comp _)
    (by rw [CategoryTheory.Functor.map_comp, gA₂, hM₂, gB₂]; exact Category.id_comp _)
  show _ = ((switchFirst c u₀).inv ≫ (switchSecond c v₂).hom) ≫ kC ≫ aC.hom
  rw [Category.assoc, Iso.eq_inv_comp, ← reassoc_of% hexA, Iso.hom_inv_id_assoc,
    reassoc_of% upper, reassoc_of% hexB, mid, hexC]

end Operations

end FieldTheoryResults.ConformalNets

end

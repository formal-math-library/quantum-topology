/-
Whiskers of unitors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.UnitLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch

/-!
# Whiskers and unitors

A whiskered unitor is the isomorphism of a whiskered vertical composite with the composite of the
whiskers, followed by the expansion of the whiskered vacuum sector and the unitor of the whisker.
The switch of a sector with a vacuum sector exchanges the two unitors of the whisker.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_comp_topUnit`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_comp_bottomUnit`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_comp_topUnit`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_comp_bottomUnit`: whiskered unitors.
* `FieldTheoryResults.ConformalNets.Operations.switchIso_vacuum_right`,
  `FieldTheoryResults.ConformalNets.Operations.switchIso_vacuum_left`: the switch with a vacuum sector.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C : FiniteNet}

/-- An upper unitor of a vacuum sector is a lower unitor. -/
theorem IsTopUnit.isBottomUnit_vacuum {D : Defect A B} {t}
    (h : op.IsTopUnit (op.vacuum D) t) : op.IsBottomUnit (op.vacuum D) t :=
  (h.eq_bottomUnit (op.exists_isBottomUnit (op.vacuum D)).choose_spec).symm ▸
    (op.exists_isBottomUnit (op.vacuum D)).choose_spec

/-- A lower unitor of a vacuum sector is an upper unitor. -/
theorem IsBottomUnit.isTopUnit_vacuum {D : Defect A B} {b}
    (h : op.IsBottomUnit (op.vacuum D) b) : op.IsTopUnit (op.vacuum D) b :=
  ((op.exists_isTopUnit (op.vacuum D)).choose_spec.eq_bottomUnit h) ▸
    (op.exists_isTopUnit (op.vacuum D)).choose_spec

/-- **A whiskered upper unitor.** -/
theorem dewhiskerRight_comp_topUnit {D D₂ : Defect A B} {H : DefectSector D D₂} {E : Defect B C}
    (c₀ : op.VacuumPresentation D E) {tH t} (htH : op.IsTopUnit H tH)
    (ht : op.IsTopUnit (op.whiskerRight H E) t)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.vacuum D) E)
        (op.whiskerRight H E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vacuum (op.comp D E)) (op.whiskerRight H E)⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D₂ E⟩ : DefectObj))
    (hk : op.IsVerticalValue (expansionRight c₀).hom (SectorHom.id _) (SectorHom.toCLM k))
    {l : (⟨A, C, _, _, op.whiskerRight (op.vertical (op.vacuum D) H) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerRight H E⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp D₂ E⟩ : DefectObj))
    (hl : IsHorizontalValue (op.rightFusion (op.vertical (op.vacuum D) H) E) (op.rightFusion H E)
      tH.hom (SectorHom.id _) (SectorHom.toCLM l)) :
    (dewhiskerRight (op.vacuum D) H c₀).hom ≫ k ≫ t.hom = l := by
  obtain ⟨h₁, -⟩ := (exists_dewhiskerRightFusion (op.vacuum D) H E).choose_spec
  obtain ⟨-, e₂, e₃⟩ :=
    (exists_fusionComparison (op.rightFusion (op.vacuum D) E) c₀).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.comp_topUnit htH
    (op.exists_isTopUnit (op.vacuum E)).choose_spec ht e₂ e₃ hk₁ hk₂ hk hl₁ hl₂ ?_
  have h := isHorizontalValue_comp h₁ hl
  rw [show (SectorHom.id _).comp tH.hom = tH.hom from Category.id_comp tH.hom,
    show SectorHom.comp (op.exists_isTopUnit (op.vacuum E)).choose.hom (SectorHom.id _) =
      (op.exists_isTopUnit (op.vacuum E)).choose.hom from
        Category.comp_id (op.exists_isTopUnit (op.vacuum E)).choose.hom] at h
  exact h

/-- **A whiskered lower unitor.** -/
theorem dewhiskerRight_comp_bottomUnit {D D₂ : Defect A B} {H : DefectSector D D₂}
    {E : Defect B C} (c₀ : op.VacuumPresentation D₂ E) {bH b} (hbH : op.IsBottomUnit H bH)
    (hb : op.IsBottomUnit (op.whiskerRight H E) b)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.whiskerRight (op.vacuum D₂) E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.vacuum (op.comp D₂ E))⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D₂ E⟩ : DefectObj))
    (hk : op.IsVerticalValue (SectorHom.id _) (expansionRight c₀).hom (SectorHom.toCLM k))
    {l : (⟨A, C, _, _, op.whiskerRight (op.vertical H (op.vacuum D₂)) E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerRight H E⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp D₂ E⟩ : DefectObj))
    (hl : IsHorizontalValue (op.rightFusion (op.vertical H (op.vacuum D₂)) E) (op.rightFusion H E)
      bH.hom (SectorHom.id _) (SectorHom.toCLM l)) :
    (dewhiskerRight H (op.vacuum D₂) c₀).hom ≫ k ≫ b.hom = l := by
  obtain ⟨h₁, -⟩ := (exists_dewhiskerRightFusion H (op.vacuum D₂) E).choose_spec
  obtain ⟨e₁, -, e₃⟩ :=
    (exists_fusionComparison (op.rightFusion (op.vacuum D₂) E) c₀).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.comp_bottomUnit hbH
    (op.exists_isTopUnit (op.vacuum E)).choose_spec.isBottomUnit_vacuum hb e₁ e₃ hk₁ hk₂ hk
    hl₁ hl₂ ?_
  have h := isHorizontalValue_comp h₁ hl
  rw [show (SectorHom.id _).comp bH.hom = bH.hom from Category.id_comp bH.hom,
    show SectorHom.comp (op.exists_isTopUnit (op.vacuum E)).choose.hom (SectorHom.id _) =
      (op.exists_isTopUnit (op.vacuum E)).choose.hom from
        Category.comp_id (op.exists_isTopUnit (op.vacuum E)).choose.hom] at h
  exact h

/-- **An upper unitor whiskered on the left.** -/
theorem dewhiskerLeft_comp_topUnit {D : Defect A B} {E E₂ : Defect B C} {K : DefectSector E E₂}
    (c₀ : op.VacuumPresentation D E) {tK t} (htK : op.IsTopUnit K tK)
    (ht : op.IsTopUnit (op.whiskerLeft D K) t)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.vacuum E))
        (op.whiskerLeft D K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vacuum (op.comp D E)) (op.whiskerLeft D K)⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D E₂⟩ : DefectObj))
    (hk : op.IsVerticalValue (expansionLeft c₀).hom (SectorHom.id _) (SectorHom.toCLM k))
    {l : (⟨A, C, _, _, op.whiskerLeft D (op.vertical (op.vacuum E) K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerLeft D K⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp D E₂⟩ : DefectObj))
    (hl : IsHorizontalValue (op.leftFusion D (op.vertical (op.vacuum E) K)) (op.leftFusion D K)
      (SectorHom.id _) tK.hom (SectorHom.toCLM l)) :
    (dewhiskerLeft (op.vacuum E) K c₀).hom ≫ k ≫ t.hom = l := by
  obtain ⟨h₁, -⟩ := (exists_dewhiskerLeftFusion D (op.vacuum E) K).choose_spec
  obtain ⟨-, e₂, e₃⟩ :=
    (exists_fusionComparison (op.leftFusion D (op.vacuum E)) c₀).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.comp_topUnit
    (op.exists_isTopUnit (op.vacuum D)).choose_spec htK ht e₂ e₃ hk₁ hk₂ hk hl₁ hl₂ ?_
  have h := isHorizontalValue_comp h₁ hl
  rw [show (SectorHom.id _).comp tK.hom = tK.hom from Category.id_comp tK.hom,
    show SectorHom.comp (op.exists_isTopUnit (op.vacuum D)).choose.hom (SectorHom.id _) =
      (op.exists_isTopUnit (op.vacuum D)).choose.hom from
        Category.comp_id (op.exists_isTopUnit (op.vacuum D)).choose.hom] at h
  exact h

/-- **A lower unitor whiskered on the left.** -/
theorem dewhiskerLeft_comp_bottomUnit {D : Defect A B} {E E₂ : Defect B C}
    {K : DefectSector E E₂} (c₀ : op.VacuumPresentation D E₂) {bK b}
    (hbK : op.IsBottomUnit K bK) (hb : op.IsBottomUnit (op.whiskerLeft D K) b)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.whiskerLeft D (op.vacuum E₂))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.vacuum (op.comp D E₂))⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D E₂⟩ : DefectObj))
    (hk : op.IsVerticalValue (SectorHom.id _) (expansionLeft c₀).hom (SectorHom.toCLM k))
    {l : (⟨A, C, _, _, op.whiskerLeft D (op.vertical K (op.vacuum E₂))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerLeft D K⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp D E₂⟩ : DefectObj))
    (hl : IsHorizontalValue (op.leftFusion D (op.vertical K (op.vacuum E₂))) (op.leftFusion D K)
      (SectorHom.id _) bK.hom (SectorHom.toCLM l)) :
    (dewhiskerLeft K (op.vacuum E₂) c₀).hom ≫ k ≫ b.hom = l := by
  obtain ⟨h₁, -⟩ := (exists_dewhiskerLeftFusion D K (op.vacuum E₂)).choose_spec
  obtain ⟨e₁, -, e₃⟩ :=
    (exists_fusionComparison (op.leftFusion D (op.vacuum E₂)) c₀).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.comp_bottomUnit
    (op.exists_isTopUnit (op.vacuum D)).choose_spec.isBottomUnit_vacuum hbK hb e₁ e₃ hk₁ hk₂ hk
    hl₁ hl₂ ?_
  have h := isHorizontalValue_comp h₁ hl
  rw [show (SectorHom.id _).comp bK.hom = bK.hom from Category.id_comp bK.hom,
    show SectorHom.comp (op.exists_isTopUnit (op.vacuum D)).choose.hom (SectorHom.id _) =
      (op.exists_isTopUnit (op.vacuum D)).choose.hom from
        Category.comp_id (op.exists_isTopUnit (op.vacuum D)).choose.hom] at h
  exact h

/-- **The switch with a vacuum sector on the right** exchanges the two unitors. -/
theorem switchIso_vacuum_right {D D' : Defect A B} {H : DefectSector D D'} {E : Defect B C}
    (c₀ : op.VacuumPresentation D' E) (c₁ : op.VacuumPresentation D E) {t b}
    (ht : op.IsTopUnit (op.whiskerRight H E) t) (hb : op.IsBottomUnit (op.whiskerRight H E) b)
    {kL : (⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.vacuum E))
        (op.whiskerRight H E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vacuum (op.comp D E)) (op.whiskerRight H E)⟩}
    (hL₁ : SectorObj.upperFunctor.map kL = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hL₂ : SectorObj.lowerFunctor.map kL = 𝟙 (⟨A, C, op.comp D' E⟩ : DefectObj))
    (hL : op.IsVerticalValue (expansionLeft c₁).hom (SectorHom.id _) (SectorHom.toCLM kL))
    {kR : (⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.whiskerLeft D' (op.vacuum E))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.vacuum (op.comp D' E))⟩}
    (hR₁ : SectorObj.upperFunctor.map kR = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hR₂ : SectorObj.lowerFunctor.map kR = 𝟙 (⟨A, C, op.comp D' E⟩ : DefectObj))
    (hR : op.IsVerticalValue (SectorHom.id _) (expansionLeft c₀).hom (SectorHom.toCLM kR)) :
    (switchIso H (op.vacuum E) c₀ c₁).hom ≫ kL ≫ t.hom = kR ≫ b.hom := by
  let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E)
    H (op.vacuum E)).choose_spec.some
  obtain ⟨h₁, -⟩ := (exists_switchFusionFirst c).choose_spec
  obtain ⟨h₂, -⟩ := (exists_switchFusionSecond c).choose_spec
  obtain ⟨e₁, -, e₃⟩ :=
    (exists_fusionComparison (op.leftFusion D' (op.vacuum E)) c₀).choose_spec
  obtain ⟨-, f₂, f₃⟩ :=
    (exists_fusionComparison (op.leftFusion D (op.vacuum E)) c₁).choose_spec
  obtain ⟨e, u, v, w⟩ := exists_fusionComparison c (op.rightFusion H E)
  have hbH := (op.exists_isBottomUnit H).choose_spec
  have htH := (op.exists_isTopUnit H).choose_spec
  have hid : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp u (SectorHom.id Y) = u :=
    Category.comp_id
  have first : (switchFirst c c₀).hom ≫ kR ≫ b.hom = e.hom := by
    refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.comp_bottomUnit hbH
      (op.exists_isTopUnit (op.vacuum E)).choose_spec.isBottomUnit_vacuum hb e₁ e₃ hR₁ hR₂ hR
      u v ?_
    have h := isHorizontalValue_comp h₁ w
    rw [hid, hid] at h
    exact h
  have second : (switchSecond c c₁).hom ≫ kL ≫ t.hom = e.hom := by
    refine (exists_isInterchangeIso _ _ _ c₁).choose_spec.comp_topUnit htH
      (op.exists_isBottomUnit (op.vacuum E)).choose_spec.isTopUnit_vacuum ht f₂ f₃ hL₁ hL₂ hL
      u v ?_
    have h := isHorizontalValue_comp h₂ w
    rw [hid, hid] at h
    exact h
  show ((switchFirst c c₀).inv ≫ (switchSecond c c₁).hom) ≫ _ = _
  rw [Category.assoc, Iso.inv_comp_eq]
  exact second.trans first.symm

/-- **The switch with a vacuum sector on the left** exchanges the two unitors. -/
theorem switchIso_vacuum_left {D : Defect A B} {E E' : Defect B C} {K : DefectSector E E'}
    (c₀ : op.VacuumPresentation D E) (c₁ : op.VacuumPresentation D E') {t b}
    (ht : op.IsTopUnit (op.whiskerLeft D K) t) (hb : op.IsBottomUnit (op.whiskerLeft D K) b)
    {kB : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.whiskerRight (op.vacuum D) E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.vacuum (op.comp D E'))⟩}
    (hB₁ : SectorObj.upperFunctor.map kB = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hB₂ : SectorObj.lowerFunctor.map kB = 𝟙 (⟨A, C, op.comp D E'⟩ : DefectObj))
    (hB : op.IsVerticalValue (SectorHom.id _) (expansionRight c₁).hom (SectorHom.toCLM kB))
    {kT : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.vacuum D) E)
        (op.whiskerLeft D K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vacuum (op.comp D E)) (op.whiskerLeft D K)⟩}
    (hT₁ : SectorObj.upperFunctor.map kT = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hT₂ : SectorObj.lowerFunctor.map kT = 𝟙 (⟨A, C, op.comp D E'⟩ : DefectObj))
    (hT : op.IsVerticalValue (expansionRight c₀).hom (SectorHom.id _) (SectorHom.toCLM kT)) :
    (switchIso (op.vacuum D) K c₀ c₁).hom ≫ kB ≫ b.hom = kT ≫ t.hom := by
  let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D E')
    (op.vacuum D) K).choose_spec.some
  obtain ⟨h₁, -⟩ := (exists_switchFusionFirst c).choose_spec
  obtain ⟨h₂, -⟩ := (exists_switchFusionSecond c).choose_spec
  obtain ⟨-, e₂, e₃⟩ :=
    (exists_fusionComparison (op.rightFusion (op.vacuum D) E) c₀).choose_spec
  obtain ⟨f₁, -, f₃⟩ :=
    (exists_fusionComparison (op.rightFusion (op.vacuum D) E') c₁).choose_spec
  obtain ⟨e, u, v, w⟩ := exists_fusionComparison c (op.leftFusion D K)
  have hbK := (op.exists_isBottomUnit K).choose_spec
  have htK := (op.exists_isTopUnit K).choose_spec
  have hid : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp u (SectorHom.id Y) = u :=
    Category.comp_id
  have first : (switchFirst c c₀).hom ≫ kT ≫ t.hom = e.hom := by
    refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.comp_topUnit
      (op.exists_isBottomUnit (op.vacuum D)).choose_spec.isTopUnit_vacuum htK ht e₂ e₃ hT₁ hT₂ hT
      u v ?_
    have h := isHorizontalValue_comp h₁ w
    rw [hid, hid] at h
    exact h
  have second : (switchSecond c c₁).hom ≫ kB ≫ b.hom = e.hom := by
    refine (exists_isInterchangeIso _ _ _ c₁).choose_spec.comp_bottomUnit
      (op.exists_isTopUnit (op.vacuum D)).choose_spec.isBottomUnit_vacuum hbK hb f₁ f₃ hB₁ hB₂ hB
      u v ?_
    have h := isHorizontalValue_comp h₂ w
    rw [hid, hid] at h
    exact h
  show ((switchFirst c c₀).inv ≫ (switchSecond c c₁).hom) ≫ _ = _
  rw [Category.assoc, Iso.inv_comp_eq]
  exact second.trans first.symm

end Operations

end FieldTheoryResults.ConformalNets

end

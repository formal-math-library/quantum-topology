/-
Whiskers of three vertically composable sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.HexagonIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerCoherence

/-!
# Whiskers and associators of vertical composition

The isomorphism of a whiskered vertical composite with the composite of the whiskers respects the
associator: this is the hexagon of the interchange for a column of three vacuum sectors, whose
associator is absorbed by the two unitors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_associator`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_associator`: compatibility with associators.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C : FiniteNet}

/-- The unitors of the composite of two vacuum sectors are the unitor of the vacuum sector fused
with the identity, and they differ by the associator. -/
theorem exists_vacuumColumn (op : Operations) {A B : FiniteNet} (D : Defect A B) {t}
    (ht : op.IsTopUnit (op.vacuum D) t) :
    ∃ b s a, op.IsBottomUnit (op.vertical (op.vacuum D) (op.vacuum D)) b ∧
      op.IsTopUnit (op.vertical (op.vacuum D) (op.vacuum D)) s ∧
      op.IsAssociatorIso (op.vacuum D) (op.vacuum D) (op.vacuum D) a ∧
      op.IsVerticalValue t.hom (SectorHom.id _) (SectorHom.toCLM b.hom) ∧
      op.IsVerticalValue (SectorHom.id _) t.hom (SectorHom.toCLM s.hom) ∧
      a.hom ≫ s.hom = b.hom := by
  have hb' : op.IsBottomUnit (op.vacuum D) t := ht.isBottomUnit_vacuum
  obtain ⟨b, hb⟩ := op.exists_isBottomUnit (op.vertical (op.vacuum D) (op.vacuum D))
  obtain ⟨s, hs⟩ := op.exists_isTopUnit (op.vertical (op.vacuum D) (op.vacuum D))
  obtain ⟨a, ha⟩ := op.exists_isAssociatorIso (op.vacuum D) (op.vacuum D) (op.vacuum D)
  obtain ⟨k, -, -, hk, hk'⟩ := hb.exists_value hb' t.hom ht.2.1
  obtain ⟨l, -, -, hl, hl'⟩ := hs.exists_value ht t.hom ht.1
  rw [Iso.hom_inv_id, Category.comp_id] at hk' hl'
  rw [CategoryTheory.Functor.map_id, ← hk'] at hk
  rw [CategoryTheory.Functor.map_id, ← hl'] at hl
  exact ⟨b, s, a, hb, hs, ha, hk, hl, ha.comp_bottomUnit hb' hb hs.1 hs.2.1 hl⟩

/-- An interchange next to a column of three vacuum sectors, the upper two fused first, is a
dewhisker. -/
theorem exists_dewhiskerUpperColumn {D D₂ D₃ D₄ : Defect A B} (H : DefectSector D D₂)
    (H' : DefectSector D₂ D₃) (H'' : DefectSector D₃ D₄) {E : Defect B C}
    (c₃ : op.VacuumPresentation D₃ E) {b}
    (hb : op.IsBottomUnit (op.vertical (op.vacuum E) (op.vacuum E)) b)
    (vb : op.IsVerticalValue (op.exists_isTopUnit (op.vacuum E)).choose.hom (SectorHom.id _)
      (SectorHom.toCLM b.hom)) :
    ∃ cY : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₄ E)
        (op.vertical (op.vertical H H') H'').sector
        (op.vertical (op.vertical (op.vacuum E) (op.vacuum E)) (op.vacuum E)).sector
        (op.whiskerRight (op.vertical (op.vertical H H') H'') E).sector,
      IsHorizontalValue cY (exists_dewhiskerRightFusion (op.vertical H H') H'' E).choose
          (SectorHom.id _) b.hom (ContinuousLinearMap.id ℂ _) ∧
        ∀ ea, IsInterchangeIso (exists_dewhiskerRightFusion H H' E).choose
          (op.rightFusion H'' E) cY c₃ ea →
            ea.hom = (dewhiskerRight (op.vertical H H') H'' c₃).hom := by
  have ht := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  let t := (op.exists_isTopUnit (op.vacuum E)).choose
  obtain ⟨W, hW⟩ := hb.exists_unitary
  obtain ⟨cY, -, p'⟩ := exists_fusion_congrSecond
    (exists_dewhiskerRightFusion (op.vertical H H') H'' E).choose b.symm
    (map_inv_boundary _ hb.1 hb.2.1).1 (map_inv_boundary _ hb.1 hb.2.1).2 W hW
  refine ⟨cY, p', fun ea hea => ?_⟩
  exact congrArg Iso.hom <| hea.eq_of_value (exists_isInterchangeIso
      (op.rightFusion (op.vertical H H') E) (op.rightFusion H'' E)
      (exists_dewhiskerRightFusion (op.vertical H H') H'' E).choose c₃).choose_spec
    (f := SectorHom.id _) (f' := SectorHom.id _) (g := t.hom) (g' := SectorHom.id _)
    rfl ht.2.1 rfl (fV := SectorHom.id _) (fW := b.hom) (congrArg DefectHom.src hb.1 :)
    op.isVerticalValue_id vb (exists_dewhiskerRightFusion H H' E).choose_spec.1
    (isHorizontalValue_id (op.rightFusion H'' E)) p'

/-- An interchange next to a column of three vacuum sectors, the lower two fused first, is a
dewhisker. -/
theorem exists_dewhiskerLowerColumn {D D₂ D₃ D₄ : Defect A B} (H : DefectSector D D₂)
    (H' : DefectSector D₂ D₃) (H'' : DefectSector D₃ D₄) {E : Defect B C}
    (c₂ : op.VacuumPresentation D₂ E) {s}
    (hs : op.IsTopUnit (op.vertical (op.vacuum E) (op.vacuum E)) s)
    (vs : op.IsVerticalValue (SectorHom.id _) (op.exists_isTopUnit (op.vacuum E)).choose.hom
      (SectorHom.toCLM s.hom)) :
    ∃ cY : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₄ E)
        (op.vertical H (op.vertical H' H'')).sector
        (op.vertical (op.vacuum E) (op.vertical (op.vacuum E) (op.vacuum E))).sector
        (op.whiskerRight (op.vertical H (op.vertical H' H'')) E).sector,
      IsHorizontalValue (exists_dewhiskerRightFusion H (op.vertical H' H'') E).choose cY
          (SectorHom.id _) s.inv (ContinuousLinearMap.id ℂ _) ∧
        ∀ eb, IsInterchangeIso (op.rightFusion H E)
          (exists_dewhiskerRightFusion H' H'' E).choose cY c₂ eb →
            eb.hom = (dewhiskerRight H (op.vertical H' H'') c₂).hom := by
  have ht := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  let t := (op.exists_isTopUnit (op.vacuum E)).choose
  obtain ⟨W', hW'⟩ := hs.exists_unitary
  obtain ⟨cY', q, q'⟩ := exists_fusion_congrSecond
    (exists_dewhiskerRightFusion H (op.vertical H' H'') E).choose s.symm
    (map_inv_boundary _ hs.1 hs.2.1).1 (map_inv_boundary _ hs.1 hs.2.1).2 W' hW'
  refine ⟨cY', q, fun eb heb => ?_⟩
  exact congrArg Iso.hom <| heb.eq_of_value (exists_isInterchangeIso
      (op.rightFusion H E) (op.rightFusion (op.vertical H' H'') E)
      (exists_dewhiskerRightFusion H (op.vertical H' H'') E).choose c₂).choose_spec
    (f := SectorHom.id _) (f' := SectorHom.id _) (g := SectorHom.id _) (g' := t.hom)
    rfl rfl ht.1 (fV := SectorHom.id _) (fW := s.hom) (congrArg DefectHom.src hs.1 :)
    op.isVerticalValue_id vs (isHorizontalValue_id (op.rightFusion H E))
    (exists_dewhiskerRightFusion H' H'' E).choose_spec.1 q'

/-- **Dewhiskering on the right respects associators.** -/
theorem dewhiskerRight_associator {D D₂ D₃ D₄ : Defect A B} {H : DefectSector D D₂}
    {H' : DefectSector D₂ D₃} {H'' : DefectSector D₃ D₄} {E : Defect B C}
    (c₂ : op.VacuumPresentation D₂ E) (c₃ : op.VacuumPresentation D₃ E) {a a'}
    (ha : op.IsAssociatorIso H H' H'' a)
    (ha' : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerRight H' E)
      (op.whiskerRight H'' E) a')
    {l : (⟨A, C, _, _, op.whiskerRight (op.vertical (op.vertical H H') H'') E⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerRight (op.vertical H (op.vertical H' H'')) E⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp D₄ E⟩ : DefectObj))
    (hl : IsHorizontalValue (op.rightFusion (op.vertical (op.vertical H H') H'') E)
      (op.rightFusion (op.vertical H (op.vertical H' H'')) E) a.hom (SectorHom.id _)
      (SectorHom.toCLM l))
    {k₁ : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.vertical H H') E)
        (op.whiskerRight H'' E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E))
        (op.whiskerRight H'' E)⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, C, op.comp D₄ E⟩ : DefectObj))
    (hk₁ : op.IsVerticalValue (dewhiskerRight H H' c₂).hom (SectorHom.id _) (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.whiskerRight (op.vertical H' H'') E)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerRight H' E) (op.whiskerRight H'' E))⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, C, op.comp D₄ E⟩ : DefectObj))
    (hk₂ : op.IsVerticalValue (SectorHom.id _) (dewhiskerRight H' H'' c₃).hom
      (SectorHom.toCLM k₂)) :
    l ≫ (dewhiskerRight H (op.vertical H' H'') c₂).hom ≫ k₂ =
      (dewhiskerRight (op.vertical H H') H'' c₃).hom ≫ k₁ ≫ a'.hom := by
  have ht := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  let t := (op.exists_isTopUnit (op.vacuum E)).choose
  obtain ⟨b, s, aK, hb, hs, haK, vb, vs, hbs⟩ := exists_vacuumColumn op E ht
  obtain ⟨d₁, -⟩ := (exists_dewhiskerRightFusion (op.vertical H H') H'' E).choose_spec
  obtain ⟨-, d₂'⟩ := (exists_dewhiskerRightFusion H (op.vertical H' H'') E).choose_spec
  obtain ⟨cY, p', na⟩ := exists_dewhiskerUpperColumn H H' H'' c₃ hb vb
  obtain ⟨cY', q, nb⟩ := exists_dewhiskerLowerColumn H H' H'' c₂ hs vs
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_dewhiskerRightFusion H H' E).choose
    (op.rightFusion H'' E) cY c₃
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.rightFusion H E)
    (exists_dewhiskerRightFusion H' H'' E).choose cY' c₂
  have hb₀ : SectorHom.src b.hom = NetIso.id B.net := (congrArg DefectHom.src hb.1 :)
  have ht₀ : SectorHom.src t.hom = NetIso.id B.net := (congrArg DefectHom.src ht.1 :)
  have ht₀' : SectorHom.src t.inv = NetIso.id B.net :=
    (congrArg DefectHom.src (map_inv_boundary t ht.1 ht.2.1).1 :)
  have ha₀ : SectorHom.tgt a.hom = NetIso.id B.net := (congrArg DefectHom.tgt ha.1 :)
  -- the value of the associator on the two fusions
  have v₁ := isHorizontalValue_comp (f := SectorHom.id _) (g := b.hom) p' d₁
  have h₂ : ((NetIso.id B.net).comp (NetIso.id B.net)) =
      (SectorHom.src b.hom).comp (SectorHom.src t.hom) := by rw [hb₀, ht₀]
  have v₂ := isHorizontalValue_comp (f := (SectorHom.id _).comp (SectorHom.id _))
    (g := SectorHom.comp b.hom t.hom) v₁ hl
  have h₃ : ((NetIso.id B.net).comp (NetIso.id B.net)).comp (SectorHom.tgt a.hom) =
      ((SectorHom.src b.hom).comp (SectorHom.src t.hom)).comp (NetIso.id B.net) := by
    rw [← h₂, ha₀]
  have v₃ := isHorizontalValue_comp
    (f := ((SectorHom.id _).comp (SectorHom.id _)).comp a.hom)
    (g := (SectorHom.comp b.hom t.hom).comp (SectorHom.id _)) v₂ d₂'
  have h₄ : (((NetIso.id B.net).comp (NetIso.id B.net)).comp (SectorHom.tgt a.hom)).comp
      (NetIso.id B.net) = (((SectorHom.src b.hom).comp (SectorHom.src t.hom)).comp
        (NetIso.id B.net)).comp (SectorHom.src t.inv) := by
    rw [h₃, ht₀']
  have v := isHorizontalValue_comp
    (f := (((SectorHom.id _).comp (SectorHom.id _)).comp a.hom).comp (SectorHom.id _))
    (g := ((SectorHom.comp b.hom t.hom).comp (SectorHom.id _)).comp t.inv) v₃ q
  have e : SectorHom.comp (SectorHom.comp (SectorHom.comp (SectorHom.comp b.hom t.hom)
      (SectorHom.id _)) t.inv) s.inv = aK.hom := by
    show (((b.hom ≫ t.hom) ≫ 𝟙 _) ≫ t.inv) ≫ s.inv = aK.hom
    rw [Category.comp_id, Category.assoc b.hom, Iso.hom_inv_id, Category.comp_id,
      Iso.comp_inv_eq]
    exact hbs.symm
  have e' : SectorHom.comp (SectorHom.comp (SectorHom.comp (SectorHom.comp (SectorHom.id _)
      (SectorHom.id _)) a.hom) (SectorHom.id _)) (SectorHom.id _) = a.hom := by
    show (((𝟙 _ ≫ 𝟙 _) ≫ a.hom) ≫ 𝟙 _) ≫ 𝟙 _ = a.hom
    rw [Category.comp_id, Category.comp_id, Category.comp_id, Category.id_comp]
  rw [e, e'] at v
  have h := IsInterchangeIso.hexagon
    (exists_isInterchangeIso _ _ _ c₂).choose_spec
    (exists_isInterchangeIso _ _ _ c₃).choose_spec hea heb ha haK ha'
    hk₁u hk₁l hk₁ hk₂u hk₂l hk₂ hl₁ hl₂ v
  rw [na ea hea, nb eb heb] at h
  exact h.symm

/-- An interchange next to a column of three vacuum sectors on the left, the upper two fused
first, is a dewhisker. -/
theorem exists_dewhiskerUpperColumnLeft {D : Defect A B} {E E₂ E₃ E₄ : Defect B C}
    (K : DefectSector E E₂) (K' : DefectSector E₂ E₃) (K'' : DefectSector E₃ E₄)
    (c₃ : op.VacuumPresentation D E₃) {b}
    (hb : op.IsBottomUnit (op.vertical (op.vacuum D) (op.vacuum D)) b)
    (vb : op.IsVerticalValue (op.exists_isTopUnit (op.vacuum D)).choose.hom (SectorHom.id _)
      (SectorHom.toCLM b.hom)) :
    ∃ cY : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D E₄)
        (op.vertical (op.vertical (op.vacuum D) (op.vacuum D)) (op.vacuum D)).sector
        (op.vertical (op.vertical K K') K'').sector
        (op.whiskerLeft D (op.vertical (op.vertical K K') K'')).sector,
      IsHorizontalValue cY (exists_dewhiskerLeftFusion D (op.vertical K K') K'').choose
          b.hom (SectorHom.id _) (ContinuousLinearMap.id ℂ _) ∧
        ∀ ea, IsInterchangeIso (exists_dewhiskerLeftFusion D K K').choose
          (op.leftFusion D K'') cY c₃ ea →
            ea.hom = (dewhiskerLeft (op.vertical K K') K'' c₃).hom := by
  have ht := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  let t := (op.exists_isTopUnit (op.vacuum D)).choose
  obtain ⟨W, hW⟩ := hb.exists_unitary
  obtain ⟨cY, -, p'⟩ := exists_fusion_congrFirst
    (exists_dewhiskerLeftFusion D (op.vertical K K') K'').choose b.symm
    (map_inv_boundary _ hb.1 hb.2.1).1 (map_inv_boundary _ hb.1 hb.2.1).2 W hW
  refine ⟨cY, p', fun ea hea => ?_⟩
  exact congrArg Iso.hom <| hea.eq_of_value (exists_isInterchangeIso
      (op.leftFusion D (op.vertical K K')) (op.leftFusion D K'')
      (exists_dewhiskerLeftFusion D (op.vertical K K') K'').choose c₃).choose_spec
    (f := t.hom) (f' := SectorHom.id _) (g := SectorHom.id _) (g' := SectorHom.id _)
    rfl rfl rfl (fV := b.hom) (fW := SectorHom.id _) rfl vb op.isVerticalValue_id
    (exists_dewhiskerLeftFusion D K K').choose_spec.1
    (isHorizontalValue_id (op.leftFusion D K'')) p'

/-- An interchange next to a column of three vacuum sectors on the left, the lower two fused
first, is a dewhisker. -/
theorem exists_dewhiskerLowerColumnLeft {D : Defect A B} {E E₂ E₃ E₄ : Defect B C}
    (K : DefectSector E E₂) (K' : DefectSector E₂ E₃) (K'' : DefectSector E₃ E₄)
    (c₂ : op.VacuumPresentation D E₂) {s}
    (hs : op.IsTopUnit (op.vertical (op.vacuum D) (op.vacuum D)) s)
    (vs : op.IsVerticalValue (SectorHom.id _) (op.exists_isTopUnit (op.vacuum D)).choose.hom
      (SectorHom.toCLM s.hom)) :
    ∃ cY : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D E₄)
        (op.vertical (op.vacuum D) (op.vertical (op.vacuum D) (op.vacuum D))).sector
        (op.vertical K (op.vertical K' K'')).sector
        (op.whiskerLeft D (op.vertical K (op.vertical K' K''))).sector,
      IsHorizontalValue (exists_dewhiskerLeftFusion D K (op.vertical K' K'')).choose cY
          s.inv (SectorHom.id _) (ContinuousLinearMap.id ℂ _) ∧
        ∀ eb, IsInterchangeIso (op.leftFusion D K)
          (exists_dewhiskerLeftFusion D K' K'').choose cY c₂ eb →
            eb.hom = (dewhiskerLeft K (op.vertical K' K'') c₂).hom := by
  have ht := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  let t := (op.exists_isTopUnit (op.vacuum D)).choose
  obtain ⟨W', hW'⟩ := hs.exists_unitary
  obtain ⟨cY', q, q'⟩ := exists_fusion_congrFirst
    (exists_dewhiskerLeftFusion D K (op.vertical K' K'')).choose s.symm
    (map_inv_boundary _ hs.1 hs.2.1).1 (map_inv_boundary _ hs.1 hs.2.1).2 W' hW'
  refine ⟨cY', q, fun eb heb => ?_⟩
  exact congrArg Iso.hom <| heb.eq_of_value (exists_isInterchangeIso
      (op.leftFusion D K) (op.leftFusion D (op.vertical K' K''))
      (exists_dewhiskerLeftFusion D K (op.vertical K' K'')).choose c₂).choose_spec
    (f := SectorHom.id _) (f' := t.hom) (g := SectorHom.id _) (g' := SectorHom.id _)
    ht.1 rfl rfl (fV := s.hom) (fW := SectorHom.id _) rfl vs op.isVerticalValue_id
    (isHorizontalValue_id (op.leftFusion D K))
    (exists_dewhiskerLeftFusion D K' K'').choose_spec.1 q'

/-- **Dewhiskering on the left respects associators.** -/
theorem dewhiskerLeft_associator {D : Defect A B} {E E₂ E₃ E₄ : Defect B C}
    {K : DefectSector E E₂} {K' : DefectSector E₂ E₃} {K'' : DefectSector E₃ E₄}
    (c₂ : op.VacuumPresentation D E₂) (c₃ : op.VacuumPresentation D E₃) {a a'}
    (ha : op.IsAssociatorIso K K' K'' a)
    (ha' : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerLeft D K')
      (op.whiskerLeft D K'') a')
    {l : (⟨A, C, _, _, op.whiskerLeft D (op.vertical (op.vertical K K') K'')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.whiskerLeft D (op.vertical K (op.vertical K' K''))⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp D E₄⟩ : DefectObj))
    (hl : IsHorizontalValue (op.leftFusion D (op.vertical (op.vertical K K') K''))
      (op.leftFusion D (op.vertical K (op.vertical K' K''))) (SectorHom.id _) a.hom
      (SectorHom.toCLM l))
    {k₁ : (⟨A, C, _, _, op.vertical (op.whiskerLeft D (op.vertical K K'))
        (op.whiskerLeft D K'')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K'))
        (op.whiskerLeft D K'')⟩}
    (hk₁u : SectorObj.upperFunctor.map k₁ = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₁l : SectorObj.lowerFunctor.map k₁ = 𝟙 (⟨A, C, op.comp D E₄⟩ : DefectObj))
    (hk₁ : op.IsVerticalValue (dewhiskerLeft K K' c₂).hom (SectorHom.id _) (SectorHom.toCLM k₁))
    {k₂ : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.whiskerLeft D (op.vertical K' K''))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerLeft D K') (op.whiskerLeft D K''))⟩}
    (hk₂u : SectorObj.upperFunctor.map k₂ = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂l : SectorObj.lowerFunctor.map k₂ = 𝟙 (⟨A, C, op.comp D E₄⟩ : DefectObj))
    (hk₂ : op.IsVerticalValue (SectorHom.id _) (dewhiskerLeft K' K'' c₃).hom
      (SectorHom.toCLM k₂)) :
    l ≫ (dewhiskerLeft K (op.vertical K' K'') c₂).hom ≫ k₂ =
      (dewhiskerLeft (op.vertical K K') K'' c₃).hom ≫ k₁ ≫ a'.hom := by
  have ht := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  let t := (op.exists_isTopUnit (op.vacuum D)).choose
  obtain ⟨b, s, aH, hb, hs, haH, vb, vs, hbs⟩ := exists_vacuumColumn op D ht
  obtain ⟨d₁, -⟩ := (exists_dewhiskerLeftFusion D (op.vertical K K') K'').choose_spec
  obtain ⟨-, d₂'⟩ := (exists_dewhiskerLeftFusion D K (op.vertical K' K'')).choose_spec
  obtain ⟨cY, p', na⟩ := exists_dewhiskerUpperColumnLeft K K' K'' c₃ hb vb
  obtain ⟨cY', q, nb⟩ := exists_dewhiskerLowerColumnLeft K K' K'' c₂ hs vs
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_dewhiskerLeftFusion D K K').choose
    (op.leftFusion D K'') cY c₃
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.leftFusion D K)
    (exists_dewhiskerLeftFusion D K' K'').choose cY' c₂
  have hb₀ : SectorHom.tgt b.hom = NetIso.id B.net := (congrArg DefectHom.tgt hb.1 :)
  have ht₀ : SectorHom.tgt t.hom = NetIso.id B.net := (congrArg DefectHom.tgt ht.1 :)
  have ht₀' : SectorHom.tgt t.inv = NetIso.id B.net :=
    (congrArg DefectHom.tgt (map_inv_boundary t ht.1 ht.2.1).1 :)
  have ha₀ : SectorHom.src a.hom = NetIso.id B.net := (congrArg DefectHom.src ha.1 :)
  -- the value of the associator on the two fusions
  have v₁ := isHorizontalValue_comp (f := b.hom) (g := SectorHom.id _) p' d₁
  have h₂ : (SectorHom.tgt b.hom).comp (SectorHom.tgt t.hom) =
      ((NetIso.id B.net).comp (NetIso.id B.net)) := by rw [hb₀, ht₀]
  have v₂ := isHorizontalValue_comp (f := SectorHom.comp b.hom t.hom)
    (g := (SectorHom.id _).comp (SectorHom.id _)) v₁ hl
  have h₃ : ((SectorHom.tgt b.hom).comp (SectorHom.tgt t.hom)).comp (NetIso.id B.net) =
      ((NetIso.id B.net).comp (NetIso.id B.net)).comp (SectorHom.src a.hom) := by
    rw [h₂, ha₀]
  have v₃ := isHorizontalValue_comp
    (f := (SectorHom.comp b.hom t.hom).comp (SectorHom.id _))
    (g := ((SectorHom.id _).comp (SectorHom.id _)).comp a.hom) v₂ d₂'
  have h₄ : (((SectorHom.tgt b.hom).comp (SectorHom.tgt t.hom)).comp
      (NetIso.id B.net)).comp (SectorHom.tgt t.inv) =
        (((NetIso.id B.net).comp (NetIso.id B.net)).comp (SectorHom.src a.hom)).comp
          (NetIso.id B.net) := by
    rw [h₃, ht₀']
  have v := isHorizontalValue_comp
    (f := ((SectorHom.comp b.hom t.hom).comp (SectorHom.id _)).comp t.inv)
    (g := (((SectorHom.id _).comp (SectorHom.id _)).comp a.hom).comp (SectorHom.id _)) v₃ q
  have e : SectorHom.comp (SectorHom.comp (SectorHom.comp (SectorHom.comp b.hom t.hom)
      (SectorHom.id _)) t.inv) s.inv = aH.hom := by
    show (((b.hom ≫ t.hom) ≫ 𝟙 _) ≫ t.inv) ≫ s.inv = aH.hom
    rw [Category.comp_id, Category.assoc b.hom, Iso.hom_inv_id, Category.comp_id,
      Iso.comp_inv_eq]
    exact hbs.symm
  have e' : SectorHom.comp (SectorHom.comp (SectorHom.comp (SectorHom.comp (SectorHom.id _)
      (SectorHom.id _)) a.hom) (SectorHom.id _)) (SectorHom.id _) = a.hom := by
    show (((𝟙 _ ≫ 𝟙 _) ≫ a.hom) ≫ 𝟙 _) ≫ 𝟙 _ = a.hom
    rw [Category.comp_id, Category.comp_id, Category.comp_id, Category.id_comp]
  rw [e, e'] at v
  have h := IsInterchangeIso.hexagon
    (exists_isInterchangeIso _ _ _ c₂).choose_spec
    (exists_isInterchangeIso _ _ _ c₃).choose_spec hea heb haH ha ha'
    hk₁u hk₁l hk₁ hk₂u hk₂l hk₂ hl₁ hl₂ v
  rw [na ea hea, nb eb heb] at h
  exact h.symm

end Operations

end FieldTheoryResults.ConformalNets

end

/-
The switch and vertical composition.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.HexagonIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerCoherence

/-!
# The switch and vertical composition

One fusion of a vertical composite with a third sector is split in three ways into three whiskers.
The hexagon of the interchange compares neighbouring ways, with the two intermediate splittings
into a whisker and a fusion; so switching past a composite is switching past its factors in turn.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusion_congr`, `FieldTheoryResults.ConformalNets.isHorizontalValue_square`:
  fusions with both factors replaced, and the maps between two of them.
* `FieldTheoryResults.ConformalNets.Operations.switchFirst_hexagon`,
  `FieldTheoryResults.ConformalNets.Operations.switchMiddle_hexagon`,
  `FieldTheoryResults.ConformalNets.Operations.switchSecond_hexagon`: the three comparisons.
* `FieldTheoryResults.ConformalNets.Operations.switchIso_vertical`: the switch past a vertical composite.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- An isomorphism of sectors given by a unitary is given backwards by its inverse. -/
theorem inv_toCLM_eq {X Y : SectorObj} (e : X ≅ Y)
    (W : X.sector.sector.space ≃ₗᵢ[ℂ] Y.sector.sector.space)
    (hW : ∀ v, SectorHom.toCLM e.hom v = W v) (v : Y.sector.sector.space) :
    SectorHom.toCLM e.inv v = W.symm v :=
  W.injective <| (hW _).symm.trans <|
    (DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id :) v).trans
      (W.apply_symm_apply v).symm

/-- A composite of isomorphisms over the identities lies over the identities. -/
theorem boundary_trans {A B : FiniteNet} {D E : Defect A B} {X Y W : DefectSector D E}
    (u : (⟨A, B, D, E, X⟩ : SectorObj) ≅ ⟨A, B, D, E, Y⟩)
    (u' : (⟨A, B, D, E, Y⟩ : SectorObj) ≅ ⟨A, B, D, E, W⟩)
    (h₁ : SectorObj.upperFunctor.map u.hom = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (h₂ : SectorObj.lowerFunctor.map u.hom = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (h₁' : SectorObj.upperFunctor.map u'.hom = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (h₂' : SectorObj.lowerFunctor.map u'.hom = 𝟙 (⟨A, B, E⟩ : DefectObj)) :
    SectorObj.upperFunctor.map (u ≪≫ u').hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map (u ≪≫ u').hom = 𝟙 (⟨A, B, E⟩ : DefectObj) := by
  rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h₁, h₂,
    h₁', h₂']
  exact ⟨rfl, rfl⟩

section

variable {A B C : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {H H' H'' : DefectSector D₁ E₁} {K K' K'' : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}

/-- **Both factors of a horizontal fusion can be replaced by isomorphic ones.** -/
theorem exists_fusion_congr (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (p : (⟨A, B, D₁, E₁, H'⟩ : SectorObj) ≅ ⟨A, B, D₁, E₁, H⟩)
    (q : (⟨B, C, D₂, E₂, K'⟩ : SectorObj) ≅ ⟨B, C, D₂, E₂, K⟩)
    (hp₁ : SectorObj.upperFunctor.map p.hom = 𝟙 (⟨A, B, D₁⟩ : DefectObj))
    (hp₂ : SectorObj.lowerFunctor.map p.hom = 𝟙 (⟨A, B, E₁⟩ : DefectObj))
    (hq₁ : SectorObj.upperFunctor.map q.hom = 𝟙 (⟨B, C, D₂⟩ : DefectObj))
    (hq₂ : SectorObj.lowerFunctor.map q.hom = 𝟙 (⟨B, C, E₂⟩ : DefectObj))
    (hp : ∃ W : H'.sector.space ≃ₗᵢ[ℂ] H.sector.space, ∀ v, SectorHom.toCLM p.hom v = W v)
    (hq : ∃ W : K'.sector.space ≃ₗᵢ[ℂ] K.sector.space, ∀ v, SectorHom.toCLM q.hom v = W v) :
    ∃ c' : HorizontalFusion S φ ψ H'.sector K'.sector L.sector,
      IsHorizontalValue c' c p.hom q.hom (ContinuousLinearMap.id ℂ L.sector.space) ∧
        IsHorizontalValue c c' p.inv q.inv (ContinuousLinearMap.id ℂ L.sector.space) := by
  obtain ⟨W, hW⟩ := hp
  obtain ⟨W', hW'⟩ := hq
  obtain ⟨p₁, p₂⟩ := map_inv_boundary p hp₁ hp₂
  obtain ⟨q₁, q₂⟩ := map_inv_boundary q hq₁ hq₂
  obtain ⟨c₁, h₁, h₁'⟩ := exists_fusion_congrFirst c p.symm p₁ p₂ W.symm (inv_toCLM_eq p W hW)
  obtain ⟨c₂, h₂, h₂'⟩ := exists_fusion_congrSecond c₁ q.symm q₁ q₂ W'.symm (inv_toCLM_eq q W' hW')
  have hid : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp (SectorHom.id X) u = u :=
    Category.id_comp
  have hid' : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp u (SectorHom.id Y) = u :=
    Category.comp_id
  refine ⟨c₂, ?_, ?_⟩
  · have h := isHorizontalValue_comp (f := SectorHom.id _) (g := q.hom) h₂' h₁'
    rw [hid, hid'] at h
    exact h
  · have h := isHorizontalValue_comp (f := p.inv) (g := SectorHom.id _) h₁ h₂
    rw [hid', hid] at h
    exact h

/-- Between two fusions on one sector with replaced factors the identity is induced by the maps
of the factors over the replacements. -/
theorem isHorizontalValue_square {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
    {c' : HorizontalFusion S φ ψ H'.sector K'.sector L.sector}
    {c'' : HorizontalFusion S φ ψ H''.sector K''.sector L.sector}
    {p : (⟨A, B, D₁, E₁, H'⟩ : SectorObj) ⟶ ⟨A, B, D₁, E₁, H⟩}
    {q : (⟨B, C, D₂, E₂, K'⟩ : SectorObj) ⟶ ⟨B, C, D₂, E₂, K⟩}
    {p'' : (⟨A, B, D₁, E₁, H''⟩ : SectorObj) ≅ ⟨A, B, D₁, E₁, H⟩}
    {q'' : (⟨B, C, D₂, E₂, K''⟩ : SectorObj) ≅ ⟨B, C, D₂, E₂, K⟩}
    (h : IsHorizontalValue c' c p q (ContinuousLinearMap.id ℂ _))
    (h'' : IsHorizontalValue c c'' p''.inv q''.inv (ContinuousLinearMap.id ℂ _))
    {f : (⟨A, B, D₁, E₁, H'⟩ : SectorObj) ⟶ ⟨A, B, D₁, E₁, H''⟩}
    {g : (⟨B, C, D₂, E₂, K'⟩ : SectorObj) ⟶ ⟨B, C, D₂, E₂, K''⟩}
    (hf : f ≫ p''.hom = p) (hg : g ≫ q''.hom = q) :
    IsHorizontalValue c' c'' f g (ContinuousLinearMap.id ℂ L.sector.space) := by
  have h₂ := isHorizontalValue_comp (f := p) (g := q) h h''
  rw [show SectorHom.comp p p''.inv = f from (Iso.comp_inv_eq _).2 hf.symm,
    show SectorHom.comp q q''.inv = g from (Iso.comp_inv_eq _).2 hg.symm] at h₂
  exact h₂

end

namespace Operations

variable {op : Operations} {A B C : FiniteNet}

/-- The identity of a sector is given by the identity unitary. -/
theorem exists_unitary_refl {D E : Defect A B} (H : DefectSector D E) :
    ∃ W : H.sector.space ≃ₗᵢ[ℂ] H.sector.space,
      ∀ v, SectorHom.toCLM (Iso.refl (⟨A, B, D, E, H⟩ : SectorObj)).hom v = W v :=
  ⟨LinearIsometryEquiv.refl ℂ _, fun _ => rfl⟩

/-- An upper unitor is given by a unitary. -/
theorem IsTopUnit.exists_unitary_hom {D E : Defect A B} {H : DefectSector D E} {e}
    (h : op.IsTopUnit H e) :
    ∃ W : (op.vertical (op.vacuum D) H).sector.space ≃ₗᵢ[ℂ] H.sector.space,
      ∀ v, SectorHom.toCLM e.hom v = W v :=
  let ⟨W, hW⟩ := h.exists_unitary
  ⟨W.symm, inv_toCLM_eq e.symm W hW⟩

/-- A lower unitor is given by a unitary. -/
theorem IsBottomUnit.exists_unitary_hom {D E : Defect A B} {H : DefectSector D E} {e}
    (h : op.IsBottomUnit H e) :
    ∃ W : (op.vertical H (op.vacuum E)).sector.space ≃ₗᵢ[ℂ] H.sector.space,
      ∀ v, SectorHom.toCLM e.hom v = W v :=
  let ⟨W, hW⟩ := h.exists_unitary
  ⟨W.symm, inv_toCLM_eq e.symm W hW⟩

section

variable {D D₂ D₃ : Defect A B} {E E' : Defect B C} {H : DefectSector D D₂}
  {H' : DefectSector D₂ D₃} {K : DefectSector E E'}
  {Z : DefectSector (op.comp D E) (op.comp D₃ E')}
  {Y : DefectSector (op.comp D E) (op.comp D₂ E')}
  {Y' : DefectSector (op.comp D₂ E) (op.comp D₃ E')}
  {c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₃ E')
    (op.vertical H H').sector K.sector Z.sector}
  {cY : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₂ E') H.sector K.sector
    Y.sector}
  {cY' : HorizontalFusion (op.middle B) (op.fusion D₂ E) (op.fusion D₃ E') H'.sector K.sector
    Y'.sector}
  {c₁ : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₃ E')
    (op.vertical H H').sector (op.vertical (op.vacuum E) K).sector Z.sector}
  {c₂ : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₃ E')
    (op.vertical H H').sector (op.vertical K (op.vacuum E')).sector Z.sector}

/-- **The first order and the dewhisker**: splitting off the left whisker and then the composite
is splitting off the upper whisker and then the lower fusion. -/
theorem switchFirst_hexagon {a₂ : op.VacuumPresentation D₂ E} {a₃ : op.VacuumPresentation D₃ E}
    (hc₁ : IsHorizontalValue c c₁ (Iso.refl (⟨A, B, D, D₃, op.vertical H H'⟩ : SectorObj)).inv
      (op.exists_isTopUnit K).choose.inv (ContinuousLinearMap.id ℂ _))
    {e₁} (he₁ : IsInterchangeIso (op.rightFusion H E) cY' c₁ a₂ e₁) {a}
    (ha : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerRight H' E) (op.whiskerLeft D₃ K) a)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.vertical H H') E)
        (op.whiskerLeft D₃ K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E))
        (op.whiskerLeft D₃ K)⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (hk : op.IsVerticalValue (dewhiskerRight H H' a₂).hom (SectorHom.id _) (SectorHom.toCLM k))
    {g : (⟨A, C, _, _, op.vertical (op.whiskerRight H E) Y'⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerRight H' E) (op.whiskerLeft D₃ K))⟩}
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (hg : op.IsVerticalValue (SectorHom.id _) (switchFirst cY' a₃).hom (SectorHom.toCLM g)) :
    (switchFirst c a₃).hom ≫ k ≫ a.hom = e₁.hom ≫ g := by
  have hbV := (op.exists_isBottomUnit (op.vertical H H')).choose_spec
  have hbH := (op.exists_isBottomUnit H').choose_spec
  have htE := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  have htK := (op.exists_isTopUnit K).choose_spec
  obtain ⟨VE, hVE⟩ := htE.exists_unitary_hom
  obtain ⟨VK, hVK⟩ := htK.exists_unitary_hom
  obtain ⟨VH, hVH⟩ := hbH.exists_unitary_hom
  obtain ⟨kA, kA₁, kA₂, vA, UA, hUA⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨B, C, E, E', K⟩ : SectorObj)) htE.1 htE.2.1 rfl rfl VE hVE
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kH, kH₁, kH₂, vH, UH, hUH⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨A, B, D, D₂, H⟩ : SectorObj)) _ rfl rfl hbH.1 hbH.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VH hVH
  obtain ⟨kK, kK₁, kK₂, vK, UK, hUK⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨B, C, E, E, op.vacuum E⟩ : SectorObj)) _ rfl rfl htK.1 htK.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VK hVK
  obtain ⟨aH, haH⟩ := op.exists_isAssociatorIso H H' (op.vacuum D₃)
  obtain ⟨aK, haK⟩ := op.exists_isAssociatorIso (op.vacuum E) (op.vacuum E) K
  have eH : aH.hom ≫ kH.hom = (op.exists_isBottomUnit (op.vertical H H')).choose.hom :=
    haH.comp_bottomUnit hbH hbV kH₁ kH₂ vH
  have eK : aK.hom ≫ kK.hom = kA.hom :=
    haK.triangle htK htE.isBottomUnit_vacuum kK₁ kK₂ vK kA₁ kA₂ vA
  let tK := (op.exists_isTopUnit K).choose
  obtain ⟨cA, hA, -⟩ := exists_fusion_congr c (op.exists_isBottomUnit (op.vertical H H')).choose
    (kA ≪≫ tK) hbV.1 hbV.2.1 (boundary_trans kA tK kA₁ kA₂ htK.1 htK.2.1).1
    (boundary_trans kA tK kA₁ kA₂ htK.1 htK.2.1).2
    hbV.exists_unitary_hom ⟨UA.trans VK, fun v => (hVK _).trans (congrArg VK (hUA v))⟩
  obtain ⟨cA', hA', hA''⟩ := exists_fusion_congr c kH (kK ≪≫ tK) kH₁ kH₂
    (boundary_trans kK tK kK₁ kK₂ htK.1 htK.2.1).1 (boundary_trans kK tK kK₁ kK₂ htK.1 htK.2.1).2
    ⟨UH, hUH⟩ ⟨UK.trans VK, fun v => (hVK _).trans (congrArg VK (hUK v))⟩
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_dewhiskerRightFusion H H' E).choose
    (op.leftFusion D₃ K) cA a₃
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.rightFusion H E)
    (exists_switchFusionFirst cY').choose cA' a₂
  have na : ea = switchFirst c a₃ := hea.eq_of_value (exists_isInterchangeIso
      (op.rightFusion (op.vertical H H') E) (op.leftFusion D₃ K)
      (exists_switchFusionFirst c).choose a₃).choose_spec
    (f := SectorHom.id _) (f' := SectorHom.id _) (g' := SectorHom.id _)
    rfl htE.2.1 rfl (fV := SectorHom.id _) (fW := kA.hom) (congrArg DefectHom.src kA₁ :)
    op.isVerticalValue_id vA
    (exists_dewhiskerRightFusion H H' E).choose_spec.1
    (isHorizontalValue_id (op.leftFusion D₃ K))
    (isHorizontalValue_square hA (exists_switchFusionFirst c).choose_spec.2 (Category.id_comp _)
      rfl)
  have nb : eb = e₁ := heb.eq_of_value he₁ (f := SectorHom.id _) (g := SectorHom.id _)
    hbH.1 rfl htK.1 (fV := kH.hom) (fW := kK.hom) (congrArg DefectHom.src kK₁ :) vH vK
    (isHorizontalValue_id (op.rightFusion H E))
    (exists_switchFusionFirst cY').choose_spec.1
    (isHorizontalValue_square hA' hc₁ (Category.comp_id _) rfl)
  have h := IsInterchangeIso.hexagon (exists_isInterchangeIso _ _ _ a₂).choose_spec
    (exists_isInterchangeIso _ _ _ a₃).choose_spec hea heb haH haK ha hk₁ hk₂ hk hg₁ hg₂ hg
    (t := 𝟙 _) rfl rfl (isHorizontalValue_square hA hA'' eH
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tK.hom) eK)))
  rw [na, nb, Category.id_comp] at h
  exact h

/-- **The two orders at the middle**: splitting off the upper whisker and then the switched lower
fusion is splitting off the lower whisker and then the upper fusion. -/
theorem switchMiddle_hexagon {a₂ : op.VacuumPresentation D₂ E} {b₂ : op.VacuumPresentation D₂ E'}
    (hc₁ : IsHorizontalValue c c₁ (Iso.refl (⟨A, B, D, D₃, op.vertical H H'⟩ : SectorObj)).inv
      (op.exists_isTopUnit K).choose.inv (ContinuousLinearMap.id ℂ _))
    (hc₂ : IsHorizontalValue c c₂ (Iso.refl (⟨A, B, D, D₃, op.vertical H H'⟩ : SectorObj)).inv
      (op.exists_isBottomUnit K).choose.inv (ContinuousLinearMap.id ℂ _))
    {e₁} (he₁ : IsInterchangeIso (op.rightFusion H E) cY' c₁ a₂ e₁)
    {e₂} (he₂ : IsInterchangeIso cY (op.rightFusion H' E') c₂ b₂ e₂) {a}
    (ha : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerLeft D₂ K) (op.whiskerRight H' E') a)
    {k : (⟨A, C, _, _, op.vertical Y (op.whiskerRight H' E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerLeft D₂ K))
        (op.whiskerRight H' E')⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (hk : op.IsVerticalValue (switchFirst cY a₂).hom (SectorHom.id _) (SectorHom.toCLM k))
    {g : (⟨A, C, _, _, op.vertical (op.whiskerRight H E) Y'⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerLeft D₂ K) (op.whiskerRight H' E'))⟩}
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (hg : op.IsVerticalValue (SectorHom.id _) (switchSecond cY' b₂).hom (SectorHom.toCLM g)) :
    e₂.hom ≫ k ≫ a.hom = e₁.hom ≫ g := by
  have hbH := (op.exists_isBottomUnit H).choose_spec
  have htH := (op.exists_isTopUnit H').choose_spec
  have htK := (op.exists_isTopUnit K).choose_spec
  have hbK := (op.exists_isBottomUnit K).choose_spec
  obtain ⟨bW, hbW⟩ := op.exists_isBottomUnit (op.vertical (op.vacuum E) K)
  obtain ⟨VK, hVK⟩ := htK.exists_unitary_hom
  obtain ⟨VH, hVH⟩ := hbH.exists_unitary_hom
  obtain ⟨VH', hVH'⟩ := htH.exists_unitary_hom
  obtain ⟨VB, hVB⟩ := hbK.exists_unitary_hom
  obtain ⟨VW, hVW⟩ := hbW.exists_unitary_hom
  obtain ⟨kA, kA₁, kA₂, vA, UA, hUA⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨A, B, D₂, D₃, H'⟩ : SectorObj)) hbH.1 hbH.2.1 rfl rfl VH hVH
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kH, kH₁, kH₂, vH, UH, hUH⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨A, B, D, D₂, H⟩ : SectorObj)) _ rfl rfl htH.1 htH.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VH' hVH'
  obtain ⟨kK, kK₁, kK₂, vK, UK, hUK⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨B, C, E, E, op.vacuum E⟩ : SectorObj)) _ rfl rfl hbK.1 hbK.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VB hVB
  obtain ⟨w, w₁, -, vw, hw⟩ := hbW.exists_value hbK _ htK.2.1
  rw [CategoryTheory.Functor.map_id] at vw
  obtain ⟨aH, haH⟩ := op.exists_isAssociatorIso H (op.vacuum D₂) H'
  obtain ⟨aK, haK⟩ := op.exists_isAssociatorIso (op.vacuum E) K (op.vacuum E')
  have eH : aH.hom ≫ kH.hom = kA.hom := haH.triangle htH hbH kH₁ kH₂ vH kA₁ kA₂ vA
  have eK : aK.hom ≫ kK.hom = bW.hom := haK.comp_bottomUnit hbK hbW kK₁ kK₂ vK
  let tK := (op.exists_isTopUnit K).choose
  let bK := (op.exists_isBottomUnit K).choose
  obtain ⟨cA, hA, -⟩ := exists_fusion_congr c kA (bW ≪≫ tK) kA₁ kA₂
    (boundary_trans bW tK hbW.1 hbW.2.1 htK.1 htK.2.1).1
    (boundary_trans bW tK hbW.1 hbW.2.1 htK.1 htK.2.1).2
    ⟨UA, hUA⟩ ⟨VW.trans VK, fun v => (hVK _).trans (congrArg VK (hVW v))⟩
  obtain ⟨cA', hA', hA''⟩ := exists_fusion_congr c kH (kK ≪≫ tK) kH₁ kH₂
    (boundary_trans kK tK kK₁ kK₂ htK.1 htK.2.1).1 (boundary_trans kK tK kK₁ kK₂ htK.1 htK.2.1).2
    ⟨UH, hUH⟩ ⟨UK.trans VK, fun v => (hVK _).trans (congrArg VK (hUK v))⟩
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_switchFusionFirst cY).choose
    (op.rightFusion H' E') cA b₂
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.rightFusion H E)
    (exists_switchFusionSecond cY').choose cA' a₂
  have hwK : SectorHom.comp w bK.hom = (bW ≪≫ tK).hom := by
    show (w : (⟨B, C, E, E', _⟩ : SectorObj) ⟶ _) ≫ bK.hom = bW.hom ≫ tK.hom
    rw [← hw, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have na : ea = e₂ := hea.eq_of_value he₂ (f' := SectorHom.id _) (g' := SectorHom.id _)
    rfl htK.2.1 rfl (fV := kA.hom) (fW := w) (w₁.trans (congrArg DefectHom.src htK.1 :)) vA vw
    (exists_switchFusionFirst cY).choose_spec.1
    (isHorizontalValue_id (op.rightFusion H' E'))
    (isHorizontalValue_square hA hc₂ (Category.comp_id _) hwK)
  have nb : eb = e₁ := heb.eq_of_value he₁ (f := SectorHom.id _) (g := SectorHom.id _)
    htH.1 rfl hbK.1 (fV := kH.hom) (fW := kK.hom) (congrArg DefectHom.src kK₁ :) vH vK
    (isHorizontalValue_id (op.rightFusion H E))
    (exists_switchFusionSecond cY').choose_spec.1
    (isHorizontalValue_square hA' hc₁ (Category.comp_id _) rfl)
  have h := IsInterchangeIso.hexagon (exists_isInterchangeIso _ _ _ a₂).choose_spec
    (exists_isInterchangeIso _ _ _ b₂).choose_spec hea heb haH haK ha hk₁ hk₂ hk hg₁ hg₂ hg
    (t := 𝟙 _) rfl rfl (isHorizontalValue_square hA hA'' eH
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tK.hom) eK)))
  rw [na, nb, Category.id_comp] at h
  exact h

/-- **The second order and the dewhisker**: splitting off the lower whisker and then the switched
upper fusion is splitting off the left whisker and then the composite. -/
theorem switchSecond_hexagon {b₁ : op.VacuumPresentation D E'} {b₂ : op.VacuumPresentation D₂ E'}
    (hc₂ : IsHorizontalValue c c₂ (Iso.refl (⟨A, B, D, D₃, op.vertical H H'⟩ : SectorObj)).inv
      (op.exists_isBottomUnit K).choose.inv (ContinuousLinearMap.id ℂ _))
    {e₂} (he₂ : IsInterchangeIso cY (op.rightFusion H' E') c₂ b₂ e₂) {a}
    (ha : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerRight H E') (op.whiskerRight H' E') a)
    {k : (⟨A, C, _, _, op.vertical Y (op.whiskerRight H' E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E'))
        (op.whiskerRight H' E')⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (hk : op.IsVerticalValue (switchSecond cY b₁).hom (SectorHom.id _) (SectorHom.toCLM k))
    {g : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.whiskerRight (op.vertical H H') E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerRight H E') (op.whiskerRight H' E'))⟩}
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (hg : op.IsVerticalValue (SectorHom.id _) (dewhiskerRight H H' b₂).hom (SectorHom.toCLM g)) :
    e₂.hom ≫ k ≫ a.hom = (switchSecond c b₁).hom ≫ g := by
  have htH := (op.exists_isTopUnit H).choose_spec
  have htV := (op.exists_isTopUnit (op.vertical H H')).choose_spec
  have htE := (op.exists_isTopUnit (op.vacuum E')).choose_spec
  have hbK := (op.exists_isBottomUnit K).choose_spec
  obtain ⟨VE, hVE⟩ := htE.exists_unitary_hom
  obtain ⟨VH, hVH⟩ := htH.exists_unitary_hom
  obtain ⟨VB, hVB⟩ := hbK.exists_unitary_hom
  obtain ⟨kA, kA₁, kA₂, vA, UA, hUA⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨A, B, D₂, D₃, H'⟩ : SectorObj)) htH.1 htH.2.1 rfl rfl VH hVH
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kW, kW₁, kW₂, vW, UW, hUW⟩ := exists_verticalIso (op := op) _
    (Iso.refl (⟨B, C, E', E', op.vacuum E'⟩ : SectorObj)) hbK.1 hbK.2.1 rfl rfl VB hVB
    (LinearIsometryEquiv.refl ℂ _) fun _ => rfl
  obtain ⟨kK, kK₁, kK₂, vK, UK, hUK⟩ := exists_verticalIso (op := op)
    (Iso.refl (⟨B, C, E, E', K⟩ : SectorObj)) _ rfl rfl htE.1 htE.2.1
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) VE hVE
  obtain ⟨aH, haH⟩ := op.exists_isAssociatorIso (op.vacuum D) H H'
  obtain ⟨aK, haK⟩ := op.exists_isAssociatorIso K (op.vacuum E') (op.vacuum E')
  have eH : aH.hom ≫ (op.exists_isTopUnit (op.vertical H H')).choose.hom = kA.hom :=
    haH.comp_topUnit htH htV kA₁ kA₂ vA
  have eK : aK.hom ≫ kK.hom = kW.hom := haK.triangle htE hbK kK₁ kK₂ vK kW₁ kW₂ vW
  let bK := (op.exists_isBottomUnit K).choose
  obtain ⟨cA, hA, -⟩ := exists_fusion_congr c kA (kW ≪≫ bK) kA₁ kA₂
    (boundary_trans kW bK kW₁ kW₂ hbK.1 hbK.2.1).1 (boundary_trans kW bK kW₁ kW₂ hbK.1 hbK.2.1).2
    ⟨UA, hUA⟩ ⟨UW.trans VB, fun v => (hVB _).trans (congrArg VB (hUW v))⟩
  obtain ⟨cA', hA', hA''⟩ := exists_fusion_congr c (op.exists_isTopUnit (op.vertical H H')).choose
    (kK ≪≫ bK) htV.1 htV.2.1
    (boundary_trans kK bK kK₁ kK₂ hbK.1 hbK.2.1).1 (boundary_trans kK bK kK₁ kK₂ hbK.1 hbK.2.1).2
    htV.exists_unitary_hom ⟨UK.trans VB, fun v => (hVB _).trans (congrArg VB (hUK v))⟩
  obtain ⟨ea, hea⟩ := exists_isInterchangeIso (exists_switchFusionSecond cY).choose
    (op.rightFusion H' E') cA b₂
  obtain ⟨eb, heb⟩ := exists_isInterchangeIso (op.leftFusion D K)
    (exists_dewhiskerRightFusion H H' E').choose cA' b₁
  have na : ea = e₂ := hea.eq_of_value he₂ (f' := SectorHom.id _) (g' := SectorHom.id _)
    rfl hbK.2.1 rfl (fV := kA.hom) (fW := kW.hom) (congrArg DefectHom.src kW₁ :) vA vW
    (exists_switchFusionSecond cY).choose_spec.1
    (isHorizontalValue_id (op.rightFusion H' E'))
    (isHorizontalValue_square hA hc₂ (Category.comp_id _) rfl)
  have nb : eb = switchSecond c b₁ := heb.eq_of_value (exists_isInterchangeIso
      (op.leftFusion D K) (op.rightFusion (op.vertical H H') E')
      (exists_switchFusionSecond c).choose b₁).choose_spec
    (f := SectorHom.id _) (f' := SectorHom.id _) (g := SectorHom.id _)
    rfl rfl htE.1 (fV := SectorHom.id _) (fW := kK.hom) (congrArg DefectHom.src kK₁ :)
    op.isVerticalValue_id vK
    (isHorizontalValue_id (op.leftFusion D K))
    (exists_dewhiskerRightFusion H H' E').choose_spec.1
    (isHorizontalValue_square hA' (exists_switchFusionSecond c).choose_spec.2 (Category.id_comp _)
      rfl)
  have h := IsInterchangeIso.hexagon (exists_isInterchangeIso _ _ _ b₁).choose_spec
    (exists_isInterchangeIso _ _ _ b₂).choose_spec hea heb haH haK ha hk₁ hk₂ hk hg₁ hg₂ hg
    (t := 𝟙 _) rfl rfl (isHorizontalValue_square hA hA'' eH
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ bK.hom) eK)))
  rw [na, nb, Category.id_comp] at h
  exact h

end

/-- Two morphisms over the identities induce one of the vertical composites over the identities. -/
theorem exists_verticalHom_id {D E F : Defect A B} {H H' : DefectSector D E}
    {K K' : DefectSector E F}
    (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H'⟩)
    (g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A, B, E, F, K'⟩)
    (hf₁ : SectorObj.upperFunctor.map f = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hf₂ : SectorObj.lowerFunctor.map f = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (hg₁ : SectorObj.upperFunctor.map g = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (hg₂ : SectorObj.lowerFunctor.map g = 𝟙 (⟨A, B, F⟩ : DefectObj)) :
    ∃ k : (⟨A, B, D, F, op.vertical H K⟩ : SectorObj) ⟶ ⟨A, B, D, F, op.vertical H' K'⟩,
      SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, F⟩ : DefectObj) ∧
      op.IsVerticalValue f g (SectorHom.toCLM k) := by
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := op.exists_verticalHom f g
    ((congrArg DefectHom.src hf₁ :).trans (congrArg DefectHom.src hg₁ :).symm)
    ((congrArg DefectHom.tgt hf₁ :).trans (congrArg DefectHom.tgt hg₁ :).symm)
    fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hf₂ :).trans
      (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hg₁ :).symm
  exact ⟨k, (DefectHom.ext k₁ k₂ k₃).trans hf₁,
    DefectHom.ext (k₁.trans (congrArg DefectHom.src hf₁ :))
      (k₂.trans (congrArg DefectHom.tgt hf₁ :))
      fun I x => (k₄ I x).trans (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hg₂ :), hk⟩

/-- Values of vertical composition over the identities compose. -/
theorem comp_verticalHom_eq {D E F : Defect A B} {H H' H'' : DefectSector D E}
    {K K' K'' : DefectSector E F}
    {f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H'⟩}
    {g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A, B, E, F, K'⟩}
    {f' : (⟨A, B, D, E, H'⟩ : SectorObj) ⟶ ⟨A, B, D, E, H''⟩}
    {g' : (⟨A, B, E, F, K'⟩ : SectorObj) ⟶ ⟨A, B, E, F, K''⟩}
    {f'' : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H''⟩}
    {g'' : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A, B, E, F, K''⟩}
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'')
    {k : (⟨A, B, D, F, op.vertical H K⟩ : SectorObj) ⟶ ⟨A, B, D, F, op.vertical H' K'⟩}
    {k' : (⟨A, B, D, F, op.vertical H' K'⟩ : SectorObj) ⟶ ⟨A, B, D, F, op.vertical H'' K''⟩}
    {k'' : (⟨A, B, D, F, op.vertical H K⟩ : SectorObj) ⟶ ⟨A, B, D, F, op.vertical H'' K''⟩}
    (hk : op.IsVerticalValue f g (SectorHom.toCLM k))
    (hk' : op.IsVerticalValue f' g' (SectorHom.toCLM k'))
    (hk'' : op.IsVerticalValue f'' g'' (SectorHom.toCLM k''))
    (hu : SectorObj.upperFunctor.map (k ≫ k') = SectorObj.upperFunctor.map k'')
    (hl : SectorObj.lowerFunctor.map (k ≫ k') = SectorObj.lowerFunctor.map k'') :
    k ≫ k' = k'' := by
  have h := op.isVerticalValue_comp hk hk'
  subst hf hg
  exact op.verticalHom_unique (f := SectorHom.comp f f') (g := SectorHom.comp g g')
    (k := SectorHom.comp k k') (k' := k'')
    (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :)) h hk''

/-- **Switching past a vertical composite** is switching past its two factors in turn. -/
theorem switchIso_vertical {D D₂ D₃ : Defect A B} {E E' : Defect B C} {H : DefectSector D D₂}
    {H' : DefectSector D₂ D₃} {K : DefectSector E E'}
    (a₂ : op.VacuumPresentation D₂ E) (a₃ : op.VacuumPresentation D₃ E)
    (b₁ : op.VacuumPresentation D E') (b₂ : op.VacuumPresentation D₂ E') {aA aB aC}
    (hA : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerRight H' E) (op.whiskerLeft D₃ K) aA)
    (hB : op.IsAssociatorIso (op.whiskerRight H E) (op.whiskerLeft D₂ K) (op.whiskerRight H' E') aB)
    (hC : op.IsAssociatorIso (op.whiskerLeft D K) (op.whiskerRight H E') (op.whiskerRight H' E') aC)
    {kA : (⟨A, C, _, _, op.vertical (op.whiskerRight (op.vertical H H') E)
        (op.whiskerLeft D₃ K)⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerRight H' E))
        (op.whiskerLeft D₃ K)⟩}
    (hA₁ : SectorObj.upperFunctor.map kA = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hA₂ : SectorObj.lowerFunctor.map kA = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (vA : op.IsVerticalValue (dewhiskerRight H H' a₂).hom (SectorHom.id _) (SectorHom.toCLM kA))
    {kM : (⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerRight H' E) (op.whiskerLeft D₃ K))⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E)
        (op.vertical (op.whiskerLeft D₂ K) (op.whiskerRight H' E'))⟩}
    (hM₁ : SectorObj.upperFunctor.map kM = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hM₂ : SectorObj.lowerFunctor.map kM = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (vM : op.IsVerticalValue (SectorHom.id _) (switchIso H' K a₃ b₂).hom (SectorHom.toCLM kM))
    {kS : (⟨A, C, _, _, op.vertical (op.vertical (op.whiskerRight H E) (op.whiskerLeft D₂ K))
        (op.whiskerRight H' E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.vertical (op.whiskerLeft D K) (op.whiskerRight H E'))
        (op.whiskerRight H' E')⟩}
    (hS₁ : SectorObj.upperFunctor.map kS = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hS₂ : SectorObj.lowerFunctor.map kS = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (vS : op.IsVerticalValue (switchIso H K a₂ b₁).hom (SectorHom.id _) (SectorHom.toCLM kS))
    {kC : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.whiskerRight (op.vertical H H') E')⟩ : SectorObj) ⟶
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K)
        (op.vertical (op.whiskerRight H E') (op.whiskerRight H' E'))⟩}
    (hC₁ : SectorObj.upperFunctor.map kC = 𝟙 (⟨A, C, op.comp D E⟩ : DefectObj))
    (hC₂ : SectorObj.lowerFunctor.map kC = 𝟙 (⟨A, C, op.comp D₃ E'⟩ : DefectObj))
    (vC : op.IsVerticalValue (SectorHom.id _) (dewhiskerRight H H' b₂).hom (SectorHom.toCLM kC)) :
    kA ≫ aA.hom ≫ kM ≫ aB.inv ≫ kS ≫ aC.hom =
      (switchIso (op.vertical H H') K a₃ b₁).hom ≫ kC := by
  let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D₃ E')
    (op.vertical H H') K).choose_spec.some
  let cY := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D₂ E')
    H K).choose_spec.some
  let cY' := (exists_horizontalFusion_over (op.middle B) (op.fusion D₂ E) (op.fusion D₃ E')
    H' K).choose_spec.some
  have htK := (op.exists_isTopUnit K).choose_spec
  have hbK := (op.exists_isBottomUnit K).choose_spec
  obtain ⟨c₁, -, hc₁⟩ := exists_fusion_congr c
    (Iso.refl (⟨A, B, D, D₃, op.vertical H H'⟩ : SectorObj))
    (op.exists_isTopUnit K).choose rfl rfl htK.1 htK.2.1 (exists_unitary_refl _)
    htK.exists_unitary_hom
  obtain ⟨c₂, -, hc₂⟩ := exists_fusion_congr c
    (Iso.refl (⟨A, B, D, D₃, op.vertical H H'⟩ : SectorObj))
    (op.exists_isBottomUnit K).choose rfl rfl hbK.1 hbK.2.1 (exists_unitary_refl _)
    hbK.exists_unitary_hom
  obtain ⟨e₁, he₁⟩ := exists_isInterchangeIso (op.rightFusion H E) cY' c₁ a₂
  obtain ⟨e₂, he₂⟩ := exists_isInterchangeIso cY (op.rightFusion H' E') c₂ b₂
  obtain ⟨f₁, f₁'⟩ := switchFirst_boundary cY' a₃
  obtain ⟨s₁, s₁'⟩ := switchSecond_boundary cY' b₂
  obtain ⟨f₂, f₂'⟩ := switchFirst_boundary cY a₂
  obtain ⟨s₂, s₂'⟩ := switchSecond_boundary cY b₁
  obtain ⟨gA, gA₁, gA₂, vgA⟩ := exists_verticalHom_id (op := op)
    (𝟙 (⟨A, C, _, _, op.whiskerRight H E⟩ : SectorObj)) (switchFirst cY' a₃).hom rfl rfl f₁ f₁'
  obtain ⟨gB, gB₁, gB₂, vgB⟩ := exists_verticalHom_id (op := op)
    (𝟙 (⟨A, C, _, _, op.whiskerRight H E⟩ : SectorObj)) (switchSecond cY' b₂).hom rfl rfl s₁ s₁'
  obtain ⟨kB, kB₁, kB₂, vkB⟩ := exists_verticalHom_id (op := op) (switchFirst cY a₂).hom
    (𝟙 (⟨A, C, _, _, op.whiskerRight H' E'⟩ : SectorObj)) f₂ f₂' rfl rfl
  obtain ⟨kD, kD₁, kD₂, vkD⟩ := exists_verticalHom_id (op := op) (switchSecond cY b₁).hom
    (𝟙 (⟨A, C, _, _, op.whiskerRight H' E'⟩ : SectorObj)) s₂ s₂' rfl rfl
  have hexA := switchFirst_hexagon hc₁ he₁ hA hA₁ hA₂ vA gA₁ gA₂ vgA
  have hexB := switchMiddle_hexagon hc₁ hc₂ he₁ he₂ hB kB₁ kB₂ vkB gB₁ gB₂ vgB
  have hexC := switchSecond_hexagon hc₂ he₂ hC kD₁ kD₂ vkD hC₁ hC₂ vC
  have mid : gA ≫ kM = gB := comp_verticalHom_eq (Category.id_comp _)
    (show (switchFirst cY' a₃).hom ≫ (switchFirst cY' a₃).inv ≫ (switchSecond cY' b₂).hom =
      (switchSecond cY' b₂).hom from Iso.hom_inv_id_assoc _ _) vgA vM vgB
    (by rw [CategoryTheory.Functor.map_comp, gA₁, hM₁, gB₁]; exact Category.id_comp _)
    (by rw [CategoryTheory.Functor.map_comp, gA₂, hM₂, gB₂]; exact Category.id_comp _)
  have upper : kB ≫ kS = kD := comp_verticalHom_eq
    (show (switchFirst cY a₂).hom ≫ (switchFirst cY a₂).inv ≫ (switchSecond cY b₁).hom =
      (switchSecond cY b₁).hom from Iso.hom_inv_id_assoc _ _) (Category.id_comp _) vkB vS vkD
    (by rw [CategoryTheory.Functor.map_comp, kB₁, hS₁, kD₁]; exact Category.id_comp _)
    (by rw [CategoryTheory.Functor.map_comp, kB₂, hS₂, kD₂]; exact Category.id_comp _)
  show _ = ((switchFirst c a₃).inv ≫ (switchSecond c b₁).hom) ≫ kC
  rw [Category.assoc, Iso.eq_inv_comp, reassoc_of% hexA, reassoc_of% mid, ← reassoc_of% hexB,
    Iso.hom_inv_id_assoc, reassoc_of% upper, hexC]

end Operations

end FieldTheoryResults.ConformalNets

end

/-
The two composites of whiskers.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Dewhisker

/-!
# The switch

Two sectors whiskered and composed vertically in either order are the horizontal fusion of the two:
by the unitors this is a horizontal fusion of two vertical composites with a vacuum sector in
each, to which the canonical interchange applies. So the two orders are isomorphic, naturally in
all morphisms for which the presentations of the vacuum sectors of the middle composite defects
are.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.switchIso`: the isomorphism of the two orders.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.switchIso_natural`: it is natural.
* `FieldTheoryResults.ConformalNets.Operations.isHorizontalFusion_vertical_whiskers`: two whiskers composed
  vertically are a horizontal fusion.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {op : Operations} {A B C A' B' C' : FiniteNet}

/-- The vertical composite of a morphism with a map of vacuum sectors under it, seen through the
lower unitors. -/
theorem IsBottomUnit.exists_value {D E : Defect A B} {D' E' : Defect A' B'} {H : DefectSector D E}
    {H' : DefectSector D' E'} {t t'} (ht : op.IsBottomUnit H t) (ht' : op.IsBottomUnit H' t')
    (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩) {ε : DefectHom ⟨A, B, E⟩ ⟨A', B', E'⟩}
    (hε : SectorObj.lowerFunctor.map f = ε) :
    ∃ k : (⟨A, B, D, E, op.vertical H (op.vacuum E)⟩ : SectorObj) ⟶
        ⟨A', B', D', E', op.vertical H' (op.vacuum E')⟩,
      SectorHom.src k = f.src ∧ SectorHom.tgt k = f.tgt ∧
      op.IsVerticalValue f (op.vacuumFunctor.map (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) ε)
        (SectorHom.toCLM k) ∧
      t.hom ≫ (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ _) ≫ t'.inv = k := by
  subst hε
  let v : SectorHom ⟨A, B, E, E, op.vacuum E⟩ ⟨A', B', E', E', op.vacuum E'⟩ :=
    op.vacuumFunctor.map (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) (SectorObj.lowerFunctor.map f)
  obtain ⟨hu, hl⟩ := op.vacuumFunctor_map_boundary (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩)
    (SectorObj.lowerFunctor.map f)
  have hs : f.src = v.src := (congrArg DefectHom.src hu :).symm
  have htg : f.tgt = v.tgt := (congrArg DefectHom.tgt hu :).symm
  obtain ⟨k, k₁, k₂, k₃, k₄, k₅⟩ := op.exists_verticalHom f v hs htg fun I x =>
    (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :).symm
  refine ⟨k, k₁, k₂, k₅, ?_⟩
  have key := ht.natural ht' f (g := v) hu (op.isVacuumMap_vacuumFunctor _) (k := k)
    (DefectHom.ext k₁ k₂ k₃)
    (DefectHom.ext k₁ k₂ fun I x =>
      (k₄ I x).trans (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :)) k₅
  exact (Category.assoc _ _ _).symm.trans ((t'.comp_inv_eq).2 key.symm)

section

variable {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'} {K : DefectSector E E'}
  {Y : DefectSector (op.comp D E) (op.comp D' E')}

/-- A horizontal fusion, seen as one of the two vertical composites with vacuum sectors that the
first order of whiskers needs. -/
theorem exists_switchFusionFirst
    (c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
      Y.sector) :
    ∃ c' : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E')
        (op.vertical H (op.vacuum D')).sector (op.vertical (op.vacuum E) K).sector Y.sector,
      IsHorizontalValue c' c (op.exists_isBottomUnit H).choose.hom
          (op.exists_isTopUnit K).choose.hom (ContinuousLinearMap.id ℂ _) ∧
        IsHorizontalValue c c' (op.exists_isBottomUnit H).choose.inv
          (op.exists_isTopUnit K).choose.inv (ContinuousLinearMap.id ℂ _) := by
  have hb := (op.exists_isBottomUnit H).choose_spec
  have ht := (op.exists_isTopUnit K).choose_spec
  obtain ⟨W, hW⟩ := hb.exists_unitary
  obtain ⟨W', hW'⟩ := ht.exists_unitary
  obtain ⟨b₁, b₂⟩ := map_inv_boundary _ hb.1 hb.2.1
  obtain ⟨t₁, t₂⟩ := map_inv_boundary _ ht.1 ht.2.1
  obtain ⟨c₁, h₁, h₁'⟩ := exists_fusion_congrFirst c (op.exists_isBottomUnit H).choose.symm b₁ b₂
    W hW
  obtain ⟨c₂, h₂, h₂'⟩ := exists_fusion_congrSecond c₁ (op.exists_isTopUnit K).choose.symm t₁ t₂
    W' hW'
  have hid : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp (SectorHom.id X) u = u :=
    Category.id_comp
  have hid' : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp u (SectorHom.id Y) = u :=
    Category.comp_id
  refine ⟨c₂, ?_, ?_⟩
  · have h := isHorizontalValue_comp h₂' h₁'
    rw [hid, hid'] at h
    exact h
  · have h := isHorizontalValue_comp h₁ h₂
    rw [hid', hid] at h
    exact h

/-- A horizontal fusion, seen as one of the two vertical composites with vacuum sectors that the
second order of whiskers needs. -/
theorem exists_switchFusionSecond
    (c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
      Y.sector) :
    ∃ c' : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E')
        (op.vertical (op.vacuum D) H).sector (op.vertical K (op.vacuum E')).sector Y.sector,
      IsHorizontalValue c' c (op.exists_isTopUnit H).choose.hom
          (op.exists_isBottomUnit K).choose.hom (ContinuousLinearMap.id ℂ _) ∧
        IsHorizontalValue c c' (op.exists_isTopUnit H).choose.inv
          (op.exists_isBottomUnit K).choose.inv (ContinuousLinearMap.id ℂ _) := by
  have ht := (op.exists_isTopUnit H).choose_spec
  have hb := (op.exists_isBottomUnit K).choose_spec
  obtain ⟨W, hW⟩ := ht.exists_unitary
  obtain ⟨W', hW'⟩ := hb.exists_unitary
  obtain ⟨t₁, t₂⟩ := map_inv_boundary _ ht.1 ht.2.1
  obtain ⟨b₁, b₂⟩ := map_inv_boundary _ hb.1 hb.2.1
  obtain ⟨c₁, h₁, h₁'⟩ := exists_fusion_congrFirst c (op.exists_isTopUnit H).choose.symm t₁ t₂
    W hW
  obtain ⟨c₂, h₂, h₂'⟩ := exists_fusion_congrSecond c₁ (op.exists_isBottomUnit K).choose.symm b₁ b₂
    W' hW'
  have hid : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp (SectorHom.id X) u = u :=
    Category.id_comp
  have hid' : ∀ {X Y : SectorObj} (u : X ⟶ Y), SectorHom.comp u (SectorHom.id Y) = u :=
    Category.comp_id
  refine ⟨c₂, ?_, ?_⟩
  · have h := isHorizontalValue_comp h₂' h₁'
    rw [hid, hid'] at h
    exact h
  · have h := isHorizontalValue_comp h₁ h₂
    rw [hid', hid] at h
    exact h

/-- A horizontal fusion as the vertical composite of a right and a left whisker. -/
def switchFirst
    (c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
      Y.sector) (c₀ : op.VacuumPresentation D' E) :
    (⟨A, C, _, _, Y⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)⟩ :=
  (exists_isInterchangeIso (op.rightFusion H E) (op.leftFusion D' K)
    (exists_switchFusionFirst c).choose c₀).choose

/-- A horizontal fusion as the vertical composite of a left and a right whisker. -/
def switchSecond
    (c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
      Y.sector) (c₀ : op.VacuumPresentation D E') :
    (⟨A, C, _, _, Y⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')⟩ :=
  (exists_isInterchangeIso (op.leftFusion D K) (op.rightFusion H E')
    (exists_switchFusionSecond c).choose c₀).choose

/-- The first order of whiskers lies over the identities. -/
theorem switchFirst_boundary
    (c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
      Y.sector) (c₀ : op.VacuumPresentation D' E) :
    SectorObj.upperFunctor.map (switchFirst c c₀).hom = 𝟙 _ ∧
      SectorObj.lowerFunctor.map (switchFirst c c₀).hom = 𝟙 _ :=
  have h := (exists_isInterchangeIso (op.rightFusion H E) (op.leftFusion D' K)
    (exists_switchFusionFirst c).choose c₀).choose_spec
  ⟨h.1, h.2.1⟩

/-- The second order of whiskers lies over the identities. -/
theorem switchSecond_boundary
    (c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
      Y.sector) (c₀ : op.VacuumPresentation D E') :
    SectorObj.upperFunctor.map (switchSecond c c₀).hom = 𝟙 _ ∧
      SectorObj.lowerFunctor.map (switchSecond c c₀).hom = 𝟙 _ :=
  have h := (exists_isInterchangeIso (op.leftFusion D K) (op.rightFusion H E')
    (exists_switchFusionSecond c).choose c₀).choose_spec
  ⟨h.1, h.2.1⟩

variable {Dt Dt' : Defect A' B'} {Et Et' : Defect B' C'} {Ht : DefectSector Dt Dt'}
  {Kt : DefectSector Et Et'} {Yt : DefectSector (op.comp Dt Et) (op.comp Dt' Et')}
  {c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
    Y.sector}
  {ct : HorizontalFusion (op.middle B') (op.fusion Dt Et) (op.fusion Dt' Et') Ht.sector Kt.sector
    Yt.sector}
  {f : SectorHom ⟨A, B, D, D', H⟩ ⟨A', B', Dt, Dt', Ht⟩}
  {g : SectorHom ⟨B, C, E, E', K⟩ ⟨B', C', Et, Et', Kt⟩}
  {fY : (⟨A, C, _, _, Y⟩ : SectorObj) ⟶ ⟨A', C', _, _, Yt⟩}

/-- The first order of whiskers is natural in the two morphisms. -/
theorem switchFirst_natural {c₀ : op.VacuumPresentation D' E}
    {c₀t : op.VacuumPresentation Dt' Et}
    {d : DefectHom ⟨A, B, D'⟩ ⟨A', B', Dt'⟩} {e : DefectHom ⟨B, C, E⟩ ⟨B', C', Et⟩}
    {κ : DefectHom ⟨A, C, op.comp D' E⟩ ⟨A', C', op.comp Dt' Et⟩}
    (hc : RespectsVacuumMaps c₀ c₀t d e κ)
    (hd : SectorObj.lowerFunctor.map f = d) (he : SectorObj.upperFunctor.map g = e)
    {fL : SectorHom ⟨A, C, _, _, op.whiskerRight H E⟩ ⟨A', C', _, _, op.whiskerRight Ht Et⟩}
    {fL' : SectorHom ⟨A, C, _, _, op.whiskerLeft D' K⟩ ⟨A', C', _, _, op.whiskerLeft Dt' Kt⟩}
    (hfL' : SectorObj.upperFunctor.map fL' = κ)
    (vL : IsHorizontalValue (op.rightFusion H E) (op.rightFusion Ht Et) f
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e) fL.toCLM)
    (vL' : IsHorizontalValue (op.leftFusion D' K) (op.leftFusion Dt' Kt)
      (op.vacuumFunctor.map (X := ⟨A, B, D'⟩) (Y := ⟨A', B', Dt'⟩) d) g fL'.toCLM)
    {fX : (⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.vertical (op.whiskerRight Ht Et) (op.whiskerLeft Dt' Kt)⟩}
    (vY : IsHorizontalValue c ct f g (SectorHom.toCLM fY))
    (vX : op.IsVerticalValue fL fL' (SectorHom.toCLM fX))
    (hu : SectorObj.upperFunctor.map fY = SectorObj.upperFunctor.map fX)
    (hl : SectorObj.lowerFunctor.map fY = SectorObj.lowerFunctor.map fX) :
    fY ≫ (switchFirst ct c₀t).hom = (switchFirst c c₀).hom ≫ fX := by
  obtain ⟨hdu, -⟩ := op.vacuumFunctor_map_boundary (X := ⟨A, B, D'⟩) (Y := ⟨A', B', Dt'⟩) d
  obtain ⟨heu, hel⟩ := op.vacuumFunctor_map_boundary (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e
  have hb := (op.exists_isBottomUnit H).choose_spec
  have ht := (op.exists_isTopUnit K).choose_spec
  obtain ⟨fV, -, -, vV, hV⟩ := hb.exists_value (op.exists_isBottomUnit Ht).choose_spec f hd
  obtain ⟨fW, hW₁, -, vW, hW⟩ := ht.exists_value (op.exists_isTopUnit Kt).choose_spec g he
  obtain ⟨h₁, -⟩ := (exists_switchFusionFirst c).choose_spec
  obtain ⟨-, h₂⟩ := (exists_switchFusionFirst ct).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.natural
    (exists_isInterchangeIso _ _ _ c₀t).choose_spec hc hdu hel he
    (hW₁.trans ((congrArg DefectHom.src he :).trans (congrArg DefectHom.src heu :).symm))
    hfL' vV vW vL vL' vX ?_ hu hl
  have h := isHorizontalValue_comp (isHorizontalValue_comp h₁ vY) h₂
  rw [show (SectorHom.comp (SectorHom.comp (op.exists_isBottomUnit H).choose.hom f)
      (op.exists_isBottomUnit Ht).choose.inv) = fV from (Category.assoc _ _ _).trans hV,
    show (SectorHom.comp (SectorHom.comp (op.exists_isTopUnit K).choose.hom g)
      (op.exists_isTopUnit Kt).choose.inv) = fW from (Category.assoc _ _ _).trans hW] at h
  exact h

/-- The second order of whiskers is natural in the two morphisms. -/
theorem switchSecond_natural {c₀ : op.VacuumPresentation D E'}
    {c₀t : op.VacuumPresentation Dt Et'}
    {d : DefectHom ⟨A, B, D⟩ ⟨A', B', Dt⟩} {e : DefectHom ⟨B, C, E'⟩ ⟨B', C', Et'⟩}
    {κ : DefectHom ⟨A, C, op.comp D E'⟩ ⟨A', C', op.comp Dt Et'⟩}
    (hc : RespectsVacuumMaps c₀ c₀t d e κ)
    (hd : SectorObj.upperFunctor.map f = d) (he : SectorObj.lowerFunctor.map g = e)
    {fL : SectorHom ⟨A, C, _, _, op.whiskerLeft D K⟩ ⟨A', C', _, _, op.whiskerLeft Dt Kt⟩}
    {fL' : SectorHom ⟨A, C, _, _, op.whiskerRight H E'⟩ ⟨A', C', _, _, op.whiskerRight Ht Et'⟩}
    (hfL' : SectorObj.upperFunctor.map fL' = κ)
    (vL : IsHorizontalValue (op.leftFusion D K) (op.leftFusion Dt Kt)
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) d) g fL.toCLM)
    (vL' : IsHorizontalValue (op.rightFusion H E') (op.rightFusion Ht Et') f
      (op.vacuumFunctor.map (X := ⟨B, C, E'⟩) (Y := ⟨B', C', Et'⟩) e) fL'.toCLM)
    {fX : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.vertical (op.whiskerLeft Dt Kt) (op.whiskerRight Ht Et')⟩}
    (vY : IsHorizontalValue c ct f g (SectorHom.toCLM fY))
    (vX : op.IsVerticalValue fL fL' (SectorHom.toCLM fX))
    (hu : SectorObj.upperFunctor.map fY = SectorObj.upperFunctor.map fX)
    (hl : SectorObj.lowerFunctor.map fY = SectorObj.lowerFunctor.map fX) :
    fY ≫ (switchSecond ct c₀t).hom = (switchSecond c c₀).hom ≫ fX := by
  obtain ⟨heu, -⟩ := op.vacuumFunctor_map_boundary (X := ⟨B, C, E'⟩) (Y := ⟨B', C', Et'⟩) e
  have ht := (op.exists_isTopUnit H).choose_spec
  have hb := (op.exists_isBottomUnit K).choose_spec
  obtain ⟨fV, -, -, vV, hV⟩ := ht.exists_value (op.exists_isTopUnit Ht).choose_spec f hd
  obtain ⟨fW, hW₁, -, vW, hW⟩ := hb.exists_value (op.exists_isBottomUnit Kt).choose_spec g he
  obtain ⟨h₁, -⟩ := (exists_switchFusionSecond c).choose_spec
  obtain ⟨-, h₂⟩ := (exists_switchFusionSecond ct).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.natural
    (exists_isInterchangeIso _ _ _ c₀t).choose_spec hc hd he heu hW₁ hfL' vV vW vL vL' vX ?_ hu hl
  have h := isHorizontalValue_comp (isHorizontalValue_comp h₁ vY) h₂
  rw [show (SectorHom.comp (SectorHom.comp (op.exists_isTopUnit H).choose.hom f)
      (op.exists_isTopUnit Ht).choose.inv) = fV from (Category.assoc _ _ _).trans hV,
    show (SectorHom.comp (SectorHom.comp (op.exists_isBottomUnit K).choose.hom g)
      (op.exists_isBottomUnit Kt).choose.inv) = fW from (Category.assoc _ _ _).trans hW] at h
  exact h

/-- **Two whiskers composed vertically are a horizontal fusion.** -/
theorem isHorizontalFusion_vertical_whiskers (H : DefectSector D D') (K : DefectSector E E')
    (c₀ : op.VacuumPresentation D' E) :
    Sector.IsHorizontalFusion (op.fusion D E) (op.fusion D' E') H.sector K.sector
      (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)).sector := by
  obtain ⟨Y, ⟨c⟩⟩ :=
    exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E') H K
  obtain ⟨hu, hl, U, -, hU⟩ := (exists_isInterchangeIso (op.rightFusion H E) (op.leftFusion D' K)
    (exists_switchFusionFirst c).choose c₀).choose_spec
  let X := (op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)).sector
  have conj : ∀ (a : Y.sector.space →L[ℂ] Y.sector.space) (b : X.space →L[ℂ] X.space),
      (∀ v, U (a v) = b (U v)) →
      (c.iso.trans U).symm.conjStarAlgEquiv b = c.iso.symm.conjStarAlgEquiv a := fun a b hab =>
    ContinuousLinearMap.ext fun v => (congrArg (fun w => c.iso.symm (U.symm w))
      (hab (c.iso v)).symm).trans (congrArg c.iso.symm (U.symm_apply_apply _))
  have hup : ∀ z v, U (Y.sector.upper _ BiInterval.isUpper_standard z v) =
      X.upper _ BiInterval.isUpper_standard z (U v) := fun z v =>
    (hU _).symm.trans <| (DFunLike.congr_fun
      ((switchFirst c c₀).hom.comm_upper _ BiInterval.isUpper_standard z) v).trans <|
        congr_arg₂ (fun y w => X.upper _ BiInterval.isUpper_standard y w)
          (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard z) hu :) (hU v)
  have hlo : ∀ z v, U (Y.sector.lower _ BiInterval.isLower_standard_reverse z v) =
      X.lower _ BiInterval.isLower_standard_reverse z (U v) := fun z v =>
    (hU _).symm.trans <| (DFunLike.congr_fun
      ((switchFirst c c₀).hom.comm_lower _ BiInterval.isLower_standard_reverse z) v).trans <|
        congr_arg₂ (fun y w => X.lower _ BiInterval.isLower_standard_reverse y w)
          (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard.reverse z) hl :) (hU v)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  have h : Sector.HasFusedHalves (op.fusion D E) (op.fusion D' E') H.sector K.sector X :=
    ⟨⟨op.middle B, c.product⟩, c.iso.trans U,
      fun x => (conj _ _ (hup _)).symm ▸ h₁ x, fun y => (conj _ _ (hup _)).symm ▸ h₂ y,
      fun x => (conj _ _ (hlo _)).symm ▸ h₃ x, fun y => (conj _ _ (hlo _)).symm ▸ h₄ y⟩
  exact h.isHorizontalFusion A.isConformal C.isConformal D.isDefect E.isDefect D'.isDefect
    E'.isDefect

end

section

variable {D D' : Defect A B} {E E' : Defect B C}

/-- The two orders of whiskering two sectors are isomorphic. -/
def switchIso (H : DefectSector D D') (K : DefectSector E E') (c₀ : op.VacuumPresentation D' E)
    (c₁ : op.VacuumPresentation D E') :
    (⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')⟩ :=
  (switchFirst (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E')
      H K).choose_spec.some c₀).symm ≪≫
    switchSecond (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E')
      H K).choose_spec.some c₁

variable {Dt Dt' : Defect A' B'} {Et Et' : Defect B' C'} {H : DefectSector D D'}
  {K : DefectSector E E'} {Ht : DefectSector Dt Dt'} {Kt : DefectSector Et Et'}

/-- **The switch is natural.** -/
theorem switchIso_natural {c₀ : op.VacuumPresentation D' E} {c₁ : op.VacuumPresentation D E'}
    {c₀t : op.VacuumPresentation Dt' Et} {c₁t : op.VacuumPresentation Dt Et'}
    {f : SectorHom ⟨A, B, D, D', H⟩ ⟨A', B', Dt, Dt', Ht⟩}
    {g : SectorHom ⟨B, C, E, E', K⟩ ⟨B', C', Et, Et', Kt⟩} (hm : f.tgt = g.src)
    (κu : DefectIsoOver f.src g.tgt (op.comp D E).net (op.comp Dt Et).net)
    (κl : DefectIsoOver f.src g.tgt (op.comp D' E').net (op.comp Dt' Et').net)
    (hκu : ∀ I, (∀ x, κu.hom I ((op.fusion D E).left I x) =
        (op.fusion Dt Et).left I (f.upper.hom I.leftPart x)) ∧
      ∀ y, κu.hom I ((op.fusion D E).right I y) =
        (op.fusion Dt Et).right I (g.upper.hom I.rightPart y))
    (hκl : ∀ I, (∀ x, κl.hom I ((op.fusion D' E').left I x) =
        (op.fusion Dt' Et').left I (f.lower.hom I.leftPart x)) ∧
      ∀ y, κl.hom I ((op.fusion D' E').right I y) =
        (op.fusion Dt' Et').right I (g.lower.hom I.rightPart y))
    {κ₀ : DefectHom ⟨A, C, op.comp D' E⟩ ⟨A', C', op.comp Dt' Et⟩}
    {κ₁ : DefectHom ⟨A, C, op.comp D E'⟩ ⟨A', C', op.comp Dt Et'⟩}
    (hc₀ : RespectsVacuumMaps c₀ c₀t (SectorObj.lowerFunctor.map f)
      (SectorObj.upperFunctor.map g) κ₀)
    (hc₁ : RespectsVacuumMaps c₁ c₁t (SectorObj.upperFunctor.map f)
      (SectorObj.lowerFunctor.map g) κ₁)
    {r : SectorHom ⟨A, C, _, _, op.whiskerRight H E⟩ ⟨A', C', _, _, op.whiskerRight Ht Et⟩}
    {l : SectorHom ⟨A, C, _, _, op.whiskerLeft D' K⟩ ⟨A', C', _, _, op.whiskerLeft Dt' Kt⟩}
    {l' : SectorHom ⟨A, C, _, _, op.whiskerLeft D K⟩ ⟨A', C', _, _, op.whiskerLeft Dt Kt⟩}
    {r' : SectorHom ⟨A, C, _, _, op.whiskerRight H E'⟩ ⟨A', C', _, _, op.whiskerRight Ht Et'⟩}
    (hl : SectorObj.upperFunctor.map l = κ₀) (hr' : SectorObj.upperFunctor.map r' = κ₁)
    (vr : IsHorizontalValue (op.rightFusion H E) (op.rightFusion Ht Et) f
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) (SectorObj.upperFunctor.map g))
      r.toCLM)
    (vl : IsHorizontalValue (op.leftFusion D' K) (op.leftFusion Dt' Kt)
      (op.vacuumFunctor.map (X := ⟨A, B, D'⟩) (Y := ⟨A', B', Dt'⟩) (SectorObj.lowerFunctor.map f))
      g l.toCLM)
    (vl' : IsHorizontalValue (op.leftFusion D K) (op.leftFusion Dt Kt)
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) (SectorObj.upperFunctor.map f))
      g l'.toCLM)
    (vr' : IsHorizontalValue (op.rightFusion H E') (op.rightFusion Ht Et') f
      (op.vacuumFunctor.map (X := ⟨B, C, E'⟩) (Y := ⟨B', C', Et'⟩) (SectorObj.lowerFunctor.map g))
      r'.toCLM)
    {k : (⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.whiskerLeft D' K)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.vertical (op.whiskerRight Ht Et) (op.whiskerLeft Dt' Kt)⟩}
    {k' : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.whiskerRight H E')⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.vertical (op.whiskerLeft Dt Kt) (op.whiskerRight Ht Et')⟩}
    (vk : op.IsVerticalValue r l (SectorHom.toCLM k))
    (vk' : op.IsVerticalValue l' r' (SectorHom.toCLM k'))
    (hku : SectorObj.upperFunctor.map k = ⟨f.src, g.tgt, κu⟩)
    (hkl : SectorObj.lowerFunctor.map k = ⟨f.src, g.tgt, κl⟩)
    (hku' : SectorObj.upperFunctor.map k' = ⟨f.src, g.tgt, κu⟩)
    (hkl' : SectorObj.lowerFunctor.map k' = ⟨f.src, g.tgt, κl⟩) :
    k ≫ (switchIso Ht Kt c₀t c₁t).hom = (switchIso H K c₀ c₁).hom ≫ k' := by
  obtain ⟨fY, y₁, y₂, y₃, y₄, vY⟩ := exists_horizontalHom_over
    (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E')
      H K).choose_spec.some
    (exists_horizontalFusion_over (op.middle B') (op.fusion Dt Et) (op.fusion Dt' Et')
      Ht Kt).choose_spec.some f g hm κu κl (hκu _).1 (hκu _).2 (hκl _).1 (hκl _).2
  have n₁ := switchFirst_natural hc₀ rfl rfl hl vr vl vY vk
    ((DefectHom.ext y₁ y₂ y₃).trans hku.symm) ((DefectHom.ext y₁ y₂ y₄).trans hkl.symm)
  have n₂ := switchSecond_natural hc₁ rfl rfl hr' vl' vr' vY vk'
    ((DefectHom.ext y₁ y₂ y₃).trans hku'.symm) ((DefectHom.ext y₁ y₂ y₄).trans hkl'.symm)
  rw [switchIso, switchIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
  refine (cancel_epi (switchFirst (exists_horizontalFusion_over (op.middle B) (op.fusion D E)
    (op.fusion D' E') H K).choose_spec.some c₀).hom).1 ?_
  rw [← Category.assoc, ← n₁, Category.assoc, Iso.hom_inv_id_assoc, n₂, Category.assoc,
    Iso.hom_inv_id_assoc]

end

end Operations

end FieldTheoryResults.ConformalNets

end

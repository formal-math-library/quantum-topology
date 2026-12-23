/-
Whiskers of vertical composites.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionTransport

/-!
# Whiskers of vertical composites

A whiskered vertical composite is the vertical composite of the two whiskers: the unitor makes it
a horizontal fusion with the vertical composite of two vacuum sectors, to which the canonical
interchange applies. The isomorphisms are natural in all morphisms for which the presentations of
the vacuum sector of the middle composite defect are.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft`: the two isomorphisms.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_natural`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_natural`: they are natural.
* `FieldTheoryResults.ConformalNets.Operations.dewhiskerRight_boundary`,
  `FieldTheoryResults.ConformalNets.Operations.dewhiskerLeft_boundary`: they lie over the identities.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The inverse of an isomorphism over the identities lies over the identities. -/
theorem map_inv_boundary {A B : FiniteNet} {D E : Defect A B} {H K : DefectSector D E}
    (e : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D, E, K⟩)
    (hu : SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj)) :
    SectorObj.upperFunctor.map e.inv = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map e.inv = 𝟙 (⟨A, B, E⟩ : DefectObj) := by
  constructor
  · have h := congrArg SectorObj.upperFunctor.map e.hom_inv_id
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hu] at h
    exact (Category.id_comp _).symm.trans h
  · have h := congrArg SectorObj.lowerFunctor.map e.hom_inv_id
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hl] at h
    exact (Category.id_comp _).symm.trans h

namespace Operations

variable {op : Operations} {A B C A' B' C' : FiniteNet}

/-- An upper unitor is backwards a unitary. -/
theorem IsTopUnit.exists_unitary {D E : Defect A B} {H : DefectSector D E} {e}
    (h : op.IsTopUnit H e) :
    ∃ W : H.sector.space ≃ₗᵢ[ℂ] (op.vertical (op.vacuum D) H).sector.space,
      ∀ v, SectorHom.toCLM e.inv v = W v :=
  let ⟨Υ, _, hv⟩ := h.inv_apply
  ⟨Υ, hv⟩

/-- A lower unitor is backwards a unitary. -/
theorem IsBottomUnit.exists_unitary {D E : Defect A B} {H : DefectSector D E} {e}
    (h : op.IsBottomUnit H e) :
    ∃ W : H.sector.space ≃ₗᵢ[ℂ] (op.vertical H (op.vacuum E)).sector.space,
      ∀ v, SectorHom.toCLM e.inv v = W v :=
  let ⟨Υ, _, hv⟩ := h.inv_apply
  ⟨Υ, hv⟩

/-- The vertical composite of a map of vacuum sectors with a morphism over it, seen through the
upper unitors. -/
theorem IsTopUnit.exists_value {D E : Defect A B} {D' E' : Defect A' B'} {H : DefectSector D E}
    {H' : DefectSector D' E'} {t t'} (ht : op.IsTopUnit H t) (ht' : op.IsTopUnit H' t')
    (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩) {ε : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩}
    (hε : SectorObj.upperFunctor.map f = ε) :
    ∃ k : (⟨A, B, D, E, op.vertical (op.vacuum D) H⟩ : SectorObj) ⟶
        ⟨A', B', D', E', op.vertical (op.vacuum D') H'⟩,
      SectorHom.src k = f.src ∧ SectorHom.tgt k = f.tgt ∧
      op.IsVerticalValue (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) ε) f
        (SectorHom.toCLM k) ∧
      t.hom ≫ (f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ _) ≫ t'.inv = k := by
  subst hε
  let v : SectorHom ⟨A, B, D, D, op.vacuum D⟩ ⟨A', B', D', D', op.vacuum D'⟩ :=
    op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) (SectorObj.upperFunctor.map f)
  obtain ⟨hu, hl⟩ := op.vacuumFunctor_map_boundary (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩)
    (SectorObj.upperFunctor.map f)
  have hs : v.src = f.src := (congrArg DefectHom.src hu :)
  have htg : v.tgt = f.tgt := (congrArg DefectHom.tgt hu :)
  obtain ⟨k, k₁, k₂, k₃, k₄, k₅⟩ := op.exists_verticalHom v f hs htg fun I x =>
    congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl
  refine ⟨k, k₁.trans hs, k₂.trans htg, k₅, ?_⟩
  have key := ht.natural ht' f (g := v) (op.isVacuumMap_vacuumFunctor _) (k := k)
    (DefectHom.ext (k₁.trans hs) (k₂.trans htg) fun I x =>
      (k₃ I x).trans (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (DefectHom.ext (k₁.trans hs) (k₂.trans htg) k₄) k₅
  exact (Category.assoc _ _ _).symm.trans ((t'.comp_inv_eq).2 key.symm)

/-- The whiskered vertical composite as a fusion with two vertically composed vacuum sectors. -/
theorem exists_dewhiskerRightFusion {D D₂ D₃ : Defect A B} (H : DefectSector D D₂)
    (H' : DefectSector D₂ D₃) (E : Defect B C) :
    ∃ c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D₃ E)
        (op.vertical H H').sector (op.vertical (op.vacuum E) (op.vacuum E)).sector
        (op.whiskerRight (op.vertical H H') E).sector,
      IsHorizontalValue c (op.rightFusion (op.vertical H H') E) (SectorHom.id _)
          (op.exists_isTopUnit (op.vacuum E)).choose.hom (ContinuousLinearMap.id ℂ _) ∧
        IsHorizontalValue (op.rightFusion (op.vertical H H') E) c (SectorHom.id _)
          (op.exists_isTopUnit (op.vacuum E)).choose.inv (ContinuousLinearMap.id ℂ _) := by
  have ht := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  obtain ⟨W, hW⟩ := ht.exists_unitary
  obtain ⟨c, h₁, h₂⟩ := exists_fusion_congrSecond (op.rightFusion (op.vertical H H') E)
    (op.exists_isTopUnit (op.vacuum E)).choose.symm
    (map_inv_boundary _ ht.1 ht.2.1).1 (map_inv_boundary _ ht.1 ht.2.1).2 W hW
  exact ⟨c, h₂, h₁⟩

/-- The whiskered vertical composite as a fusion with two vertically composed vacuum sectors. -/
theorem exists_dewhiskerLeftFusion (D : Defect A B) {E E₂ E₃ : Defect B C}
    (K : DefectSector E E₂) (K' : DefectSector E₂ E₃) :
    ∃ c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D E₃)
        (op.vertical (op.vacuum D) (op.vacuum D)).sector (op.vertical K K').sector
        (op.whiskerLeft D (op.vertical K K')).sector,
      IsHorizontalValue c (op.leftFusion D (op.vertical K K'))
          (op.exists_isTopUnit (op.vacuum D)).choose.hom (SectorHom.id _)
          (ContinuousLinearMap.id ℂ _) ∧
        IsHorizontalValue (op.leftFusion D (op.vertical K K')) c
          (op.exists_isTopUnit (op.vacuum D)).choose.inv (SectorHom.id _)
          (ContinuousLinearMap.id ℂ _) := by
  have ht := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  obtain ⟨W, hW⟩ := ht.exists_unitary
  obtain ⟨c, h₁, h₂⟩ := exists_fusion_congrFirst (op.leftFusion D (op.vertical K K'))
    (op.exists_isTopUnit (op.vacuum D)).choose.symm
    (map_inv_boundary _ ht.1 ht.2.1).1 (map_inv_boundary _ ht.1 ht.2.1).2 W hW
  exact ⟨c, h₂, h₁⟩

/-- A right whisker of a vertical composite is the composite of the whiskers. -/
def dewhiskerRight {D D₂ D₃ : Defect A B} (H : DefectSector D D₂) (H' : DefectSector D₂ D₃)
    {E : Defect B C} (c₀ : op.VacuumPresentation D₂ E) :
    (⟨A, C, _, _, op.whiskerRight (op.vertical H H') E⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)⟩ :=
  (exists_isInterchangeIso (op.rightFusion H E) (op.rightFusion H' E)
    (exists_dewhiskerRightFusion H H' E).choose c₀).choose

/-- A left whisker of a vertical composite is the composite of the whiskers. -/
def dewhiskerLeft {D : Defect A B} {E E₂ E₃ : Defect B C} (K : DefectSector E E₂)
    (K' : DefectSector E₂ E₃) (c₀ : op.VacuumPresentation D E₂) :
    (⟨A, C, _, _, op.whiskerLeft D (op.vertical K K')⟩ : SectorObj) ≅
      ⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K')⟩ :=
  (exists_isInterchangeIso (op.leftFusion D K) (op.leftFusion D K')
    (exists_dewhiskerLeftFusion D K K').choose c₀).choose

/-- The right isomorphism lies over the identities of the composite defects. -/
theorem dewhiskerRight_boundary {D D₂ D₃ : Defect A B} (H : DefectSector D D₂)
    (H' : DefectSector D₂ D₃) {E : Defect B C} (c₀ : op.VacuumPresentation D₂ E) :
    SectorObj.upperFunctor.map (dewhiskerRight H H' c₀).hom = 𝟙 _ ∧
      SectorObj.lowerFunctor.map (dewhiskerRight H H' c₀).hom = 𝟙 _ :=
  have h := (exists_isInterchangeIso (op.rightFusion H E) (op.rightFusion H' E)
    (exists_dewhiskerRightFusion H H' E).choose c₀).choose_spec
  ⟨h.1, h.2.1⟩

/-- The left isomorphism lies over the identities of the composite defects. -/
theorem dewhiskerLeft_boundary {D : Defect A B} {E E₂ E₃ : Defect B C} (K : DefectSector E E₂)
    (K' : DefectSector E₂ E₃) (c₀ : op.VacuumPresentation D E₂) :
    SectorObj.upperFunctor.map (dewhiskerLeft K K' c₀).hom = 𝟙 _ ∧
      SectorObj.lowerFunctor.map (dewhiskerLeft K K' c₀).hom = 𝟙 _ :=
  have h := (exists_isInterchangeIso (op.leftFusion D K) (op.leftFusion D K')
    (exists_dewhiskerLeftFusion D K K').choose c₀).choose_spec
  ⟨h.1, h.2.1⟩

/-- **The right isomorphism is natural.** -/
theorem dewhiskerRight_natural {D D₂ D₃ : Defect A B} {H : DefectSector D D₂}
    {H' : DefectSector D₂ D₃} {E : Defect B C} {Dt D₂t D₃t : Defect A' B'}
    {Ht : DefectSector Dt D₂t} {Ht' : DefectSector D₂t D₃t} {Et : Defect B' C'}
    {c₀ : op.VacuumPresentation D₂ E} {c₀t : op.VacuumPresentation D₂t Et}
    {f : SectorHom ⟨A, B, D, D₂, H⟩ ⟨A', B', Dt, D₂t, Ht⟩}
    {f' : SectorHom ⟨A, B, D₂, D₃, H'⟩ ⟨A', B', D₂t, D₃t, Ht'⟩}
    {d : DefectHom ⟨A, B, D₂⟩ ⟨A', B', D₂t⟩} {e : DefectHom ⟨B, C, E⟩ ⟨B', C', Et⟩}
    {κ : DefectHom ⟨A, C, op.comp D₂ E⟩ ⟨A', C', op.comp D₂t Et⟩}
    (hc : RespectsVacuumMaps c₀ c₀t d e κ) (hf' : SectorObj.upperFunctor.map f' = d)
    {fV : SectorHom ⟨A, B, D, D₃, op.vertical H H'⟩ ⟨A', B', Dt, D₃t, op.vertical Ht Ht'⟩}
    {fL : SectorHom ⟨A, C, _, _, op.whiskerRight H E⟩ ⟨A', C', _, _, op.whiskerRight Ht Et⟩}
    {fL' : SectorHom ⟨A, C, _, _, op.whiskerRight H' E⟩ ⟨A', C', _, _, op.whiskerRight Ht' Et⟩}
    (hfL' : SectorObj.upperFunctor.map fL' = κ) (vV : op.IsVerticalValue f f' fV.toCLM)
    (vL : IsHorizontalValue (op.rightFusion H E) (op.rightFusion Ht Et) f
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e) fL.toCLM)
    (vL' : IsHorizontalValue (op.rightFusion H' E) (op.rightFusion Ht' Et) f'
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e) fL'.toCLM)
    {fY : (⟨A, C, _, _, op.whiskerRight (op.vertical H H') E⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.whiskerRight (op.vertical Ht Ht') Et⟩}
    {fX : (⟨A, C, _, _, op.vertical (op.whiskerRight H E) (op.whiskerRight H' E)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.vertical (op.whiskerRight Ht Et) (op.whiskerRight Ht' Et)⟩}
    (vY : IsHorizontalValue (op.rightFusion (op.vertical H H') E)
      (op.rightFusion (op.vertical Ht Ht') Et) fV
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e) (SectorHom.toCLM fY))
    (vX : op.IsVerticalValue fL fL' (SectorHom.toCLM fX))
    (hu : SectorObj.upperFunctor.map fY = SectorObj.upperFunctor.map fX)
    (hl : SectorObj.lowerFunctor.map fY = SectorObj.lowerFunctor.map fX) :
    fY ≫ (dewhiskerRight Ht Ht' c₀t).hom = (dewhiskerRight H H' c₀).hom ≫ fX := by
  let v : SectorHom ⟨B, C, E, E, op.vacuum E⟩ ⟨B', C', Et, Et, op.vacuum Et⟩ :=
    op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e
  obtain ⟨hvu, hvl⟩ := op.vacuumFunctor_map_boundary (X := ⟨B, C, E⟩) (Y := ⟨B', C', Et⟩) e
  have ht := (op.exists_isTopUnit (op.vacuum E)).choose_spec
  have ht' := (op.exists_isTopUnit (op.vacuum Et)).choose_spec
  obtain ⟨fW, hW₁, -, vW, hW⟩ := ht.exists_value ht' v hvu
  obtain ⟨h₁, -⟩ := (exists_dewhiskerRightFusion H H' E).choose_spec
  obtain ⟨-, h₂⟩ := (exists_dewhiskerRightFusion Ht Ht' Et).choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.natural
    (exists_isInterchangeIso _ _ _ c₀t).choose_spec hc hf' hvl hvu hW₁ hfL'
    vV vW vL vL' vX ?_ hu hl
  have h := isHorizontalValue_comp (isHorizontalValue_comp h₁ vY) h₂
  rw [show ((SectorHom.id _).comp fV).comp (SectorHom.id _) = fV from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl,
    show (SectorHom.comp (SectorHom.comp (op.exists_isTopUnit (op.vacuum E)).choose.hom v)
      (op.exists_isTopUnit (op.vacuum Et)).choose.inv) = fW from
        (Category.assoc _ _ _).trans hW] at h
  exact h

/-- **The left isomorphism is natural.** -/
theorem dewhiskerLeft_natural {D : Defect A B} {E E₂ E₃ : Defect B C} {K : DefectSector E E₂}
    {K' : DefectSector E₂ E₃} {Dt : Defect A' B'} {Et E₂t E₃t : Defect B' C'}
    {Kt : DefectSector Et E₂t} {Kt' : DefectSector E₂t E₃t}
    {c₀ : op.VacuumPresentation D E₂} {c₀t : op.VacuumPresentation Dt E₂t}
    {g : SectorHom ⟨B, C, E, E₂, K⟩ ⟨B', C', Et, E₂t, Kt⟩}
    {g' : SectorHom ⟨B, C, E₂, E₃, K'⟩ ⟨B', C', E₂t, E₃t, Kt'⟩}
    {d : DefectHom ⟨A, B, D⟩ ⟨A', B', Dt⟩} {e : DefectHom ⟨B, C, E₂⟩ ⟨B', C', E₂t⟩}
    {κ : DefectHom ⟨A, C, op.comp D E₂⟩ ⟨A', C', op.comp Dt E₂t⟩}
    (hc : RespectsVacuumMaps c₀ c₀t d e κ) (hg : SectorObj.lowerFunctor.map g = e)
    (hg' : SectorObj.upperFunctor.map g' = e)
    {fW : SectorHom ⟨B, C, E, E₃, op.vertical K K'⟩ ⟨B', C', Et, E₃t, op.vertical Kt Kt'⟩}
    {fL : SectorHom ⟨A, C, _, _, op.whiskerLeft D K⟩ ⟨A', C', _, _, op.whiskerLeft Dt Kt⟩}
    {fL' : SectorHom ⟨A, C, _, _, op.whiskerLeft D K'⟩ ⟨A', C', _, _, op.whiskerLeft Dt Kt'⟩}
    (hfW : fW.src = g.src) (hfL' : SectorObj.upperFunctor.map fL' = κ)
    (vW : op.IsVerticalValue g g' fW.toCLM)
    (vL : IsHorizontalValue (op.leftFusion D K) (op.leftFusion Dt Kt)
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) d) g fL.toCLM)
    (vL' : IsHorizontalValue (op.leftFusion D K') (op.leftFusion Dt Kt')
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) d) g' fL'.toCLM)
    {fY : (⟨A, C, _, _, op.whiskerLeft D (op.vertical K K')⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.whiskerLeft Dt (op.vertical Kt Kt')⟩}
    {fX : (⟨A, C, _, _, op.vertical (op.whiskerLeft D K) (op.whiskerLeft D K')⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.vertical (op.whiskerLeft Dt Kt) (op.whiskerLeft Dt Kt')⟩}
    (vY : IsHorizontalValue (op.leftFusion D (op.vertical K K'))
      (op.leftFusion Dt (op.vertical Kt Kt'))
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) d) fW (SectorHom.toCLM fY))
    (vX : op.IsVerticalValue fL fL' (SectorHom.toCLM fX))
    (hu : SectorObj.upperFunctor.map fY = SectorObj.upperFunctor.map fX)
    (hl : SectorObj.lowerFunctor.map fY = SectorObj.lowerFunctor.map fX) :
    fY ≫ (dewhiskerLeft Kt Kt' c₀t).hom = (dewhiskerLeft K K' c₀).hom ≫ fX := by
  let v : SectorHom ⟨A, B, D, D, op.vacuum D⟩ ⟨A', B', Dt, Dt, op.vacuum Dt⟩ :=
    op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) d
  obtain ⟨hvu, hvl⟩ := op.vacuumFunctor_map_boundary (X := ⟨A, B, D⟩) (Y := ⟨A', B', Dt⟩) d
  have ht := (op.exists_isTopUnit (op.vacuum D)).choose_spec
  have ht' := (op.exists_isTopUnit (op.vacuum Dt)).choose_spec
  obtain ⟨fV, -, -, vV, hV⟩ := ht.exists_value ht' v hvu
  obtain ⟨h₁, -⟩ := (exists_dewhiskerLeftFusion D K K').choose_spec
  obtain ⟨-, h₂⟩ := (exists_dewhiskerLeftFusion Dt Kt Kt').choose_spec
  refine (exists_isInterchangeIso _ _ _ c₀).choose_spec.natural
    (exists_isInterchangeIso _ _ _ c₀t).choose_spec hc hvu hg hg' hfW hfL'
    vV vW vL vL' vX ?_ hu hl
  have h := isHorizontalValue_comp (isHorizontalValue_comp h₁ vY) h₂
  rw [show (SectorHom.comp (SectorHom.comp (op.exists_isTopUnit (op.vacuum D)).choose.hom v)
      (op.exists_isTopUnit (op.vacuum Dt)).choose.inv) = fV from
        (Category.assoc _ _ _).trans hV,
    show ((SectorHom.id _).comp fW).comp (SectorHom.id _) = fW from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl] at h
  exact h

end Operations

end FieldTheoryResults.ConformalNets

end

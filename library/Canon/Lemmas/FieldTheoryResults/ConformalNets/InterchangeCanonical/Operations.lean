/-
The canonical interchange as an isomorphism of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Natural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The interchange as an isomorphism of sectors

For chosen fusions and vacuum sectors, and a presentation of the vacuum sector of a composite
defect by the two vacuum sectors, the canonical interchange is an isomorphism of sectors over the
identities, from a horizontal fusion of two vertical composites to the vertical composite of two
horizontal fusions. It commutes with the values of both fusions on morphisms for which the
presentations are natural.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso`: the interchange of chosen fusions.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_isInterchangeIso`: it exists.
* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.unique`: it is the only one.
* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.natural`: it is natural.
* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.eq_of_value`: it does not see morphisms
  over the identities that carry the identities of the fused sectors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable {op : Operations} {A B C : FiniteNet} {D₁ E₁ G₁ : Defect A B} {D₂ E₂ G₂ : Defect B C}
  {H : DefectSector D₁ E₁} {H' : DefectSector E₁ G₁} {K : DefectSector D₂ E₂}
  {K' : DefectSector E₂ G₂} {L : DefectSector (op.comp D₁ D₂) (op.comp E₁ E₂)}
  {L' : DefectSector (op.comp E₁ E₂) (op.comp G₁ G₂)}
  {Y : DefectSector (op.comp D₁ D₂) (op.comp G₁ G₂)}

/-- `e` is the interchange: the identity on the two composite defects, and the canonical
interchange of the chosen fusions over the presentation `c₀`. -/
def IsInterchangeIso
    (cL : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion E₁ E₂) H.sector K.sector
      L.sector)
    (cL' : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion G₁ G₂) H'.sector K'.sector
      L'.sector)
    (cY : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion G₁ G₂)
      (op.vertical H H').sector (op.vertical K K').sector Y.sector)
    (c₀ : op.VacuumPresentation E₁ E₂)
    (e : (⟨A, C, _, _, Y⟩ : SectorObj) ≅ ⟨A, C, _, _, op.vertical L L'⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, C, op.comp D₁ D₂⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, C, op.comp G₁ G₂⟩ : DefectObj) ∧
    ∃ U, IsInterchange (op.verticalFusion H H') (op.verticalFusion K K') cL cL'
      (op.verticalFusion L L') cY c₀ (op.vacuumIso E₁) (op.vacuumIso E₂)
      (op.vacuumIso (op.comp E₁ E₂)) U ∧ ∀ v, SectorHom.toCLM e.hom v = U v

/-- A chosen vacuum sector is a vacuum sector. -/
theorem isVacuum_vacuum (op : Operations) (D : Defect A B) : (op.vacuum D).sector.IsVacuum :=
  ⟨op.standard D, op.vacuumIso D, op.isBimoduleUnitary_vacuumIso D⟩

variable
  {cL : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion E₁ E₂) H.sector K.sector
    L.sector}
  {cL' : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion G₁ G₂) H'.sector K'.sector
    L'.sector}
  {cY : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion G₁ G₂)
    (op.vertical H H').sector (op.vertical K K').sector Y.sector}
  {c₀ : op.VacuumPresentation E₁ E₂}

/-- **The interchange exists.** -/
theorem exists_isInterchangeIso
    (cL : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion E₁ E₂) H.sector K.sector
      L.sector)
    (cL' : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion G₁ G₂) H'.sector K'.sector
      L'.sector)
    (cY : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion G₁ G₂)
      (op.vertical H H').sector (op.vertical K K').sector Y.sector)
    (c₀ : op.VacuumPresentation E₁ E₂) : ∃ e, IsInterchangeIso cL cL' cY c₀ e := by
  obtain ⟨U, hU⟩ := exists_isInterchange (cV := op.verticalFusion H H')
    (cW := op.verticalFusion K K') (cL := cL) (cL' := cL') (cX := op.verticalFusion L L')
    (cY := cY) (c₀ := c₀) B.isConformal E₁.isDefect E₂.isDefect (op.isVacuum_vacuum E₁)
    (op.isVacuum_vacuum E₂) (op.isBimoduleUnitary_vacuumIso E₁)
    (op.isBimoduleUnitary_vacuumIso E₂) (op.isBimoduleUnitary_vacuumIso _)
  obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_sectorIso U (hU.isBimoduleUnitary B.isConformal E₁.isDefect
    E₂.isDefect (op.isVacuum_vacuum E₁) (op.isVacuum_vacuum E₂)
    (op.isBimoduleUnitary_vacuumIso E₁) (op.isBimoduleUnitary_vacuumIso E₂)
    (op.isBimoduleUnitary_vacuumIso _))
  exact ⟨e, h₁, h₂, U, hU, h₃⟩

/-- The interchange is the only one. -/
theorem IsInterchangeIso.unique {e e'} (h : IsInterchangeIso cL cL' cY c₀ e)
    (h' : IsInterchangeIso cL cL' cY c₀ e') : e = e' := by
  obtain ⟨h₁, h₂, U, hU, hv⟩ := h
  obtain ⟨h₁', h₂', U', hU', hv'⟩ := h'
  obtain rfl := hU.unique B.isConformal E₁.isDefect E₂.isDefect (op.isVacuum_vacuum E₁)
    (op.isVacuum_vacuum E₂) (op.isBimoduleUnitary_vacuumIso E₁)
    (op.isBimoduleUnitary_vacuumIso E₂) (op.isBimoduleUnitary_vacuumIso _) hU'
  exact Iso.ext (sectorHom_eq (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
    fun v => (hv v).trans (hv' v).symm)

variable {At Bt Ct : FiniteNet} {D₁t E₁t G₁t : Defect At Bt} {D₂t E₂t G₂t : Defect Bt Ct}
  {Ht : DefectSector D₁t E₁t} {Ht' : DefectSector E₁t G₁t} {Kt : DefectSector D₂t E₂t}
  {Kt' : DefectSector E₂t G₂t} {Lt : DefectSector (op.comp D₁t D₂t) (op.comp E₁t E₂t)}
  {Lt' : DefectSector (op.comp E₁t E₂t) (op.comp G₁t G₂t)}
  {Yt : DefectSector (op.comp D₁t D₂t) (op.comp G₁t G₂t)}
  {cLt : HorizontalFusion (op.middle Bt) (op.fusion D₁t D₂t) (op.fusion E₁t E₂t) Ht.sector
    Kt.sector Lt.sector}
  {cLt' : HorizontalFusion (op.middle Bt) (op.fusion E₁t E₂t) (op.fusion G₁t G₂t) Ht'.sector
    Kt'.sector Lt'.sector}
  {cYt : HorizontalFusion (op.middle Bt) (op.fusion D₁t D₂t) (op.fusion G₁t G₂t)
    (op.vertical Ht Ht').sector (op.vertical Kt Kt').sector Yt.sector}
  {c₀t : op.VacuumPresentation E₁t E₂t}

/-- A map into a vacuum sector that commutes with the continued upper half pulls back along the
maps of an isomorphism to such a map. -/
theorem exists_comp_vacuumMap_eq {X : DefectSector E₁ G₁} {Xt : DefectSector E₁t G₁t}
    {ε : DefectHom ⟨A, B, E₁⟩ ⟨At, Bt, E₁t⟩}
    {f : SectorHom ⟨A, B, E₁, G₁, X⟩ ⟨At, Bt, E₁t, G₁t, Xt⟩}
    (hf : SectorObj.upperFunctor.map f = ε)
    (a : Xt.sector.space →L[ℂ] (op.vacuum E₁t).sector.space) :
    ∃ b : X.sector.space →L[ℂ] (op.vacuum E₁).sector.space,
      a ∘L f.toCLM =
        SectorHom.toCLM (op.vacuumFunctor.map (X := ⟨A, B, E₁⟩) (Y := ⟨At, Bt, E₁t⟩) ε) ∘L b ∧
      ∀ I h, (∀ z, a ∘L Xt.sector.upper I h z = (op.vacuum E₁t).sector.upper I h z ∘L a) →
        ∀ z, b ∘L X.sector.upper I h z = (op.vacuum E₁).sector.upper I h z ∘L b := by
  let v := op.vacuumFunctor.map (X := ⟨A, B, E₁⟩) (Y := ⟨At, Bt, E₁t⟩) ε
  have : IsIso (C := DefectObj) (X := ⟨A, B, E₁⟩) (Y := ⟨At, Bt, E₁t⟩) ε :=
    IsGroupoid.all_isIso _
  let i := op.vacuumFunctor.map (inv (C := DefectObj) (X := ⟨A, B, E₁⟩) (Y := ⟨At, Bt, E₁t⟩) ε)
  have hvi : v ≫ i = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hiv : i ≫ v = 𝟙 _ := by
    rw [← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hv₁ : ∀ w, SectorHom.toCLM i (SectorHom.toCLM v w) = w :=
    DFunLike.congr_fun (congrArg SectorHom.toCLM hvi)
  have hv₂ : ∀ w, SectorHom.toCLM v (SectorHom.toCLM i w) = w :=
    DFunLike.congr_fun (congrArg SectorHom.toCLM hiv)
  have hσ : ∀ I z, v.upper.hom I z = f.upper.hom I z := fun I z =>
    congrArg (fun q : DefectHom _ _ => q.iso.hom I z)
      ((op.vacuumFunctor_map_boundary (X := ⟨A, B, E₁⟩) (Y := ⟨At, Bt, E₁t⟩) ε).1.trans hf.symm)
  refine ⟨SectorHom.toCLM i ∘L a ∘L f.toCLM,
    ContinuousLinearMap.ext fun w => (hv₂ (a (f.toCLM w))).symm, fun I h ha z =>
    ContinuousLinearMap.ext fun w => ?_⟩
  show SectorHom.toCLM i (a (f.toCLM (X.sector.upper I h z w))) =
    (op.vacuum E₁).sector.upper I h z (SectorHom.toCLM i (a (f.toCLM w)))
  refine Eq.trans (congrArg (fun u => SectorHom.toCLM i (a u))
    (DFunLike.congr_fun (f.comm_upper I h z) w)) ?_
  refine Eq.trans (congrArg (SectorHom.toCLM i)
    (DFunLike.congr_fun (ha (f.upper.hom I z)) (f.toCLM w))) ?_
  show SectorHom.toCLM i
    ((op.vacuum E₁t).sector.upper I h (f.upper.hom I z) (a (f.toCLM w))) = _
  rw [← hσ I z]
  conv_lhs => rw [← hv₂ (a (f.toCLM w))]
  exact (congrArg (SectorHom.toCLM i)
    (DFunLike.congr_fun (v.comm_upper I h z) _).symm).trans (hv₁ _)

/-- **The interchange is natural**: it commutes with the values of the two fusions on morphisms
of the four sectors over which the presentations respect the maps of vacuum sectors. -/
theorem IsInterchangeIso.natural {e et} (h : IsInterchangeIso cL cL' cY c₀ e)
    (ht : IsInterchangeIso cLt cLt' cYt c₀t et)
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨At, Bt, D₁t, E₁t, Ht⟩}
    {f' : SectorHom ⟨A, B, E₁, G₁, H'⟩ ⟨At, Bt, E₁t, G₁t, Ht'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨Bt, Ct, D₂t, E₂t, Kt⟩}
    {g' : SectorHom ⟨B, C, E₂, G₂, K'⟩ ⟨Bt, Ct, E₂t, G₂t, Kt'⟩}
    {ε₁ : DefectHom ⟨A, B, E₁⟩ ⟨At, Bt, E₁t⟩} {ε₂ : DefectHom ⟨B, C, E₂⟩ ⟨Bt, Ct, E₂t⟩}
    {κ : DefectHom ⟨A, C, op.comp E₁ E₂⟩ ⟨At, Ct, op.comp E₁t E₂t⟩}
    (hc : RespectsVacuumMaps c₀ c₀t ε₁ ε₂ κ) (hf' : SectorObj.upperFunctor.map f' = ε₁)
    (hg : SectorObj.lowerFunctor.map g = ε₂) (hg' : SectorObj.upperFunctor.map g' = ε₂)
    {fV : SectorHom ⟨A, B, D₁, G₁, op.vertical H H'⟩ ⟨At, Bt, D₁t, G₁t, op.vertical Ht Ht'⟩}
    {fW : SectorHom ⟨B, C, D₂, G₂, op.vertical K K'⟩ ⟨Bt, Ct, D₂t, G₂t, op.vertical Kt Kt'⟩}
    {fL : SectorHom ⟨A, C, op.comp D₁ D₂, op.comp E₁ E₂, L⟩
      ⟨At, Ct, op.comp D₁t D₂t, op.comp E₁t E₂t, Lt⟩}
    {fL' : SectorHom ⟨A, C, op.comp E₁ E₂, op.comp G₁ G₂, L'⟩
      ⟨At, Ct, op.comp E₁t E₂t, op.comp G₁t G₂t, Lt'⟩}
    {fX : (⟨A, C, op.comp D₁ D₂, op.comp G₁ G₂, op.vertical L L'⟩ : SectorObj) ⟶
      ⟨At, Ct, op.comp D₁t D₂t, op.comp G₁t G₂t, op.vertical Lt Lt'⟩}
    {fY : (⟨A, C, op.comp D₁ D₂, op.comp G₁ G₂, Y⟩ : SectorObj) ⟶
      ⟨At, Ct, op.comp D₁t D₂t, op.comp G₁t G₂t, Yt⟩}
    (hfW : fW.src = g.src) (hfL' : SectorObj.upperFunctor.map fL' = κ)
    (vV : op.IsVerticalValue f f' fV.toCLM) (vW : op.IsVerticalValue g g' fW.toCLM)
    (vL : IsHorizontalValue cL cLt f g fL.toCLM) (vL' : IsHorizontalValue cL' cLt' f' g' fL'.toCLM)
    (vX : op.IsVerticalValue fL fL' (SectorHom.toCLM fX))
    (vY : IsHorizontalValue cY cYt fV fW (SectorHom.toCLM fY))
    (hu : SectorObj.upperFunctor.map fY = SectorObj.upperFunctor.map fX)
    (hl : SectorObj.lowerFunctor.map fY = SectorObj.lowerFunctor.map fX) :
    fY ≫ et.hom = e.hom ≫ fX := by
  obtain ⟨h₁, h₂, U, hU, hv⟩ := h
  obtain ⟨h₁', h₂', Ut, hUt, hvt⟩ := ht
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [Functor.map_comp, Functor.map_comp, h₁, h₁', hu]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, h₂, h₂', hl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- the canonical unitaries in the six values are those of the four middle algebras
  have hgs : g'.src = g.src :=
    (congrArg DefectHom.src hg' :).trans (congrArg DefectHom.src hg :).symm
  have hv₂ := op.vacuumFunctor_map_boundary (X := ⟨B, C, E₂⟩) (Y := ⟨Bt, Ct, E₂t⟩) ε₂
  have hs₂ : (op.vacuumFunctor.map (X := ⟨B, C, E₂⟩) (Y := ⟨Bt, Ct, E₂t⟩) ε₂).src = g.src :=
    (congrArg DefectHom.src hv₂.1 :).trans (congrArg DefectHom.src hg :).symm
  obtain ⟨Z, vL⟩ := vL
  obtain ⟨Z', vL'⟩ := vL'
  obtain ⟨Z'', vY⟩ := vY
  obtain ⟨Z₀', hc⟩ := hc
  rw [hgs] at vL'
  rw [hfW] at vY
  rw [hs₂] at hc
  obtain rfl := vL'.isCanonicalUnitary.unique (g.src.bijective _) vL.isCanonicalUnitary
  obtain rfl := vY.isCanonicalUnitary.unique (g.src.bijective _) vL.isCanonicalUnitary
  obtain rfl := hc.isCanonicalUnitary.unique (g.src.bijective _) vL.isCanonicalUnitary
  obtain ⟨Z₁, vV⟩ := vV
  obtain ⟨Z₂, vW⟩ := vW
  obtain ⟨Z₀, vX⟩ := vX
  have hZ₁ := vV.isCanonicalUnitary
  have hZ₂ := vW.isCanonicalUnitary
  have hZ₀ := vX.isCanonicalUnitary
  obtain ⟨W₁, hW₁, he₁⟩ := (op.isVacuumMap_vacuumFunctor (X := ⟨A, B, E₁⟩)
    (Y := ⟨At, Bt, E₁t⟩) ε₁).exists_isCanonicalUnitary
  obtain ⟨W₂, hW₂, he₂⟩ := (op.isVacuumMap_vacuumFunctor (X := ⟨B, C, E₂⟩)
    (Y := ⟨Bt, Ct, E₂t⟩) ε₂).exists_isCanonicalUnitary
  obtain ⟨W₀, hW₀, he₀⟩ := (op.isVacuumMap_vacuumFunctor (X := ⟨A, C, op.comp E₁ E₂⟩)
    (Y := ⟨At, Ct, op.comp E₁t E₂t⟩) κ).exists_isCanonicalUnitary
  rw [show f'.upper.hom BiInterval.standard = ε₁.iso.hom BiInterval.standard from
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) hf'] at hZ₁
  rw [show g'.upper.hom BiInterval.standard = ε₂.iso.hom BiInterval.standard from
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) hg'] at hZ₂
  rw [show fL'.upper.hom BiInterval.standard = κ.iso.hom BiInterval.standard from
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard) hfL'] at hZ₀
  obtain rfl := hW₁.unique (ε₁.iso.bijective _) hZ₁
  obtain rfl := hW₂.unique (ε₂.iso.bijective _) hZ₂
  obtain rfl := hW₀.unique (κ.iso.bijective _) hZ₀
  show SectorHom.toCLM et.hom (SectorHom.toCLM fY v) = SectorHom.toCLM fX (SectorHom.toCLM e.hom v)
  rw [hvt, hv]
  refine hU.natural B.isConformal Bt.isConformal E₁t.isDefect E₂t.isDefect (op.isVacuum_vacuum E₁t)
    (op.isVacuum_vacuum E₂t) (op.isBimoduleUnitary_vacuumIso E₁)
    (op.isBimoduleUnitary_vacuumIso E₂) (op.isBimoduleUnitary_vacuumIso _)
    (op.isBimoduleUnitary_vacuumIso E₁t) (op.isBimoduleUnitary_vacuumIso E₂t)
    (op.isBimoduleUnitary_vacuumIso _) hUt he₁ he₂ he₀ hc vV vW vL vL' vX vY
    (fun a ha => ?_) (fun b hb => ?_) v
  · obtain ⟨b, hb, hb'⟩ := exists_comp_vacuumMap_eq hf' a
    exact ⟨b, hb' _ _ ha, hb⟩
  · obtain ⟨a, ha, ha'⟩ := exists_comp_vacuumMap_eq hg' b
    exact ⟨a, ha' _ _ hb, ha⟩

/-- A presentation respects the identities. -/
theorem respectsVacuumMaps_id {D : Defect A B} {E : Defect B C} (c : op.VacuumPresentation D E) :
    RespectsVacuumMaps c c (𝟙 (⟨A, B, D⟩ : DefectObj)) (𝟙 (⟨B, C, E⟩ : DefectObj))
      (𝟙 (⟨A, C, op.comp D E⟩ : DefectObj)) := by
  rw [RespectsVacuumMaps, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  exact isHorizontalValue_id c

/-- Two interchanges over one presentation are equal when morphisms over the identities of the
middle defects carry the identities of the three fused sectors. -/
theorem IsInterchangeIso.eq_of_value {J : DefectSector D₁ E₁} {J' : DefectSector E₁ G₁}
    {M : DefectSector D₂ E₂} {M' : DefectSector E₂ G₂}
    {dL : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion E₁ E₂) J.sector M.sector
      L.sector}
    {dL' : HorizontalFusion (op.middle B) (op.fusion E₁ E₂) (op.fusion G₁ G₂) J'.sector M'.sector
      L'.sector}
    {dY : HorizontalFusion (op.middle B) (op.fusion D₁ D₂) (op.fusion G₁ G₂)
      (op.vertical J J').sector (op.vertical M M').sector Y.sector}
    {e et} (h : IsInterchangeIso cL cL' cY c₀ e) (ht : IsInterchangeIso dL dL' dY c₀ et)
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A, B, D₁, E₁, J⟩}
    {f' : SectorHom ⟨A, B, E₁, G₁, H'⟩ ⟨A, B, E₁, G₁, J'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B, C, D₂, E₂, M⟩}
    {g' : SectorHom ⟨B, C, E₂, G₂, K'⟩ ⟨B, C, E₂, G₂, M'⟩}
    (hf' : SectorObj.upperFunctor.map f' = 𝟙 (⟨A, B, E₁⟩ : DefectObj))
    (hg : SectorObj.lowerFunctor.map g = 𝟙 (⟨B, C, E₂⟩ : DefectObj))
    (hg' : SectorObj.upperFunctor.map g' = 𝟙 (⟨B, C, E₂⟩ : DefectObj))
    {fV : SectorHom ⟨A, B, D₁, G₁, op.vertical H H'⟩ ⟨A, B, D₁, G₁, op.vertical J J'⟩}
    {fW : SectorHom ⟨B, C, D₂, G₂, op.vertical K K'⟩ ⟨B, C, D₂, G₂, op.vertical M M'⟩}
    (hfW : fW.src = NetIso.id B.net)
    (vV : op.IsVerticalValue f f' fV.toCLM) (vW : op.IsVerticalValue g g' fW.toCLM)
    (vL : IsHorizontalValue cL dL f g (ContinuousLinearMap.id ℂ _))
    (vL' : IsHorizontalValue cL' dL' f' g' (ContinuousLinearMap.id ℂ _))
    (vY : IsHorizontalValue cY dY fV fW (ContinuousLinearMap.id ℂ _)) : e = et := by
  have key := h.natural ht (ε₁ := 𝟙 (⟨A, B, E₁⟩ : DefectObj)) (ε₂ := 𝟙 (⟨B, C, E₂⟩ : DefectObj))
    (respectsVacuumMaps_id c₀) hf' hg hg' (fL := SectorHom.id _) (fL' := SectorHom.id _)
    (fX := 𝟙 _) (fY := 𝟙 _) (hfW.trans (congrArg DefectHom.src hg :).symm) rfl vV vW vL vL'
    op.isVerticalValue_id vY rfl rfl
  exact Iso.ext ((Category.comp_id _).symm.trans (key.symm.trans (Category.id_comp _)))

end Operations

end FieldTheoryResults.ConformalNets

end

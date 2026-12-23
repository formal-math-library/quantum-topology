/-
The unitors of vertical composition.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Quasi
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vertical

/-!
# The unitors of vertical composition

Connes fusion with a vacuum sector over its standard form is the other factor: `η ↦ U ⊠ η` on
top and `ξ v ↦ ξ ⊠ V v` below. Both are isomorphisms of sectors that are identities on the
defects, each is the only one with its formula, and both are natural for the values of the
vertical identity and of vertical composition.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit`,
  `FieldTheoryResults.ConformalNets.Operations.IsBottomUnit`: the two unitors.

## Main results

* `FieldTheoryResults.ConformalNets.exists_sectorIso`: a unitary of bimodules is an isomorphism of sectors.
* `FieldTheoryResults.ConformalNets.Operations.exists_isTopUnit`,
  `FieldTheoryResults.ConformalNets.Operations.exists_isBottomUnit`: they exist.
* `FieldTheoryResults.ConformalNets.Operations.IsTopUnit.natural`,
  `FieldTheoryResults.ConformalNets.Operations.IsBottomUnit.natural`: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A B A' B' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}

/-- A unitary of the bimodules of two sectors between the same defects is an isomorphism of
sectors over the identities of the nets and of the defects. -/
theorem exists_sectorIso {H K : DefectSector D E} (U : H.sector.space ≃ₗᵢ[ℂ] K.sector.space)
    (hU : IsBimoduleUnitary H.sector.toBimodule K.sector.toBimodule U) :
    ∃ e : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D, E, K⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
      (∀ v, SectorHom.toCLM e.hom v = U v) ∧ ∀ v, SectorHom.toCLM e.inv v = U.symm v := by
  obtain ⟨k, h₁, h₂, h₃, h₄, hk⟩ := exists_sectorHom_of_bimodule (H := ⟨A, B, D, E, H⟩)
    (K := ⟨A, B, D, E, K⟩) (DefectIsoOver.id D.net) (DefectIsoOver.id E.net)
    (U : H.sector.space →L[ℂ] K.sector.space)
    (fun x => ContinuousLinearMap.ext fun v => hU.1 x v)
    (fun y => ContinuousLinearMap.ext fun v => hU.2 y v)
  obtain ⟨l, l₁, l₂, l₃, l₄, hl⟩ := exists_sectorHom_of_bimodule (H := ⟨A, B, D, E, K⟩)
    (K := ⟨A, B, D, E, H⟩) (DefectIsoOver.id D.net) (DefectIsoOver.id E.net)
    (U.symm : K.sector.space →L[ℂ] H.sector.space)
    (fun x => ContinuousLinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := U.surjective v
      exact (congrArg U.symm (hU.1 x w).symm).trans ((U.symm_apply_apply _).trans
        (congrArg _ (U.symm_apply_apply w).symm)))
    (fun y => ContinuousLinearMap.ext fun v => by
      obtain ⟨w, rfl⟩ := U.surjective v
      exact (congrArg U.symm (hU.2 y w).symm).trans ((U.symm_apply_apply _).trans
        (congrArg _ (U.symm_apply_apply w).symm)))
  refine ⟨⟨k, l, ?_, ?_⟩, DefectHom.ext h₁ h₂ h₃, DefectHom.ext h₁ h₂ h₄, fun v => ?_,
    fun v => ?_⟩
  · exact SectorHom.ext (show k.src.comp l.src = _ by rw [h₁, l₁]; rfl)
      (show k.tgt.comp l.tgt = _ by rw [h₂, l₂]; rfl)
      (fun I x => show l.upper.hom I (k.upper.hom I x) = x by rw [h₃, l₃]; rfl)
      (fun I x => show l.lower.hom I (k.lower.hom I x) = x by rw [h₄, l₄]; rfl)
      (show l.toCLM ∘L k.toCLM = ContinuousLinearMap.id ℂ _ by
        rw [hk, hl]; exact ContinuousLinearMap.ext U.symm_apply_apply)
  · exact SectorHom.ext (show l.src.comp k.src = _ by rw [h₁, l₁]; rfl)
      (show l.tgt.comp k.tgt = _ by rw [h₂, l₂]; rfl)
      (fun I x => show k.upper.hom I (l.upper.hom I x) = x by rw [h₃, l₃]; rfl)
      (fun I x => show k.lower.hom I (l.lower.hom I x) = x by rw [h₄, l₄]; rfl)
      (show k.toCLM ∘L l.toCLM = ContinuousLinearMap.id ℂ _ by
        rw [hk, hl]; exact ContinuousLinearMap.ext U.apply_symm_apply)
  · exact DFunLike.congr_fun hk v
  · exact DFunLike.congr_fun hl v

namespace Operations

variable {O : Operations} {H : DefectSector D E} {H' : DefectSector D' E'}

/-- `e` is the upper unitor at `H`: the identity on the defects, and the top identity of Connes
fusion. -/
def IsTopUnit (O : Operations) (H : DefectSector D E)
    (e : (⟨A, B, D, E, O.vertical (O.vacuum D) H⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
    IsTopIdentity (Y := H.sector.toBimodule) (O.vacuumIso D)
      (O.verticalFusion (O.vacuum D) H).product (SectorHom.toCLM e.hom ∘L
        ((O.verticalFusion (O.vacuum D) H).iso :
          _ →L[ℂ] (O.vertical (O.vacuum D) H).sector.space))

/-- `e` is the lower unitor at `H`: the identity on the defects, and the bottom identity of Connes
fusion. -/
def IsBottomUnit (O : Operations) (H : DefectSector D E)
    (e : (⟨A, B, D, E, O.vertical H (O.vacuum E)⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
    IsBottomIdentity (X := H.sector.toBimodule) (O.vacuumIso E)
      (O.verticalFusion H (O.vacuum E)).product (SectorHom.toCLM e.hom ∘L
        ((O.verticalFusion H (O.vacuum E)).iso :
          _ →L[ℂ] (O.vertical H (O.vacuum E)).sector.space))

/-- **The upper unitor exists.** -/
theorem exists_isTopUnit (O : Operations) (H : DefectSector D E) : ∃ e, O.IsTopUnit H e := by
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso D
  let c := O.verticalFusion (O.vacuum D) H
  obtain ⟨Υ, hΥ⟩ := exists_isFirstUnit (X := (O.vacuum D).sector.toBimodule)
    (Y := H.sector.toBimodule) (U := O.vacuumIso D) hr c.product c.iso
  have h := fun n η => hΥ.intertwines hr c.isBimoduleUnitary (x := n) (n := n) (hl n) η
  obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_sectorIso (H := O.vertical (O.vacuum D) H) (K := H) Υ.symm
    ⟨fun x v => by
      obtain ⟨η, rfl⟩ := Υ.surjective v
      exact (congrArg Υ.symm (h x η).1.symm).trans ((Υ.symm_apply_apply _).trans
        (congrArg _ (Υ.symm_apply_apply η).symm)),
    fun y v => by
      obtain ⟨η, rfl⟩ := Υ.surjective v
      exact (congrArg Υ.symm ((h 1 η).2 y).symm).trans ((Υ.symm_apply_apply _).trans
        (congrArg _ (Υ.symm_apply_apply η).symm))⟩
  exact ⟨e, h₁, h₂, ⟨hl, hr⟩, fun ξ n η hξ => (h₃ _).trans ((congrArg Υ.symm
    (hΥ ξ n η fun v => (hξ v).symm).symm).trans (Υ.symm_apply_apply _))⟩

/-- **The lower unitor exists.** -/
theorem exists_isBottomUnit (O : Operations) (H : DefectSector D E) :
    ∃ e, O.IsBottomUnit H e := by
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso E
  let c := O.verticalFusion H (O.vacuum E)
  obtain ⟨Υ, hΥ⟩ := exists_isSecondUnit (X := H.sector.toBimodule)
    (Y := (O.vacuum E).sector.toBimodule) (V := O.vacuumIso E) hl c.product c.iso
  have h := fun n x => hΥ.intertwines c.isBimoduleUnitary (z := n) (n := n) (hr n) x
  obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_sectorIso (H := O.vertical H (O.vacuum E)) (K := H) Υ.symm
    ⟨fun x v => by
      obtain ⟨w, rfl⟩ := Υ.surjective v
      exact (congrArg Υ.symm ((h 1 w).2 x).symm).trans ((Υ.symm_apply_apply _).trans
        (congrArg _ (Υ.symm_apply_apply w).symm)),
    fun y v => by
      obtain ⟨w, rfl⟩ := Υ.surjective v
      exact (congrArg Υ.symm (h y w).1.symm).trans ((Υ.symm_apply_apply _).trans
        (congrArg _ (Υ.symm_apply_apply w).symm))⟩
  exact ⟨e, h₁, h₂, ⟨hl, hr⟩, fun ξ v => (h₃ _).trans ((congrArg Υ.symm (hΥ ξ v).symm).trans
    (Υ.symm_apply_apply _))⟩

/-- Morphisms of sectors with the same values on the two defects and the same operator are
equal. -/
theorem sectorHom_eq {X Y : SectorObj} {f g : X ⟶ Y}
    (hu : SectorObj.upperFunctor.map f = SectorObj.upperFunctor.map g)
    (hl : SectorObj.lowerFunctor.map f = SectorObj.lowerFunctor.map g)
    (h : ∀ v, SectorHom.toCLM f v = SectorHom.toCLM g v) : f = g :=
  SectorHom.ext (congrArg DefectHom.src hu :) (congrArg DefectHom.tgt hu :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hu :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hl :))
    (ContinuousLinearMap.ext h)

/-- The value of an isomorphism of sectors backwards is undone by its value. -/
theorem toCLM_hom_inv {X Y : SectorObj} (e : X ≅ Y) (v : Y.sector.sector.space) :
    SectorHom.toCLM e.hom (SectorHom.toCLM e.inv v) = v :=
  DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id) v

/-- Isomorphisms of sectors with the same values on the two defects and the same inverse operator
are equal. -/
theorem sectorIso_eq {X Y : SectorObj} {e e' : X ≅ Y}
    (hu : SectorObj.upperFunctor.map e.hom = SectorObj.upperFunctor.map e'.hom)
    (hl : SectorObj.lowerFunctor.map e.hom = SectorObj.lowerFunctor.map e'.hom)
    (h : ∀ v, SectorHom.toCLM e.inv v = SectorHom.toCLM e'.inv v) : e = e' := by
  refine Iso.ext (sectorHom_eq hu hl fun v => ?_)
  obtain ⟨w, rfl⟩ : ∃ w, SectorHom.toCLM e'.inv w = v :=
    ⟨_, DFunLike.congr_fun (congrArg SectorHom.toCLM e'.hom_inv_id) v⟩
  exact ((congrArg _ (h w).symm).trans (toCLM_hom_inv e w)).trans (toCLM_hom_inv e' w).symm

/-- A square over two isomorphisms that are identities on the defects commutes when the operators
intertwine the inverses. -/
theorem comp_hom_eq {X Y : DefectSector D E} {X' Y' : DefectSector D' E'}
    {e : (⟨A, B, D, E, X⟩ : SectorObj) ≅ ⟨A, B, D, E, Y⟩}
    {e' : (⟨A', B', D', E', X'⟩ : SectorObj) ≅ ⟨A', B', D', E', Y'⟩}
    (h₁ : SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (h₂ : SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj))
    (h₁' : SectorObj.upperFunctor.map e'.hom = 𝟙 (⟨A', B', D'⟩ : DefectObj))
    (h₂' : SectorObj.lowerFunctor.map e'.hom = 𝟙 (⟨A', B', E'⟩ : DefectObj))
    {k : (⟨A, B, D, E, X⟩ : SectorObj) ⟶ ⟨A', B', D', E', X'⟩}
    {f : (⟨A, B, D, E, Y⟩ : SectorObj) ⟶ ⟨A', B', D', E', Y'⟩}
    (hu : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map f)
    (hl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map f)
    (h : ∀ v, SectorHom.toCLM k (SectorHom.toCLM e.inv v) =
      SectorHom.toCLM e'.inv (SectorHom.toCLM f v)) : k ≫ e'.hom = e.hom ≫ f := by
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [Functor.map_comp, Functor.map_comp, h₁, h₁', hu]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, h₂, h₂', hl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · obtain ⟨w, rfl⟩ : ∃ w, SectorHom.toCLM e.inv w = v :=
      ⟨_, DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id) v⟩
    exact (congrArg _ (h w)).trans <| (toCLM_hom_inv e' _).trans
      (congrArg (SectorHom.toCLM f) (toCLM_hom_inv e w)).symm

/-- Backwards the upper unitor is `η ↦ U ⊠ η`. -/
theorem IsTopUnit.inv_apply {e} (h : O.IsTopUnit H e) :
    ∃ Υ, IsFirstUnit (X := (O.vacuum D).sector.toBimodule) (Y := H.sector.toBimodule)
      (O.vacuumIso D) (O.verticalFusion (O.vacuum D) H).product
      (O.verticalFusion (O.vacuum D) H).iso Υ ∧ ∀ η, SectorHom.toCLM e.inv η = Υ η := by
  have hr := (O.isBimoduleUnitary_vacuumIso D).2
  let c := O.verticalFusion (O.vacuum D) H
  obtain ⟨Υ, hΥ⟩ := exists_isFirstUnit (X := (O.vacuum D).sector.toBimodule)
    (Y := H.sector.toBimodule) (U := O.vacuumIso D) hr c.product c.iso
  refine ⟨Υ, hΥ, fun η => ?_⟩
  have h₁ : SectorHom.toCLM e.hom (Υ η) = η := by
    rw [hΥ.apply hr η]
    exact (h.2.2.map_tmul (unitVector _ hr) 1 η fun v =>
      congrArg (O.vacuumIso D) (DFunLike.congr_fun (map_one (O.standard D).rep) v).symm).trans
      (DFunLike.congr_fun (map_one H.sector.toBimodule.left) η)
  exact (congrArg (SectorHom.toCLM e.inv) h₁.symm).trans
    (DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id) (Υ η))

/-- Backwards the lower unitor is `ξ v ↦ ξ ⊠ V v`. -/
theorem IsBottomUnit.inv_apply {e} (h : O.IsBottomUnit H e) :
    ∃ Υ, IsSecondUnit (X := H.sector.toBimodule) (Y := (O.vacuum E).sector.toBimodule)
      (O.vacuumIso E) (O.verticalFusion H (O.vacuum E)).product
      (O.verticalFusion H (O.vacuum E)).iso Υ ∧ ∀ x, SectorHom.toCLM e.inv x = Υ x := by
  let c := O.verticalFusion H (O.vacuum E)
  obtain ⟨Υ, hΥ⟩ := exists_isSecondUnit (X := H.sector.toBimodule)
    (Y := (O.vacuum E).sector.toBimodule) (V := O.vacuumIso E)
    (O.isBimoduleUnitary_vacuumIso E).1 c.product c.iso
  refine ⟨Υ, hΥ, fun x => DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.standard E)
    (X := H.sector.toBimodule) (A := SectorHom.toCLM e.inv)
    (B := (Υ : H.sector.toBimodule.space →L[ℂ] (O.vertical H (O.vacuum E)).sector.space))
    fun ξ v => ?_) x⟩
  exact (congrArg (SectorHom.toCLM e.inv) (h.2.2.map_tmul ξ v).symm).trans
    ((DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id) _).trans (hΥ ξ v).symm)

/-- The upper unitor is the only one. -/
theorem IsTopUnit.unique {e e'} (h : O.IsTopUnit H e) (h' : O.IsTopUnit H e') : e = e' := by
  obtain ⟨Υ, hΥ, h₃⟩ := h.inv_apply
  obtain ⟨Υ', hΥ', h₃'⟩ := h'.inv_apply
  obtain rfl := hΥ.unique hΥ' (O.isBimoduleUnitary_vacuumIso D).2
  exact sectorIso_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm) fun v =>
    (h₃ v).trans (h₃' v).symm

/-- The lower unitor is the only one. -/
theorem IsBottomUnit.unique {e e'} (h : O.IsBottomUnit H e) (h' : O.IsBottomUnit H e') :
    e = e' := by
  obtain ⟨Υ, hΥ, h₃⟩ := h.inv_apply
  obtain ⟨Υ', hΥ', h₃'⟩ := h'.inv_apply
  obtain rfl := hΥ.unique hΥ'
  exact sectorIso_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm) fun v =>
    (h₃ v).trans (h₃' v).symm

/-- **The upper unitor is natural** for the values of the vertical identity and of vertical
composition. -/
theorem IsTopUnit.natural {e e'} (h : O.IsTopUnit H e) (h' : O.IsTopUnit H' e')
    (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    {g : SectorHom ⟨A, B, D, D, O.vacuum D⟩ ⟨A', B', D', D', O.vacuum D'⟩}
    (hg : O.IsVacuumValue (SectorObj.upperFunctor.map f) g.toCLM)
    {k : SectorHom ⟨A, B, D, E, O.vertical (O.vacuum D) H⟩
      ⟨A', B', D', E', O.vertical (O.vacuum D') H'⟩}
    (hu : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map f)
    (hl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map f)
    (hk : O.IsVerticalValue g f k.toCLM) : k ≫ e'.hom = e.hom ≫ f := by
  obtain ⟨Υ, hΥ, h₃⟩ := h.inv_apply
  obtain ⟨Υ', hΥ', h₃'⟩ := h'.inv_apply
  obtain ⟨h₁, h₂, -⟩ := h
  obtain ⟨h₁', h₂', -⟩ := h'
  obtain ⟨W, hW, hT⟩ := hg.exists_isCanonicalUnitary
  obtain ⟨W', hF⟩ := hk
  obtain rfl : W = W' := hW.unique (f.upper.bijective _) hF.isCanonicalUnitary
  have key : ∀ η, k.toCLM (Υ η) = Υ' (f.toCLM η) := hΥ.natural hΥ'
    (O.isBimoduleUnitary_vacuumIso D).2 (O.isBimoduleUnitary_vacuumIso D').2 hT hF
  exact comp_hom_eq h₁ h₂ h₁' h₂' hu hl fun η =>
    (congrArg k.toCLM (h₃ η)).trans ((key η).trans (h₃' _).symm)

/-- **The lower unitor is natural** for the values of the vertical identity and of vertical
composition. -/
theorem IsBottomUnit.natural {e e'} (h : O.IsBottomUnit H e) (h' : O.IsBottomUnit H' e')
    (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩)
    {g : SectorHom ⟨A, B, E, E, O.vacuum E⟩ ⟨A', B', E', E', O.vacuum E'⟩}
    (hg₁ : SectorObj.upperFunctor.map g = SectorObj.lowerFunctor.map f)
    (hg : O.IsVacuumValue (SectorObj.lowerFunctor.map f) g.toCLM)
    {k : SectorHom ⟨A, B, D, E, O.vertical H (O.vacuum E)⟩
      ⟨A', B', D', E', O.vertical H' (O.vacuum E')⟩}
    (hu : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map f)
    (hl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map f)
    (hk : O.IsVerticalValue f g k.toCLM) : k ≫ e'.hom = e.hom ≫ f := by
  obtain ⟨Υ, hΥ, h₃⟩ := h.inv_apply
  obtain ⟨Υ', hΥ', h₃'⟩ := h'.inv_apply
  obtain ⟨h₁, h₂, -⟩ := h
  obtain ⟨h₁', h₂', -⟩ := h'
  obtain ⟨(W : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard E').space), hW, hT⟩ :=
    hg.exists_isCanonicalUnitary
  obtain ⟨W', hF⟩ := hk
  have hW' := hF.isCanonicalUnitary
  have hσ : ∀ x, g.upper.hom BiInterval.standard x = f.lower.hom BiInterval.standard x := fun x =>
    congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x) hg₁
  obtain rfl : W = W' := hW.unique (f.lower.bijective _)
    ⟨fun x v => (hW'.1 x v).trans (congrArg (fun y => (O.standard E').rep y (W' v)) (hσ x)), hW'.2⟩
  exact comp_hom_eq h₁ h₂ h₁' h₂' hu hl fun v =>
    (congrArg k.toCLM (h₃ v)).trans ((hΥ.natural hΥ' hT hF v).trans (h₃' _).symm)

end Operations

end FieldTheoryResults.ConformalNets

end

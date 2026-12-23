/-
The coherence of vertical composition in the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Diagrams
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskeredCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerCoherence

/-!
# The axioms on vertical units and the vertical associator

At cells of nets the diagrams [D3-1] to [D3-6] are equations of the unitors and associators of
Connes fusion, with values of vertical composition and of the whiskers on isomorphisms over
identities and identities.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_vertMap_left`,
  `FieldTheoryResults.ConformalNets.Operations.exists_vertMap_right`: an isomorphism over identities
  composed with an identity.
* `FieldTheoryResults.ConformalNets.Operations.exists_whiskerRightMap_id`,
  `FieldTheoryResults.ConformalNets.Operations.exists_whiskerLeftMap_id`: one whiskered with an identity.
* `FieldTheoryResults.ConformalNets.LawfulChoices.verticalCoherence`: the axioms.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations) {A B C : FiniteNet}

/-- A morphism over the identities composed with an identity below. -/
theorem exists_vertMap_left {D E F : Defect A B} {H H' : DefectSector D E} (K : DefectSector E F)
    {f : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, H'⟩} (hu : upperFunctor.map f = 𝟙 _)
    (hl : lowerFunctor.map f = 𝟙 _) :
    ∃ w, let m := O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
          (H' := ⟨A, B, D, E, H'⟩) (K' := ⟨A, B, E, F, K⟩) rfl rfl f
          (SectorHom.id ⟨A, B, E, F, K⟩) w
      upperFunctor.map m = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
        lowerFunctor.map m = 𝟙 (⟨A, B, F⟩ : DefectObj) ∧
        O.IsVerticalValue f (SectorHom.id ⟨A, B, E, F, K⟩) (SectorHom.toCLM m) := by
  have w : lowerFunctor.map f ≫ eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) =
      eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) ≫
        upperFunctor.map (SectorHom.id ⟨A, B, E, F, K⟩) :=
    (congrArg (· ≫ eqToHom rfl) hl).trans ((Category.id_comp _).trans (Category.id_comp _).symm)
  obtain ⟨u, l, v⟩ := O.vertMap_spec f (SectorHom.id ⟨A, B, E, F, K⟩) w
  exact ⟨w, u.trans hu, l, v⟩

/-- A morphism over the identities composed with an identity above. -/
theorem exists_vertMap_right {D E F : Defect A B} (H : DefectSector D E) {K K' : DefectSector E F}
    {g : (⟨A, B, E, F, K⟩ : SectorObj) ⟶ ⟨A, B, E, F, K'⟩} (hu : upperFunctor.map g = 𝟙 _)
    (hl : lowerFunctor.map g = 𝟙 _) :
    ∃ w, let m := O.vertMap (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
          (H' := ⟨A, B, D, E, H⟩) (K' := ⟨A, B, E, F, K'⟩) rfl rfl
          (SectorHom.id ⟨A, B, D, E, H⟩) g w
      upperFunctor.map m = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
        lowerFunctor.map m = 𝟙 (⟨A, B, F⟩ : DefectObj) ∧
        O.IsVerticalValue (SectorHom.id ⟨A, B, D, E, H⟩) g (SectorHom.toCLM m) := by
  have w : lowerFunctor.map (SectorHom.id ⟨A, B, D, E, H⟩) ≫
        eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) =
      eqToHom (rfl : (⟨A, B, E⟩ : DefectObj) = ⟨A, B, E⟩) ≫ upperFunctor.map g :=
    ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (eqToHom rfl ≫ ·) hu).symm
  obtain ⟨u, l, v⟩ := O.vertMap_spec (SectorHom.id ⟨A, B, D, E, H⟩) g w
  exact ⟨w, u, l.trans hl, v⟩

/-- A morphism over the identities whiskered on the right with an identity. -/
theorem exists_whiskerRightMap_id {D D₂ : Defect A B} {H H' : DefectSector D D₂}
    {f : (⟨A, B, D, D₂, H⟩ : SectorObj) ⟶ ⟨A, B, D, D₂, H'⟩} (E : Defect B C)
    (hu : upperFunctor.map f = 𝟙 _) (hl : lowerFunctor.map f = 𝟙 _) :
    ∃ w, let m := O.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D, D₂, H'⟩)
          (Y := ⟨B, C, E⟩) (Y' := ⟨B, C, E⟩) rfl rfl f (𝟙 _) w
      upperFunctor.map m = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        lowerFunctor.map m = 𝟙 (⟨A, C, O.comp D₂ E⟩ : DefectObj) ∧
        IsHorizontalValue (O.rightFusion H E) (O.rightFusion H' E) f
          (SectorHom.id ⟨B, C, E, E, O.vacuum E⟩) (SectorHom.toCLM m) := by
  have w : f.tgt ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ DefectHom.src (𝟙 (⟨B, C, E⟩ : DefectObj)) :=
    (congrArg (· ≫ eqToHom rfl) (congrArg DefectHom.tgt hu :)).trans
      ((Category.id_comp _).trans (Category.id_comp _).symm)
  obtain ⟨h₁, h₂, h₃⟩ := O.whiskerRightMap_id_spec f E hu hl rfl w
  exact ⟨w, h₁.eq_id, h₂.eq_id, h₃⟩

/-- A morphism over the identities whiskered on the left with an identity. -/
theorem exists_whiskerLeftMap_id (D : Defect A B) {E E₂ : Defect B C} {K K' : DefectSector E E₂}
    {f : (⟨B, C, E, E₂, K⟩ : SectorObj) ⟶ ⟨B, C, E, E₂, K'⟩} (hu : upperFunctor.map f = 𝟙 _)
    (hl : lowerFunctor.map f = 𝟙 _) :
    ∃ w, let m := O.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) (H := ⟨B, C, E, E₂, K⟩)
          (H' := ⟨B, C, E, E₂, K'⟩) rfl rfl (𝟙 _) f w
      upperFunctor.map m = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        lowerFunctor.map m = 𝟙 (⟨A, C, O.comp D E₂⟩ : DefectObj) ∧
        IsHorizontalValue (O.leftFusion D K) (O.leftFusion D K')
          (SectorHom.id ⟨A, B, D, D, O.vacuum D⟩) f (SectorHom.toCLM m) := by
  have w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ f.src :=
    ((Category.id_comp _).trans (Category.comp_id _).symm).trans
      (congrArg (eqToHom rfl ≫ ·) (congrArg DefectHom.src hu :)).symm
  obtain ⟨h₁, h₂, h₃⟩ := O.whiskerLeftMap_id_spec D f hu hl rfl w
  exact ⟨w, h₁.eq_id, h₂.eq_id, h₃⟩

end Operations

namespace LawfulChoices

variable (C : LawfulChoices)

/-- **[D3-1]: at a vacuum sector the two unitors agree.** -/
theorem topEqBottom : Dicategory.Diagram.TopEqBottom C.transformations := by
  rintro ⟨A, B, D⟩
  exact agree_of_hom_eq (congrArg Iso.hom
    ((C.op.exists_isTopUnit (C.op.vacuum D)).choose_spec.eq_bottomUnit
      (C.op.exists_isBottomUnit (C.op.vacuum D)).choose_spec))

/-- **[D3-2]: the associator and a vacuum sector on top.** -/
theorem vassocTop : Dicategory.Diagram.VassocTop C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨A', B', E', F, K⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom (b := C.op.vertObj _) _ _).trans ?_)
  have ht := (C.op.exists_isTopUnit H).choose_spec
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_left K ht.1 ht.2.1
  exact (C.op.exists_isAssociatorIso (C.op.vacuum D) H K).choose_spec.comp_topUnit ht
    (C.op.exists_isTopUnit (C.op.vertical H K)).choose_spec u l v

/-- **[D3-2], the variant: the associator and a vacuum sector below.** -/
theorem vassocBottom : Dicategory.Diagram.VassocBottom C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨A', B', E', F, K⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom _ _).trans ?_)
  have hb := (C.op.exists_isBottomUnit K).choose_spec
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_right H hb.1 hb.2.1
  exact (C.op.exists_isAssociatorIso H K (C.op.vacuum F)).choose_spec.comp_bottomUnit hb
    (C.op.exists_isBottomUnit (C.op.vertical H K)).choose_spec u l v

/-- **[D3-3]: the triangle.** -/
theorem vassocMiddle : Dicategory.Diagram.VassocMiddle C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨A', B', E', F, K⟩ e
  cases e
  refine agree_of_hom_eq ((glue_hom _ _).trans ?_)
  have ht := (C.op.exists_isTopUnit K).choose_spec
  have hb := (C.op.exists_isBottomUnit H).choose_spec
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_right H ht.1 ht.2.1
  obtain ⟨w', u', l', v'⟩ := C.op.exists_vertMap_left K hb.1 hb.2.1
  exact (C.op.exists_isAssociatorIso H (C.op.vacuum E) K).choose_spec.triangle ht hb u l v u' l' v'

/-- **[D3-4]: the pentagon.** -/
theorem vassocPentagon : Dicategory.Diagram.VassocPentagon C.transformations := by
  rintro ⟨A, B, D, E, H⟩ ⟨A', B', E', F, K⟩ ⟨A'', B'', F', G, L⟩ ⟨A₃, B₃, G', N, T⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  have h₁ := (C.op.exists_isAssociatorIso H K L).choose_spec
  have h₃ := (C.op.exists_isAssociatorIso K L T).choose_spec
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_left T h₁.1 h₁.2.1
  obtain ⟨w', u', l', v'⟩ := C.op.exists_vertMap_right H h₃.1 h₃.2.1
  exact ((C.op.exists_isAssociatorIso (C.op.vertical H K) L T).choose_spec.pentagon
    (C.op.exists_isAssociatorIso H K (C.op.vertical L T)).choose_spec h₁
    (C.op.exists_isAssociatorIso H (C.op.vertical K L) T).choose_spec h₃ u l v u' l' v').symm

/-- **[D3-5]: a top unitor whiskered on the right.** -/
theorem dewhiskerRTop : Dicategory.Diagram.DewhiskerRTop C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨B', N, E⟩ e
  cases e
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans ?_)
  have ht := (C.op.exists_isTopUnit H).choose_spec
  have he := C.expandRight_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) rfl
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_left (C.op.whiskerRight H E) he.1 he.2
  obtain ⟨w', u', l', v'⟩ := C.op.exists_whiskerRightMap_id E ht.1 ht.2.1
  exact Operations.dewhiskerRight_comp_topUnit (C.presentation D E) ht
    (C.op.exists_isTopUnit (C.op.whiskerRight H E)).choose_spec u l v u' l' v'

/-- **[D3-5], the first variant: a bottom unitor whiskered on the right.** -/
theorem dewhiskerRBottom : Dicategory.Diagram.DewhiskerRBottom C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨B', N, E⟩ e
  cases e
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans ?_)
  have hb := (C.op.exists_isBottomUnit H).choose_spec
  have he := C.expandRight_boundary (X := ⟨A, B, D₂⟩) (Y := ⟨B, N, E⟩) rfl
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_right (C.op.whiskerRight H E) he.1 he.2
  obtain ⟨w', u', l', v'⟩ := C.op.exists_whiskerRightMap_id E hb.1 hb.2.1
  exact Operations.dewhiskerRight_comp_bottomUnit (C.presentation D₂ E) hb
    (C.op.exists_isBottomUnit (C.op.whiskerRight H E)).choose_spec u l v u' l' v'

/-- **[D3-5], the second variant: a top unitor whiskered on the left.** -/
theorem dewhiskerLTop : Dicategory.Diagram.DewhiskerLTop C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E, E₂, K⟩ e
  cases e
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans ?_)
  have ht := (C.op.exists_isTopUnit K).choose_spec
  have he := C.expandLeft_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) rfl
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_left (C.op.whiskerLeft D K) he.1 he.2
  obtain ⟨w', u', l', v'⟩ := C.op.exists_whiskerLeftMap_id D ht.1 ht.2.1
  exact Operations.dewhiskerLeft_comp_topUnit (C.presentation D E) ht
    (C.op.exists_isTopUnit (C.op.whiskerLeft D K)).choose_spec u l v u' l' v'

/-- **[D3-5], the third variant: a bottom unitor whiskered on the left.** -/
theorem dewhiskerLBottom : Dicategory.Diagram.DewhiskerLBottom C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E, E₂, K⟩ e
  cases e
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans ?_)
  have hb := (C.op.exists_isBottomUnit K).choose_spec
  have he := C.expandLeft_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, N, E₂⟩) rfl
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_right (C.op.whiskerLeft D K) he.1 he.2
  obtain ⟨w', u', l', v'⟩ := C.op.exists_whiskerLeftMap_id D hb.1 hb.2.1
  exact Operations.dewhiskerLeft_comp_bottomUnit (C.presentation D E₂) hb
    (C.op.exists_isBottomUnit (C.op.whiskerLeft D K)).choose_spec u l v u' l' v'

/-- **[D3-6]: the switch and a vacuum sector on the right.** -/
theorem switchIdRight : Dicategory.Diagram.SwitchIdRight C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨B', N, E⟩ e
  cases e
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  have he := C.expandLeft_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) rfl
  have he' := C.expandLeft_boundary (X := ⟨A, B, D₂⟩) (Y := ⟨B, N, E⟩) rfl
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_left (C.op.whiskerRight H E) he.1 he.2
  obtain ⟨w', u', l', v'⟩ := C.op.exists_vertMap_right (C.op.whiskerRight H E) he'.1 he'.2
  exact Operations.switchIso_vacuum_right (C.presentation D₂ E) (C.presentation D E)
    (C.op.exists_isTopUnit (C.op.whiskerRight H E)).choose_spec
    (C.op.exists_isBottomUnit (C.op.whiskerRight H E)).choose_spec u l v u' l' v'

/-- **[D3-6], the variant: the switch and a vacuum sector on the left.** -/
theorem switchIdLeft : Dicategory.Diagram.SwitchIdLeft C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E, E₂, K⟩ e
  cases e
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm))
  have he := C.expandRight_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) rfl
  have he' := C.expandRight_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, N, E₂⟩) rfl
  obtain ⟨w, u, l, v⟩ := C.op.exists_vertMap_right (C.op.whiskerLeft D K) he'.1 he'.2
  obtain ⟨w', u', l', v'⟩ := C.op.exists_vertMap_left (C.op.whiskerLeft D K) he.1 he.2
  exact Operations.switchIso_vacuum_left (C.presentation D E) (C.presentation D E₂)
    (C.op.exists_isTopUnit (C.op.whiskerLeft D K)).choose_spec
    (C.op.exists_isBottomUnit (C.op.whiskerLeft D K)).choose_spec u l v u' l' v'

/-- **The axioms on vertical units and the vertical associator hold for nets.** -/
theorem verticalCoherence : Dicategory.VerticalCoherence C.transformations where
  top_eq_bottom := C.topEqBottom
  vassoc_top := C.vassocTop
  vassoc_bottom := C.vassocBottom
  vassoc_middle := C.vassocMiddle
  vassoc_pentagon := C.vassocPentagon
  dewhiskerR_top := C.dewhiskerRTop
  dewhiskerR_bottom := C.dewhiskerRBottom
  dewhiskerL_top := C.dewhiskerLTop
  dewhiskerL_bottom := C.dewhiskerLBottom
  switch_id_right := C.switchIdRight
  switch_id_left := C.switchIdLeft

end LawfulChoices

end FieldTheoryResults.ConformalNets

end

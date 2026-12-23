/-
The coherence of the associators of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorSwitches
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Diagrams
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.HassocTransformation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.FieldTheoryResults.Dicategory

/-!
# The axioms on associators

The coherence cells of nets satisfy the axioms on associators with expansions,
dewhiskers and switches and the pentagons.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.associatorCoherence`,
  `FieldTheoryResults.ConformalNets.LawfulChoices.pentagonCoherence`: the axioms.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open Dicategory (Diagram.HassocPentagon Diagram.WhiskerAssocRPentagon
  Diagram.WhiskerAssocLPentagon Diagram.WhiskerAssocMRight Diagram.WhiskerAssocMLeft
  Diagram.ExpandRAssoc Diagram.ExpandLAssoc Diagram.ExpandMiddleAssoc
  Diagram.DewhiskerRAssoc Diagram.DewhiskerLAssoc Diagram.DewhiskerMiddleAssoc
  Diagram.SwitchWhiskerR Diagram.SwitchWhiskerL Diagram.SwitchMiddle AssociatorCoherence
  PentagonCoherence)

open SectorObj (upperFunctor lowerFunctor)

namespace LawfulChoices

variable (C : LawfulChoices)

/-- **The pentagon of the associator of composition.** -/
theorem hassocPentagon : Diagram.HassocPentagon C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F⟩ ⟨N₁, L, G⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans ?_).trans ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) (glue_hom _ _))).symm
  exact C.compAssocIso_pentagon D E F G _ _

/-- **The pentagon of right whiskers.** -/
theorem whiskerAssocRPentagon : Diagram.WhiskerAssocRPentagon C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F⟩ ⟨N₁, L, G⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans ?_).trans ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) (glue_hom _ _))).symm
  exact C.whiskerAssocRight_pentagon H E F G _ _

/-- **The pentagon of left whiskers.** -/
theorem whiskerAssocLPentagon : Diagram.WhiskerAssocLPentagon C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F⟩ ⟨N₁, L, G, G₂, K⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans ?_).trans ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) (glue_hom _ _))).symm
  exact C.whiskerAssocLeft_pentagon D E F K _ _

/-- **The pentagon of a left whisker and two right ones.** -/
theorem whiskerAssocMRight : Diagram.WhiskerAssocMRight C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E, E₂, H⟩ ⟨C₁, N, F⟩ ⟨N₁, L, G⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans ?_).trans ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) (glue_hom _ _))).symm
  exact C.whiskerAssocMiddle_right D H F G _ _

/-- **The pentagon of two left whiskers and a right one.** -/
theorem whiskerAssocMLeft : Diagram.WhiskerAssocMLeft C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F, F₂, H⟩ ⟨N₁, L, G⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm)
  exact (C.whiskerAssocMiddle_left D E H G _ _).symm

/-- **Right expansions and associators.** -/
theorem expandRAssoc : Diagram.ExpandRAssoc C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm)
  exact C.expandRight_assoc D E F _

/-- **Left expansions and associators.** -/
theorem expandLAssoc : Diagram.ExpandLAssoc C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans ?_).trans ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) (glue_hom _ _))).symm
  exact C.expandLeft_assoc D E F _

/-- **The two expansions and the middle associator.** -/
theorem expandMiddleAssoc : Diagram.ExpandMiddleAssoc C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm)
  exact C.expand_middle_assoc D E F _ _

/-- **Right dewhiskers and associators.** -/
theorem dewhiskerRAssoc : Diagram.DewhiskerRAssoc C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨A₀, B₀, D₂', D₃, H'⟩ ⟨B₁, C₀, E⟩ ⟨C₁, N, F⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm)
  obtain ⟨hu, hu'⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D₂, H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨hd, hd'⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D₂, D₃, H'⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨lu, ll, lv⟩ := C.op.vertMap_spec (H := C.op.whiskerRight (C.op.whiskerRight H E) F)
    (K := C.op.whiskerRight (C.op.whiskerRight H' E) F)
    (H' := C.op.whiskerRight H (C.op.comp E F)) (K' := C.op.whiskerRight H' (C.op.comp E F))
    (Operations.whiskerAssocRightIso C.presentationFamily
      ⟨A, B, D, D₂, H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    (Operations.whiskerAssocRightIso C.presentationFamily
      ⟨A, B, D₂, D₃, H'⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    ((Category.comp_id _).trans (hu'.trans (hd.symm.trans (Category.id_comp _).symm)))
  exact C.dewhiskerRight_assoc H H' E F _ (lu.trans hu) (ll.trans hd') lv

/-- **Left dewhiskers and associators.** -/
theorem dewhiskerLAssoc : Diagram.DewhiskerLAssoc C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, F, F₂, L⟩ ⟨C₂, N₁, F₂', F₃, L'⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ (glue_hom _ _).symm)
  obtain ⟨hu, hu'⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, D⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F, F₂, L⟩ rfl rfl
  obtain ⟨hd, hd'⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, D⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F₂, F₃, L'⟩ rfl rfl
  obtain ⟨lu, ll, lv⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft (C.op.comp D E) L)
    (K := C.op.whiskerLeft (C.op.comp D E) L')
    (H' := C.op.whiskerLeft D (C.op.whiskerLeft E L))
    (K' := C.op.whiskerLeft D (C.op.whiskerLeft E L'))
    (Operations.whiskerAssocLeftIso C.presentationFamily
      ⟨A, B, D⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F, F₂, L⟩ rfl rfl).hom
    (Operations.whiskerAssocLeftIso C.presentationFamily
      ⟨A, B, D⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F₂, F₃, L'⟩ rfl rfl).hom
    ((Category.comp_id _).trans (hu'.trans (hd.symm.trans (Category.id_comp _).symm)))
  dsimp only [transformations, Choices.operations, Dicategory.Operations.mapLRight,
    Functor.mapIso_hom, StrictPullback.isoMk, Operations.whiskerLeftHom,
    Operations.whiskerLeftFunctor, Iso.refl_hom]
  exact C.dewhiskerLeft_assoc D E L L' _ (lu.trans hu) (ll.trans hd') lv

/-- **The two dewhiskers and the middle associator.** -/
theorem dewhiskerMiddleAssoc : Diagram.DewhiskerMiddleAssoc C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B₀, C₀, E, E₂, H⟩ ⟨B₁, C₁, E₂', E₃, H'⟩ ⟨C₂, N, F⟩ e e' e''
  cases e
  cases e'
  cases e''
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm)
  obtain ⟨hu, hu'⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, D⟩ ⟨B, C₀, E, E₂, H⟩
    ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨hd, hd'⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, D⟩ ⟨B, C₀, E₂, E₃, H'⟩
    ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨lu, ll, lv⟩ := C.op.vertMap_spec (H := C.op.whiskerRight (C.op.whiskerLeft D H) F)
    (K := C.op.whiskerRight (C.op.whiskerLeft D H') F)
    (H' := C.op.whiskerLeft D (C.op.whiskerRight H F))
    (K' := C.op.whiskerLeft D (C.op.whiskerRight H' F))
    (C.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C₀, E, E₂, H⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    (C.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C₀, E₂, E₃, H'⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    ((Category.comp_id _).trans (hu'.trans (hd.symm.trans (Category.id_comp _).symm)))
  dsimp only [transformations, Choices.operations, Dicategory.Operations.mapLRight,
    Dicategory.Operations.mapRLeft, Functor.mapIso_hom, StrictPullback.isoMk,
    Operations.whiskerLeftHom, Operations.whiskerLeftFunctor, Operations.whiskerRightHom,
    Operations.whiskerRightFunctor, Iso.refl_hom]
  exact C.dewhisker_middle_assoc D H H' F _ _ (lu.trans hu) (ll.trans hd') lv

/-- **The switch and a whisker on the right.** -/
theorem switchWhiskerR : Diagram.SwitchWhiskerR C.transformations := by
  rintro ⟨A, B, D, D', H⟩ ⟨B₀, C₀, E, E', L⟩ ⟨C₁, N, F⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm)
  obtain ⟨hu, hu'⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D', H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨hd, hd'⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, D'⟩ ⟨B, C₀, E, E', L⟩
    ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨gu, gu'⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, D⟩ ⟨B, C₀, E, E', L⟩
    ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨gd, gd'⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D', H⟩ ⟨B, C₀, E'⟩ ⟨C₀, N, F⟩ rfl rfl
  obtain ⟨lu, ll, lv⟩ := C.op.vertMap_spec (H := C.op.whiskerRight (C.op.whiskerRight H E) F)
    (K := C.op.whiskerRight (C.op.whiskerLeft D' L) F)
    (H' := C.op.whiskerRight H (C.op.comp E F))
    (K' := C.op.whiskerLeft D' (C.op.whiskerRight L F))
    (Operations.whiskerAssocRightIso C.presentationFamily
      ⟨A, B, D, D', H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    (C.op.whiskerAssocMiddleIso ⟨A, B, D'⟩ ⟨B, C₀, E, E', L⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    ((Category.comp_id _).trans (hu'.trans (hd.symm.trans (Category.id_comp _).symm)))
  obtain ⟨mu, ml, mv⟩ := C.op.vertMap_spec (H := C.op.whiskerRight (C.op.whiskerLeft D L) F)
    (K := C.op.whiskerRight (C.op.whiskerRight H E') F)
    (H' := C.op.whiskerLeft D (C.op.whiskerRight L F))
    (K' := C.op.whiskerRight H (C.op.comp E' F))
    (C.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C₀, E, E', L⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    (Operations.whiskerAssocRightIso C.presentationFamily
      ⟨A, B, D, D', H⟩ ⟨B, C₀, E'⟩ ⟨C₀, N, F⟩ rfl rfl).hom
    ((Category.comp_id _).trans (gu'.trans (gd.symm.trans (Category.id_comp _).symm)))
  exact C.switch_whiskerRight H L F _ (lu.trans hu) (ll.trans hd') lv (mu.trans gu)
    (ml.trans gd') mv

/-- **The switch and a whisker on the left.** -/
theorem switchWhiskerL : Diagram.SwitchWhiskerL C.transformations := by
  rintro ⟨A, B, G⟩ ⟨B₀, C₀, D, D', H⟩ ⟨C₁, N, E, E', L⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ?_
  refine ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm)
  let hM := C.op.whiskerAssocMiddleIso ⟨A, B, G⟩ ⟨B, C₀, D, D', H⟩ ⟨C₀, N, E⟩ rfl rfl
  let hM' := C.op.whiskerAssocMiddleIso ⟨A, B, G⟩ ⟨B, C₀, D, D', H⟩ ⟨C₀, N, E'⟩ rfl rfl
  let hL := Operations.whiskerAssocLeftIso C.presentationFamily ⟨A, B, G⟩ ⟨B, C₀, D⟩
    ⟨C₀, N, E, E', L⟩ rfl rfl
  let hL' := Operations.whiskerAssocLeftIso C.presentationFamily ⟨A, B, G⟩ ⟨B, C₀, D'⟩
    ⟨C₀, N, E, E', L⟩ rfl rfl
  obtain ⟨hu, hu'⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, G⟩ ⟨B, C₀, D, D', H⟩
    ⟨C₀, N, E⟩ rfl rfl
  obtain ⟨hd, hd'⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, G⟩ ⟨B, C₀, D'⟩ ⟨C₀, N, E, E', L⟩ rfl rfl
  obtain ⟨gu, gu'⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, G⟩ ⟨B, C₀, D⟩ ⟨C₀, N, E, E', L⟩ rfl rfl
  obtain ⟨gd, gd'⟩ := C.op.whiskerAssocMiddleIso_boundary ⟨A, B, G⟩ ⟨B, C₀, D, D', H⟩
    ⟨C₀, N, E'⟩ rfl rfl
  have inv_upper {a c : SectorObj} (f : a ≅ c) {g : upperFunctor.obj a ≅ upperFunctor.obj c}
      (h : upperFunctor.map f.hom = g.hom) : upperFunctor.map f.inv = g.inv := by
    rw [← cancel_epi g.hom, Iso.hom_inv_id, ← h, ← upperFunctor.map_comp, Iso.hom_inv_id,
      upperFunctor.map_id]
  have inv_lower {a c : SectorObj} (f : a ≅ c) {g : lowerFunctor.obj a ≅ lowerFunctor.obj c}
      (h : lowerFunctor.map f.hom = g.hom) : lowerFunctor.map f.inv = g.inv := by
    rw [← cancel_epi g.hom, Iso.hom_inv_id, ← h, ← lowerFunctor.map_comp, Iso.hom_inv_id,
      lowerFunctor.map_id]
  obtain ⟨lu, ll, lv⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft G (C.op.whiskerRight H E))
    (K := C.op.whiskerLeft G (C.op.whiskerLeft D' L))
    (H' := C.op.whiskerRight (C.op.whiskerLeft G H) E)
    (K' := C.op.whiskerLeft (C.op.comp G D') L) hM.inv hL'.inv
    ((Category.comp_id _).trans ((inv_lower hM hu').trans
      ((inv_upper hL' hd).symm.trans (Category.id_comp _).symm)))
  obtain ⟨mu, ml, mv⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft G (C.op.whiskerLeft D L))
    (K := C.op.whiskerLeft G (C.op.whiskerRight H E'))
    (H' := C.op.whiskerLeft (C.op.comp G D) L)
    (K' := C.op.whiskerRight (C.op.whiskerLeft G H) E') hL.inv hM'.inv
    ((Category.comp_id _).trans ((inv_lower hL gu').trans
      ((inv_upper hM' gd).symm.trans (Category.id_comp _).symm)))
  exact C.switch_whiskerLeft G H L _ (lu.trans (inv_upper hM hu))
    (ll.trans (inv_lower hL' hd')) lv (mu.trans (inv_upper hL gu))
    (ml.trans (inv_lower hM' gd')) mv

/-- **The switch and a 1-cell in the middle.** -/
theorem switchMiddle : Diagram.SwitchMiddle C.transformations := by
  rintro ⟨A, B, D, D', H⟩ ⟨B₀, C₀, E⟩ ⟨C₁, N, G, G', L⟩ e e'
  cases e
  cases e'
  refine agree_of_hom_eq ?_
  refine (glue_hom _ _).trans (Eq.trans ?_ (glue_hom _ _).symm)
  obtain ⟨hu, hu'⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D', H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G⟩ rfl rfl
  obtain ⟨hd, hd'⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, D'⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G, G', L⟩ rfl rfl
  obtain ⟨gu, gu'⟩ := Operations.whiskerAssocLeftIso_boundary C.presentationFamily
    ⟨A, B, D⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G, G', L⟩ rfl rfl
  obtain ⟨gd, gd'⟩ := Operations.whiskerAssocRightIso_boundary C.presentationFamily
    ⟨A, B, D, D', H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G'⟩ rfl rfl
  obtain ⟨lu, ll, lv⟩ := C.op.vertMap_spec (H := C.op.whiskerRight (C.op.whiskerRight H E) G)
    (K := C.op.whiskerLeft (C.op.comp D' E) L)
    (H' := C.op.whiskerRight H (C.op.comp E G))
    (K' := C.op.whiskerLeft D' (C.op.whiskerLeft E L))
    (Operations.whiskerAssocRightIso C.presentationFamily
      ⟨A, B, D, D', H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G⟩ rfl rfl).hom
    (Operations.whiskerAssocLeftIso C.presentationFamily
      ⟨A, B, D'⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G, G', L⟩ rfl rfl).hom
    ((Category.comp_id _).trans (hu'.trans (hd.symm.trans (Category.id_comp _).symm)))
  obtain ⟨mu, ml, mv⟩ := C.op.vertMap_spec (H := C.op.whiskerLeft (C.op.comp D E) L)
    (K := C.op.whiskerRight (C.op.whiskerRight H E) G')
    (H' := C.op.whiskerLeft D (C.op.whiskerLeft E L))
    (K' := C.op.whiskerRight H (C.op.comp E G'))
    (Operations.whiskerAssocLeftIso C.presentationFamily
      ⟨A, B, D⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G, G', L⟩ rfl rfl).hom
    (Operations.whiskerAssocRightIso C.presentationFamily
      ⟨A, B, D, D', H⟩ ⟨B, C₀, E⟩ ⟨C₀, N, G'⟩ rfl rfl).hom
    ((Category.comp_id _).trans (gu'.trans (gd.symm.trans (Category.id_comp _).symm)))
  exact C.switch_middle H E L (lu.trans hu) (ll.trans hd') lv (mu.trans gu) (ml.trans gd') mv

/-- **The axioms on associators with expansions, dewhiskers and switches.** -/
theorem associatorCoherence : AssociatorCoherence C.transformations where
  expandR_assoc := C.expandRAssoc
  expandL_assoc := C.expandLAssoc
  expand_middle_assoc := C.expandMiddleAssoc
  dewhiskerR_assoc := C.dewhiskerRAssoc
  dewhiskerL_assoc := C.dewhiskerLAssoc
  dewhisker_middle_assoc := C.dewhiskerMiddleAssoc
  switch_whiskerR := C.switchWhiskerR
  switch_whiskerL := C.switchWhiskerL

/-- **The pentagons and the switch around a 1-cell.** -/
theorem pentagonCoherence : PentagonCoherence C.transformations where
  switch_middle := C.switchMiddle
  whiskerAssocR_pentagon := C.whiskerAssocRPentagon
  whiskerAssocL_pentagon := C.whiskerAssocLPentagon
  whiskerAssocM_right := C.whiskerAssocMRight
  whiskerAssocM_left := C.whiskerAssocMLeft
  hassoc_pentagon := C.hassocPentagon

end LawfulChoices

end FieldTheoryResults.ConformalNets

end

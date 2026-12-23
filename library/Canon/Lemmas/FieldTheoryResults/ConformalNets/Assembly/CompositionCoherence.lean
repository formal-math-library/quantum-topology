/-
The coherence of dewhiskers and switches with vertical composites in the 3-category of nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.DewhiskerVerticalAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchCompositeRight

/-!
# The axioms on dewhiskers and switches of vertical composites

At cells of nets the diagrams [D3-7] and [D3-8] are the compatibilities of the interchanges with
the associators of Connes fusion.

## Main results

* `FieldTheoryResults.ConformalNets.LawfulChoices.compositionCoherence`: the axioms.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace LawfulChoices

variable (C : LawfulChoices)

/-- **[D3-7]: the right dewhisker and the associator.** -/
theorem dewhiskerRVassoc : Dicategory.Diagram.DewhiskerRVassoc C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨A', B', D₂', D₃, H'⟩ ⟨A'', B'', D₃', D₄, H''⟩ ⟨B₃, N, E⟩ e e' eE
  cases e
  cases e'
  cases eE
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm))
  have ha := (C.op.exists_isAssociatorIso H H' H'').choose_spec
  have h₁ := Operations.dewhiskerRight_boundary H H' (C.presentation D₂ E)
  have h₂ := Operations.dewhiskerRight_boundary H' H'' (C.presentation D₃ E)
  obtain ⟨w, u, l, v⟩ := C.op.exists_whiskerRightMap_id E ha.1 ha.2.1
  obtain ⟨w₁, u₁, l₁, v₁⟩ := C.op.exists_vertMap_left (C.op.whiskerRight H'' E) h₁.1 h₁.2
  obtain ⟨w₂, u₂, l₂, v₂⟩ := C.op.exists_vertMap_right (C.op.whiskerRight H E) h₂.1 h₂.2
  exact Operations.dewhiskerRight_associator (C.presentation D₂ E) (C.presentation D₃ E) ha
    (C.op.exists_isAssociatorIso (C.op.whiskerRight H E) (C.op.whiskerRight H' E)
      (C.op.whiskerRight H'' E)).choose_spec u l v u₁ l₁ v₁ u₂ l₂ v₂

/-- **[D3-7], the variant: the left dewhisker and the associator.** -/
theorem dewhiskerLVassoc : Dicategory.Diagram.DewhiskerLVassoc C.transformations := by
  rintro ⟨A, B, D⟩ ⟨B', N, E, E₂, H⟩ ⟨B'', N', E₂', E₃, H'⟩ ⟨B₃, N'', E₃', E₄, H''⟩ e e' eD
  cases e
  cases e'
  cases eD
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm))
  have ha := (C.op.exists_isAssociatorIso H H' H'').choose_spec
  have h₁ := Operations.dewhiskerLeft_boundary H H' (C.presentation D E₂)
  have h₂ := Operations.dewhiskerLeft_boundary H' H'' (C.presentation D E₃)
  obtain ⟨w, u, l, v⟩ := C.op.exists_whiskerLeftMap_id D ha.1 ha.2.1
  obtain ⟨w₁, u₁, l₁, v₁⟩ := C.op.exists_vertMap_left (C.op.whiskerLeft D H'') h₁.1 h₁.2
  obtain ⟨w₂, u₂, l₂, v₂⟩ := C.op.exists_vertMap_right (C.op.whiskerLeft D H) h₂.1 h₂.2
  refine (congrArg (· ≫ _) ?_).trans (Operations.dewhiskerLeft_associator (C.presentation D E₂)
    (C.presentation D E₃) ha (C.op.exists_isAssociatorIso (C.op.whiskerLeft D H)
      (C.op.whiskerLeft D H') (C.op.whiskerLeft D H'')).choose_spec u l v u₁ l₁ v₁ u₂ l₂ v₂)
  show C.op.whiskerLeftMap _ _ _ _ _ = _
  exact rfl

/-- **[D3-8]: the switch of a vertical composite on the left.** -/
theorem switchCompLeft : Dicategory.Diagram.SwitchCompLeft C.transformations := by
  rintro ⟨A, B, D, D₂, H⟩ ⟨A', B', D₂', D₃, H'⟩ ⟨B'', N, E, E', K⟩ e eK
  cases e
  cases eK
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) ((glue_hom _ _).trans (congrArg (_ ≫ ·) ((glue_hom _ _).trans
      (congrArg (_ ≫ ·) (glue_hom _ _))))))))).trans (Eq.trans ?_ (glue_hom _ _).symm))
  have hd := Operations.dewhiskerRight_boundary H H' (C.presentation D₂ E)
  have hd' := Operations.dewhiskerRight_boundary H H' (C.presentation D₂ E')
  have hs := Operations.switchIso_boundary H K (C.presentation D₂ E) (C.presentation D E')
  have hs' := Operations.switchIso_boundary H' K (C.presentation D₃ E) (C.presentation D₂ E')
  obtain ⟨w₁, u₁, l₁, v₁⟩ := C.op.exists_vertMap_left (C.op.whiskerLeft D₃ K) hd.1 hd.2
  obtain ⟨w₂, u₂, l₂, v₂⟩ := C.op.exists_vertMap_right (C.op.whiskerRight H E) hs'.1 hs'.2
  obtain ⟨w₃, u₃, l₃, v₃⟩ := C.op.exists_vertMap_left (C.op.whiskerRight H' E') hs.1 hs.2
  obtain ⟨w₄, u₄, l₄, v₄⟩ := C.op.exists_vertMap_right (C.op.whiskerLeft D K) hd'.1 hd'.2
  exact Operations.switchIso_vertical (C.presentation D₂ E) (C.presentation D₃ E)
    (C.presentation D E') (C.presentation D₂ E')
    (C.op.exists_isAssociatorIso (C.op.whiskerRight H E) (C.op.whiskerRight H' E)
      (C.op.whiskerLeft D₃ K)).choose_spec
    (C.op.exists_isAssociatorIso (C.op.whiskerRight H E) (C.op.whiskerLeft D₂ K)
      (C.op.whiskerRight H' E')).choose_spec
    (C.op.exists_isAssociatorIso (C.op.whiskerLeft D K) (C.op.whiskerRight H E')
      (C.op.whiskerRight H' E')).choose_spec
    u₁ l₁ v₁ u₂ l₂ v₂ u₃ l₃ v₃ u₄ l₄ v₄

/-- **[D3-8], the variant: the switch of a vertical composite on the right.** -/
theorem switchCompRight : Dicategory.Diagram.SwitchCompRight C.transformations := by
  rintro ⟨A, B, D, D', H⟩ ⟨B', N, E, E₂, K⟩ ⟨B'', N', E₂', E₃, K'⟩ e eK
  cases e
  cases eK
  refine agree_of_hom_eq (((glue_hom _ _).trans (congrArg (_ ≫ ·) ((glue_hom _ _).trans
    (congrArg (_ ≫ ·) ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))))))).trans
    (Eq.trans ?_ ((glue_hom _ _).trans (congrArg (_ ≫ ·) (glue_hom _ _))).symm))
  have hd := Operations.dewhiskerLeft_boundary K K' (C.presentation D' E₂)
  have hd' := Operations.dewhiskerLeft_boundary K K' (C.presentation D E₂)
  have hs := Operations.switchIso_boundary H K (C.presentation D' E) (C.presentation D E₂)
  have hs' := Operations.switchIso_boundary H K' (C.presentation D' E₂) (C.presentation D E₃)
  obtain ⟨w₁, u₁, l₁, v₁⟩ := C.op.exists_vertMap_right (C.op.whiskerRight H E) hd.1 hd.2
  obtain ⟨w₂, u₂, l₂, v₂⟩ := C.op.exists_vertMap_left (C.op.whiskerLeft D' K') hs.1 hs.2
  obtain ⟨w₃, u₃, l₃, v₃⟩ := C.op.exists_vertMap_right (C.op.whiskerLeft D K) hs'.1 hs'.2
  obtain ⟨w₄, u₄, l₄, v₄⟩ := C.op.exists_vertMap_left (C.op.whiskerRight H E₃) hd'.1 hd'.2
  exact Operations.switchIso_vertical_right (C.presentation D' E) (C.presentation D' E₂)
    (C.presentation D E₂) (C.presentation D E₃)
    (C.op.exists_isAssociatorIso (C.op.whiskerRight H E) (C.op.whiskerLeft D' K)
      (C.op.whiskerLeft D' K')).choose_spec
    (C.op.exists_isAssociatorIso (C.op.whiskerLeft D K) (C.op.whiskerRight H E₂)
      (C.op.whiskerLeft D' K')).choose_spec
    (C.op.exists_isAssociatorIso (C.op.whiskerLeft D K) (C.op.whiskerLeft D K')
      (C.op.whiskerRight H E₃)).choose_spec
    u₁ l₁ v₁ u₂ l₂ v₂ u₃ l₃ v₃ u₄ l₄ v₄

/-- **The axioms on dewhiskers and switches of vertical composites hold for nets.** -/
theorem compositionCoherence : Dicategory.CompositionCoherence C.transformations where
  dewhiskerR_vassoc := C.dewhiskerRVassoc
  dewhiskerL_vassoc := C.dewhiskerLVassoc
  switch_comp_left := C.switchCompLeft
  switch_comp_right := C.switchCompRight

end LawfulChoices

end FieldTheoryResults.ConformalNets

end

import Canon.HigherFusion.Ribbon.Proofs.Completion.CompleteRibbon

/-!
# Universal maps to ribbon categories are completions

Two maps out of a diagram that are inverted by both of their targets have equivalent targets.  So a
map from a flagged ribbon category to a ribbon category that all ribbon categories invert is a
completion, up to a levelwise weak equivalence of its target, as soon as there is one completion
with this property.

## Main results

* `Checks.RibbonCompletion.exists_equivalence_of_universal`
* `Checks.RibbonCompletion.exists_isRibbonCompletion_comp`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion StatementNotions.RibbonCompletion
open Canon (mapSpace IsLevelwiseWeakEquivalence)
open Canon.InjectiveReplacement (unit isInjectivelyFibrant isLevelwiseWeakEquivalence_unit)

noncomputable section

namespace Checks.RibbonCompletion

/-- Two maps out of a diagram `A` that both of their targets invert have equivalent targets under
`A`, up to homotopy. -/
theorem exists_equivalence_of_universal {J : Type} [SmallCategory J] {A B B' : J ⥤ SSet.{0}}
    {η : A ⟶ B} {η' : A ⟶ B'} (kB : ∀ j, SSet.KanComplex (B.obj j))
    (kB' : ∀ j, SSet.KanComplex (B'.obj j)) (h : IsWeakEquivalence (coherentNat.precomp η B))
    (h₁ : IsWeakEquivalence (coherentNat.precomp η B'))
    (h' : IsWeakEquivalence (coherentNat.precomp η' B))
    (h₁' : IsWeakEquivalence (coherentNat.precomp η' B')) :
    ∃ e : B ⟶ Canon.InjectiveReplacement.obj B', IsLevelwiseWeakEquivalence e ∧
      SSet.π₀.mk (mapSpace.ofHom (η ≫ e)) = SSet.π₀.mk (mapSpace.ofHom (η' ≫ unit B')) := by
  have lift : ∀ {C Z : J ⥤ SSet.{0}} {θ : A ⟶ C}, (∀ j, SSet.KanComplex (Z.obj j)) →
      IsWeakEquivalence (coherentNat.precomp θ Z) → Canon.IsWeakEquivalence
        (mapSpace.precomp (θ ≫ unit C) (Canon.InjectiveReplacement.obj Z)) := fun kZ hθ => by
    rw [mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise (isLevelwiseWeakEquivalence_unit _)
      (isInjectivelyFibrant kZ)).comp ((isWeakEquivalence_coherentNat_precomp_iff _ _).1 hθ)
  obtain ⟨a, ha⟩ := exists_extension (lift kB' h₁) (η' ≫ unit B')
  obtain ⟨b, hb⟩ := exists_extension (lift kB h') (η ≫ unit B)
  have hab : SSet.π₀.mk (mapSpace.ofHom (a ≫ b)) = SSet.π₀.mk (mapSpace.ofHom (𝟙 _)) :=
    π₀_eq_of_precomp (lift kB h) (by
      rw [← Category.assoc, Category.comp_id]
      exact (mapSpace.π₀_mk_ofHom_comp_right ha b).trans hb)
  have hba : SSet.π₀.mk (mapSpace.ofHom (b ≫ a)) = SSet.π₀.mk (mapSpace.ofHom (𝟙 _)) :=
    π₀_eq_of_precomp (lift kB' h₁') (by
      rw [← Category.assoc, Category.comp_id]
      exact (mapSpace.π₀_mk_ofHom_comp_right hb a).trans ha)
  have one : ∀ Z : J ⥤ SSet.{0}, IsLevelwiseWeakEquivalence (𝟙 Z) := fun Z j =>
    Canon.IsWeakEquivalence.of_isIso _
  refine ⟨unit B ≫ a, fun j => (isLevelwiseWeakEquivalence_unit B j).comp
    (isWeakEquivalence_of_comp (g := b.app j)
      (isLevelwiseWeakEquivalence_of_π₀_eq (isInjectivelyFibrant kB') hba.symm (one _) j)
      (isLevelwiseWeakEquivalence_of_π₀_eq (isInjectivelyFibrant kB) hab.symm (one _) j)), ?_⟩
  rw [← Category.assoc]
  exact ha

/-- **Universal maps are completions.**  Let all ribbon categories invert the map `η` from a flagged
ribbon category `C` to a ribbon category `D`.  If `C` has a completion that they all invert, then
`η` is a completion after a levelwise weak equivalence from `D` to another ribbon category. -/
theorem exists_isRibbonCompletion_comp {C : RotatedPictureExtension} {D D₀ : RibbonCategory}
    {η : C.G ⟶ D.G} {η₀ : C.G ⟶ D₀.G}
    (hη : ∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η E.G))
    (h₀ : RotatedPictureExtension.IsRibbonCompletion η₀)
    (hη₀ : ∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η₀ E.G)) :
    ∃ (D' : RibbonCategory) (e : D.G ⟶ D'.G), (∀ J, IsWeakEquivalence (e.app J)) ∧
      RotatedPictureExtension.IsRibbonCompletion (η ≫ e) := by
  obtain ⟨e, we, he⟩ := exists_equivalence_of_universal D.kanComplex D₀.kanComplex (hη D) (hη D₀)
    (hη₀ D) (hη₀ D₀)
  let B := Canon.InjectiveReplacement.obj D₀.G
  have fB : Canon.IsInjectivelyFibrant B := isInjectivelyFibrant D₀.kanComplex
  have fY := isInjectivelyFibrant (Y := BoxCell.toIndex.op ⋙ D₀.Y) fun J =>
    D₀.isPresentation.1.kanComplex_level _
  let P := BoxCell.toPicture.op
  have hu : IsLevelwiseWeakEquivalence (Functor.whiskerLeft P (unit D₀.G)) := fun J =>
    isLevelwiseWeakEquivalence_unit D₀.G _
  -- the comparison of `D₀`, extended to the replacement of its diagram on pictures
  obtain ⟨v, hv⟩ := exists_extension (mapSpace.isWeakEquivalence_precomp_of_levelwise hu fY)
    (strictMap D₀.comparison)
  obtain ⟨φ, rfl⟩ := exists_strictMap_eq v
  have hφ : ∀ J, IsWeakEquivalence (coherentNat.component φ J) :=
    (isLevelwiseWeakEquivalence_strictMap_iff φ).1 (isLevelwiseWeakEquivalence_of_comp hu
      (isLevelwiseWeakEquivalence_of_π₀_eq fY hv.symm
        ((isLevelwiseWeakEquivalence_strictMap_iff _).2 D₀.isWeakEquivalence_comparison)))
  let D₁ : RotatedPictureExtension := ⟨D₀.Y, D₀.isPresentation, B, fB.kanComplex_obj, φ, hφ⟩
  have key : ∀ D₂ : RotatedPictureExtension, D₂.IsFixedPoint → ∀ e : D.G ⟶ D₂.G,
      (∀ J, IsWeakEquivalence (e.app J)) →
      (∃ c : C.Y ⟶ D₂.Y, IsDwyerKanEquivalence c ∧
        SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op (η ≫ e))
            (BoxCell.toIndex.op ⋙ D₂.Y)).app (op ⦋0⦌) D₂.comparison) =
          SSet.π₀.mk ((coherentNat.postcomp (BoxCell.toPicture.op ⋙ C.G)
            (Functor.whiskerLeft BoxCell.toIndex.op c)).app (op ⦋0⦌) C.comparison)) →
      ∃ (D' : RibbonCategory) (e : D.G ⟶ D'.G), (∀ J, IsWeakEquivalence (e.app J)) ∧
        RotatedPictureExtension.IsRibbonCompletion (η ≫ e) := by
    rintro _ ⟨D', rfl⟩ e he h
    exact ⟨D', e, he, h⟩
  obtain ⟨c, hc, h⟩ := h₀
  refine key D₁ (D₁.isFixedPoint_of_isKMonoidal D₀.isKMonoidal D₀.hasAdjoints) e
    (fun J => (Bridge.isWeakEquivalence_iff _).1 (we J)) ⟨c, hc, Eq.trans ?_ h⟩
  rw [π₀_mk_eq_iff, strictMap_precomp, strictMap_precomp]
  refine (mapSpace.π₀_mk_ofHom_comp_right (mapSpace.π₀_mk_ofHom_whiskerLeft P fB he) _).trans ?_
  rw [Functor.whiskerLeft_comp, Category.assoc]
  exact mapSpace.π₀_mk_ofHom_comp_left _ hv

end Checks.RibbonCompletion

end

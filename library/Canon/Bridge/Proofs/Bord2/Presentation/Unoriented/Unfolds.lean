/-
Unfolds of a point into three have no loops in the unoriented presentation.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.SaddleInjective
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.ThreeStrands

/-!
# Unfolds have no loops, and the reversed flip between them

Bending a pair inserted in front of a point, first by the coevaluation of the point and then by
the nested evaluation of two pairs, gives the identity of a pair. Both bendings being equivalences,
the unfolds of a point into three have no loops of cusps and symmetry cells.

## Main results

* `Canon.Bord2.Unoriented.hasNoLoops_unfolds`.
* `Canon.Bord2.Unoriented.isConjugate_flipCoevRev`: the reversed flip between unfolds, as a
  conjugation of its two pieces.
-/

noncomputable section

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {A : C}

/-- Two pairs inserted nested and removed nested leave the identity. -/
theorem IsZigzag.nested_insert {e : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A} (h : IsZigzag e c)
    (hc : c ≫ (β_ A A).hom = c) :
    (ρ_ (A ⊗ A)).inv ≫
      (A ⊗ A) ◁ ((c ≫ A ◁ ((λ_ A).inv ≫ c ▷ A)) ≫ A ◁ (α_ A A A).hom ≫ (α_ A A (A ⊗ A)).inv) ≫
        (α_ (A ⊗ A) (A ⊗ A) (A ⊗ A)).inv ≫ nested e ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom =
      𝟙 (A ⊗ A) := by
  have hf := h.fst
  rw [hc] at hf
  calc _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ c ⊗≫ A ◁ (((A ⊗ A) ◁ (c ▷ A)) ≫ (e ▷ (((A ⊗ A)) ⊗ A))) ⊗≫
        e ▷ (A ⊗ A) ⊗≫ 𝟙 _ := by rw [nested]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom) ⊗≫
        A ◁ (c ▷ A) ⊗≫ e ▷ (A ⊗ A) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom) ▷ A ⊗≫ 𝟙 _ := by
      nth_rw 1 [hf]
      monoidal
    _ = _ := by rw [hf]; monoidal

end Canon.MonoidalElbows

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

/-- A 1-morphism before a pasted equivalence has no loops if it has none. -/
theorem hasNoLoops_comp_right {a b c : presentation.Free} {k : b ⟶ c} {k' : c ⟶ b}
    {i : k ≫ k' ≅ 𝟙 b} (hi : IsPastingIso twists i) (j : k' ≫ k ≅ 𝟙 c) {f : a ⟶ b}
    (h : HasNoLoops twists f) : HasNoLoops twists (f ≫ k) := by
  refine HasNoLoops.of_injective (g := (f ≫ k) ≫ k') ?_ (fun θ => θ ▷ k')
    (fun θ θ' e => whiskerRight_injective_of_iso j e) (id_whiskerRight _ _)
    (fun θ hθ => hθ.whiskerRight _)
  exact h.of_iso ((isPastingIso_cohIso (.compAssoc _ _ _)).symm.trans
    ((hi.whiskerLeft f).trans (isPastingIso_cohIso (.compId _))))

/-- A pair inserted in front of a point has no loops. -/
theorem hasNoLoops_closeFirst : HasNoLoops twists closeFirst := by
  have := pointDualData.isEquivalence_coevTensor (tensorObj pair point)
  have := pairDualData.isEquivalence_evTensor pair
  let k := tensorHom (𝟙 point)
      (SymmetricMonoidalBicategoryData.associator point point point).hom ≫
    (SymmetricMonoidalBicategoryData.associator point point pair).inv
  let k' := (SymmetricMonoidalBicategoryData.associator point point pair).hom ≫
    tensorHom (𝟙 point) (SymmetricMonoidalBicategoryData.associator point point point).inv
  have e₂ : classOf twists (k' ≫ k) = classOf twists (𝟙 (tensorObj pair pair)) := by
    change ((MonoidalCategoryStruct.associator _ _ _).hom ≫ MonoidalCategoryStruct.whiskerLeft
        letter (MonoidalCategoryStruct.associator letter letter letter).inv) ≫
      MonoidalCategoryStruct.whiskerLeft letter
        (MonoidalCategoryStruct.associator letter letter letter).hom ≫
      (MonoidalCategoryStruct.associator _ _ _).inv = _
    simp
    rfl
  have e₁ : classOf twists (k ≫ k') =
      classOf twists (𝟙 (tensorObj point (tensorObj pair point))) := by
    change (MonoidalCategoryStruct.whiskerLeft letter
        (MonoidalCategoryStruct.associator letter letter letter).hom ≫
      (MonoidalCategoryStruct.associator _ _ _).inv) ≫
      (MonoidalCategoryStruct.associator _ _ _).hom ≫ MonoidalCategoryStruct.whiskerLeft letter
        (MonoidalCategoryStruct.associator letter letter letter).inv = _
    simp
    rfl
  obtain ⟨j, -⟩ := exists_isPastingIso_of_cls e₂
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls e₁
  let h₄ : (unit : presentation.Free) ⟶ tensorObj pair pair :=
    (coevHom ≫ tensorHom (𝟙 point) closeFirst) ≫ k
  have hbend : HasNoLoops twists h₄ := by
    refine HasNoLoops.of_injective (g := (pairDualData.evTensor pair).obj h₄) ?_
      (fun θ => (pairDualData.evTensor pair).map θ)
      (fun θ θ' e => (pairDualData.evTensor pair).map_injective e)
      ((pairDualData.evTensor pair).map_id _)
      (fun θ hθ => (((IsPastingOf.id _).tensor hθ).whiskerLeft _).whiskerRight _)
    refine hasNoLoops_saddleEnds.1.of_cls ?_
    exact (Category.assoc _ _ _).trans (isZigzag_classes.nested_insert turn_classes.2)
  have hmid : HasNoLoops twists (coevHom ≫ tensorHom (𝟙 point) closeFirst) :=
    HasNoLoops.of_injective hbend (fun θ => θ ▷ k)
      (fun θ θ' e => whiskerRight_injective_of_iso i e) (id_whiskerRight _ _)
      (fun θ hθ => hθ.whiskerRight _)
  exact HasNoLoops.of_injective hmid
    (fun θ => (pointDualData.coevTensor (tensorObj pair point)).map θ)
    (fun θ θ' e => (pointDualData.coevTensor (tensorObj pair point)).map_injective e)
    ((pointDualData.coevTensor (tensorObj pair point)).map_id _)
    (fun θ hθ => ((IsPastingOf.id _).tensor hθ).whiskerLeft _)

/-- Both unfolds of a point into three have no loops. -/
theorem hasNoLoops_unfolds :
    HasNoLoops twists (ElbowCells.unfoldLeft (a := point) coevHom) ∧
      HasNoLoops twists (ElbowCells.unfoldRight (a := point) coevHom) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_outerExchange_twice
  exact ⟨hasNoLoops_closeFirst,
    (hasNoLoops_comp_right hi i hasNoLoops_closeFirst).of_cls
      classOf_closeFirst_outerExchange.symm⟩

/-- By the reversed flip between unfolds the separating saddle behind is conjugate to the joining
one in front. -/
theorem isConjugate_flipCoevRev :
    IsConjugate twists
      (ElbowCells.unfoldRight (a := point) coevHom ◁
        tensorHom₂ presentedCells.saddle.inv (𝟙 (𝟙 point)))
      ((ElbowCells.unfoldLeft (a := point) coevHom ≫
          (SymmetricMonoidalBicategoryData.associator point point point).hom) ◁
        (tensorHom₂ (𝟙 (𝟙 point)) presentedCells.saddle.hom ▷
          (SymmetricMonoidalBicategoryData.associator point point point).inv)) := by
  have h : IsConjugate twists presentedCells.flipCoevSaddleCuspRev
      presentedCells.flipCoevCuspSaddleRev :=
    (IsConjugate.of_eq (presented_eq (.cuspFlip .flipCoevRev))).symm
  simp only [ElbowCells.flipCoevCuspSaddleRev, ElbowCells.flipCoevSaddleCuspRev,
    bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom,
    tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 2 replace h := (isConjugate_pasting_comp (by repeat' constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by
    repeat' first
      | with_reducible exact isPastingOf_cusps.1.1
      | constructor) _).symm.trans h
  iterate 22 replace h := h.trans (isConjugate_pasting_comp (by
    repeat' first
      | with_reducible exact isPastingOf_cusps.2.2
      | constructor) _)
  exact h.trans (isConjugate_comp_pasting (by repeat' constructor) _)

end Canon.Bord2.Unoriented

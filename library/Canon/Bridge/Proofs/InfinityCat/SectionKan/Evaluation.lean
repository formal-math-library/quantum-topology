import Canon.Bridge.Proofs.InfinityCat.SectionKan.StepOne
import Canon.Bridge.Proofs.InfinityCat.SectionKan.StepTwo

/-!
# Evaluation of sections has a left adjoint

The two steps compose: evaluation at `o` of the sections that send the arrows in a class to
coCartesian edges is restriction to the subcategory followed by evaluation there, so it has a
left adjoint when both steps do (Lurie, *Higher algebra*, Section 3.1.3).

## Main results

* `InfinityCat.SectionKan.exists_adjunction_evalSection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {W I : MorphismProperty B} [W.IsMultiplicative]
  {X : SSet.{u}} {p : X ⟶ nerve B} {o : B}

variable (W) in
/-- Evaluation is restriction to the subcategory followed by evaluation there. -/
theorem restrictSub_comp_evalSub :
    restrictSub W p I ≫ evalSub W I p (toSub W o) =
      evalSection p (𝟙 (nerve B)) (cartesianCondition p (𝟙 (nerve B)) I) (nerveEquiv.symm o) := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_
  exact congrArg (fun φ : (ihom (nerve B)).obj X ⟶ X ↦ φ.app d s.1)
    ((pre_evalVertex (X := X) (nerveMap (subIncl W)) (nerveEquiv.symm (toSub W o))).trans
      (congrArg (evalVertex X) (ComposableArrows.ext₀ rfl)))

/-- **The two steps compose to a left adjoint of evaluation.** -/
theorem exists_adjunction_evalSection
    (h₂ : ∃ (hA : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}))
      (hB : Quasicategory (fullSections p (nerveMap (subIncl W))
        (cartesianCondition p (nerveMap (subIncl W)) I) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (evalSub W I p (toSub W o)))))
    (h₁ : ∃ (hA : Quasicategory (fullSections p (nerveMap (subIncl W))
        (cartesianCondition p (nerveMap (subIncl W)) I) : SSet.{u}))
      (hB : Quasicategory (fullSections p (𝟙 (nerve B))
        (cartesianCondition p (𝟙 (nerve B)) I) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (restrictSub W p I)))) :
    ∃ (hA : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}))
      (hB : Quasicategory (fullSections p (𝟙 (nerve B))
        (cartesianCondition p (𝟙 (nerve B)) I) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk
        (evalSection p (𝟙 (nerve B)) (cartesianCondition p (𝟙 (nerve B)) I)
          (nerveEquiv.symm o)))) := by
  obtain ⟨hA, hM, F₂, ⟨adj₂⟩⟩ := h₂
  obtain ⟨_, hB, F₁, ⟨adj₁⟩⟩ := h₁
  obtain ⟨adj⟩ := Adjunction.nonempty_comp adj₂ adj₁
  exact ⟨hA, hB, F₂ ≫ F₁, ⟨cast (congrArg (InfinityCat.Adjunction (F₂ ≫ F₁))
    (ObjectProperty.hom_ext _ (restrictSub_comp_evalSub W))) adj⟩⟩

end InfinityCat.SectionKan

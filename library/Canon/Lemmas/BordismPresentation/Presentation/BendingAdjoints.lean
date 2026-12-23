/-
Right adjoints of the values of sentences in models of the anomaly-free modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Generation.Adjoints
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Adjoints in models of the anomaly-free modular presentation

* `BordismPresentation.isLeftAdjoint_sentence`: in every model of `O` the value of every sentence
  has a right adjoint, the Biadjoint relations giving those of the generators.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation

section Iso

variable {C : Type*} [Bicategory C] {a b : C} {f f' : a ⟶ b}

/-- A 1-cell isomorphic to a left adjoint is a left adjoint. -/
theorem isLeftAdjoint_of_iso (i : f ≅ f') (h : IsLeftAdjoint f) : IsLeftAdjoint f' := by
  obtain ⟨r, adj⟩ := h.nonempty.some
  refine IsLeftAdjoint.mk (g := r)
    { unit := adj.unit ≫ i.hom ▷ r
      counit := r ◁ i.inv ≫ adj.counit
      left_triangle := ?_
      right_triangle := ?_ }
  · calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (i.hom ▷ (r ≫ f') ≫ f' ◁ r ◁ i.inv) ⊗≫
          f' ◁ adj.counit := by
        rw [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ r) ◁ i.inv) ⊗≫
          (i.hom ▷ (r ≫ f) ≫ f' ◁ adj.counit) := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ 𝟙 a ◁ i.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ i.hom ▷ 𝟙 b := by
        rw [← whisker_exchange, ← whisker_exchange, leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by
        rw [adj.left_triangle]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory
  · calc
      _ = r ◁ adj.unit ⊗≫ (r ◁ (i.hom ≫ i.inv)) ▷ r ⊗≫ adj.counit ▷ r := by
        rw [rightZigzag]
        simp only [whiskerLeft_comp, comp_whiskerRight]
        bicategory
      _ = _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, ← adj.right_triangle, rightZigzag]
        bicategory

end Iso

variable {N : SymMonBicat.{w, v, u₁}}

/-- The value of every sentence in a model of `O` has a right adjoint. -/
theorem isLeftAdjoint_sentence (φ : anomalyFreeModularPresentation.{u}.Model N)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀}
    (f : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b) :
    IsLeftAdjoint (φ.sentence f) := by
  obtain ⟨⟨hη, hη'⟩, ⟨hν, hν'⟩, ⟨hε, hε'⟩, hμ, hμ'⟩ : (dataOfModel φ).BiadjointLaw :=
    (biadjointLaw_of_isRibbon (isAnomalyFree_dataOfModel φ).1.1)
  suffices ∀ {a b} (x : anomalyFreeModularPresentation.{u}.gen₁ a b),
      Generation.HasParagraphAdjoint N φ.obj φ.hom φ.hom₂ (.word (.gen x)) by
    obtain ⟨_, adj, _⟩ := Generation.hasParagraphAdjoint this f
    exact IsLeftAdjoint.mk adj
  intro a b x
  cases x
  · exact ⟨.word (.gen .copants), ⟨φ.hom₂ .eta, φ.hom₂ .epsilon, hη, hη'⟩,
      .gen RibbonGen₂.eta, .gen RibbonGen₂.epsilon⟩
  · exact ⟨.word (.gen .pants), ⟨φ.hom₂ .epsilonDagger, φ.hom₂ .etaDagger, hε, hε'⟩,
      .gen RibbonGen₂.epsilonDagger, .gen RibbonGen₂.etaDagger⟩
  · exact ⟨.word (.gen .cap), ⟨φ.hom₂ .nu, φ.hom₂ .mu, hν, hν'⟩, .gen RibbonGen₂.nu,
      .gen RibbonGen₂.mu⟩
  · exact ⟨.word (.gen .cup), ⟨φ.hom₂ .muDagger, φ.hom₂ .nuDagger, hμ, hμ'⟩,
      .gen RibbonGen₂.muDagger, .gen RibbonGen₂.nuDagger⟩

end BordismPresentation

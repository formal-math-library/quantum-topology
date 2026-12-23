import Canon.Lemmas.CobordismGeneral.Universal.TwoSided
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarForcing

/-!
# One triangle identity and scalars give an adjunction

Let `η : 𝟙 a ⟶ f ≫ g` have a counit `ε` with the triangle identity on `g`.  The other zigzag is an
endomorphism `χ` of `f` with `η ≫ χ ▷ g = η`.  When scalars of `b` act surjectively on `f` this is
a scalar, which may act on `g` instead; as the triangle identity makes `ψ ↦ η ≫ f ◁ ψ` injective,
it acts trivially there, and so `η` and `ε` are an adjunction as soon as scalars are detected on
`g`.  No adjoint of `f` is assumed.

## Main results

* `CobordismProgram.Noncompact.unit_comp_leftZigzag_whiskerRight`
* `CobordismProgram.Noncompact.exists_adjunction_of_rightTriangle`
-/

universe t w v u

open CategoryTheory Bicategory

namespace CobordismProgram.Noncompact

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}

/-- With the triangle identity on `g`, the zigzag on `f` fixes the unit. -/
theorem unit_comp_leftZigzag_whiskerRight
    (h : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv) :
    η ≫ ((λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom) ▷ g = η := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ η ≫ η ▷ (f ≫ g)) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = η ⊗≫ f ◁ rightZigzag η ε ⊗≫ 𝟙 _ := by bicategory
    _ = η := by rw [h]; bicategory

variable {M : Type t}

/-- **A unit with one triangle identity is that of an adjunction**, when scalars act surjectively
on the left edge and their action on the right edge detects the identity. -/
theorem exists_adjunction_of_rightTriangle
    (h : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv) (r : M → (𝟙 b ⟶ 𝟙 b))
    (hf : Function.Surjective fun m => idEndActRight (r m) (𝟙 f))
    (hg : ∀ m, idEndAct (r m) (𝟙 g) = 𝟙 g → r m = 𝟙 _) :
    ∃ adj : f ⊣ g, adj.unit = η ∧ adj.counit = ε := by
  obtain ⟨m, hm⟩ := hf ((λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom)
  change idEndActRight (r m) (𝟙 f) = _ at hm
  have : IsIso (g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g) := by
    rw [show g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g = rightZigzag η ε by
      simp [rightZigzag, bicategoricalComp], h]
    infer_instance
  have hr : idEndAct (r m) (𝟙 g) = 𝟙 g := by
    refine CobordismGeneral.Universal.injective_comp_whiskerLeft_of_rightZigzag (f := f) (η := η)
      ε g ?_
    change η ≫ f ◁ idEndAct (r m) (𝟙 g) = η ≫ f ◁ 𝟙 g
    rw [← idEndActRight_whiskerRight, hm, unit_comp_leftZigzag_whiskerRight h, whiskerLeft_id,
      Category.comp_id]
  rw [hg m hr, idEndActRight_id] at hm
  have hl : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv := by
    simpa using congrArg (fun x => (λ_ f).hom ≫ x ≫ (ρ_ f).inv) hm.symm
  exact ⟨⟨η, ε, hl, h⟩, rfl, rfl⟩

end CobordismProgram.Noncompact

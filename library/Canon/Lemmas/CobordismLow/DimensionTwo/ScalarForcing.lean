import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarSlide
import Canon.Lemmas.CobordismLow.DimensionTwo.UnitDefect

/-!
# A unit with one triangle identity is forced to be universal

Let `f ⊣ g₀` and let `η : 𝟙 a ⟶ f ≫ g` have a counit with one triangle identity. Then `g` is a
retract of `g₀`, and the idempotent of this retraction is the identity when scalars act
surjectively on `f` and their action on `g` detects the identity. So `η` is the unit of an
adjunction. This is the case of the evaluations and coevaluations twisted by invertible
endomorphisms, for the scalars of the object: one cancelling pair makes a cap universal.

## Main results

* `CategoryTheory.Bicategory.Adjunction.unit_comp_whiskerLeft_bijective`.
* `CategoryTheory.Bicategory.exists_adjunction_of_right_triangle`.
-/

universe t w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Composing the unit with the 2-morphisms out of the right adjoint gives each 2-morphism
`𝟙 a ⟶ f ≫ h` exactly once. -/
theorem Adjunction.unit_comp_whiskerLeft_bijective {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (h : b ⟶ a) : Function.Bijective fun φ : g ⟶ h => adj.unit ≫ f ◁ φ := by
  have hb := ((Iso.homFromEquiv (Z := h) (ρ_ g).symm).trans
    (adj.homEquiv₁ (g := 𝟙 a) (h := h)).symm).bijective
  convert hb using 2 with φ
  simp [homEquiv₁_symm_apply, Iso.homFromEquiv, unitors_inv_equal]

variable {M : Type t}

/-- A unit with a counit for the triangle identity on the right adjoint is universal, when the
left adjoint has a right adjoint, scalars act surjectively on it, and they detect the identity on
`g`. -/
theorem exists_adjunction_of_right_triangle {f : a ⟶ b} {g g₀ : b ⟶ a} (adj : f ⊣ g₀)
    {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv) (r : M → (𝟙 b ⟶ 𝟙 b))
    (hf : Function.Surjective fun m => idEndActRight (r m) (𝟙 f))
    (hg : ∀ m, idEndAct (r m) (𝟙 g) = 𝟙 g → r m = 𝟙 _) :
    ∃ adj' : f ⊣ g, adj'.unit = η ∧ adj'.counit = ε := by
  obtain ⟨φ, hφ : adj.unit ≫ f ◁ φ = η⟩ := (adj.unit_comp_whiskerLeft_bijective g).2 η
  let ψ : g ⟶ g₀ := 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ ε ▷ g₀ ⊗≫ 𝟙 _
  have hψ : ψ ≫ φ = 𝟙 g := by
    calc
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ (ε ▷ g₀ ≫ 𝟙 b ◁ φ) ⊗≫ 𝟙 _ := by
        simp only [ψ]; bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag (adj.unit ≫ f ◁ φ) ε ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 g := by
        rw [hφ, h]; bicategory
  have he : φ ≫ ψ = 𝟙 g₀ := by
    obtain ⟨χ, hχ : adj.unit ≫ χ ▷ g₀ = adj.unit ≫ f ◁ (φ ≫ ψ)⟩ :=
      adj.unit_comp_whiskerRight_bijective.2 (adj.unit ≫ f ◁ (φ ≫ ψ))
    obtain ⟨m, rfl⟩ := hf χ
    rw [idEndActRight_whiskerRight] at hχ
    have e : idEndAct (r m) (𝟙 g₀) = φ ≫ ψ := (adj.unit_comp_whiskerLeft_bijective g₀).1 hχ
    have h₁ : idEndAct (r m) φ = φ := by
      have := congrArg (· ≫ φ) e
      simpa only [idEndAct_comp, Category.id_comp, Category.assoc, hψ, Category.comp_id] using this
    have h₂ : idEndAct (r m) (𝟙 g) = 𝟙 g := by
      have := congrArg (ψ ≫ ·) h₁
      simpa only [comp_idEndAct, hψ] using this
    rw [← e, hg m h₂, idEndAct_id]
  have h' : leftZigzag η (ψ ▷ f ≫ adj.counit) = (λ_ f).hom ≫ (ρ_ f).inv := by
    calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ f ◁ ((φ ≫ ψ) ▷ f) ⊗≫ f ◁ adj.counit ⊗≫ 𝟙 _ := by
        rw [← hφ]; bicategory
      _ = leftZigzag adj.unit adj.counit := by
        rw [he]; bicategory
      _ = _ := adj.left_triangle
  rw [counit_eq_of_triangles h' h] at h'
  exact ⟨⟨η, ε, h', h⟩, rfl, rfl⟩

end CategoryTheory.Bicategory

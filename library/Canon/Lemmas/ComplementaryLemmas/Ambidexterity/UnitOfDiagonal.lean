import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.MateOfDiagonal

/-!
# The counit that a diagonal defines and the unit

Let `L ⊣ F` and `Q ⊣ P₁` be adjunctions in a bicategory and `E ⊣ D` the adjunction of a common
section of `P₁` and `P₂`. The unit of `L ⊣ F` factors through the mate `P₂ Q ⟶ L F`. So a
transformation `ν : L F ⟶ 𝟙` that is defined by a 2-morphism `μ : 𝟙 ⟶ D E` is a retraction of the
unit, if the counit `D E ⟶ 𝟙` followed by `μ` is the identity.

## Main results

* `ComplementaryLemmas.unit_comp_of_diagonal`: the unit followed by `ν` is the identity.
* `ComplementaryLemmas.counit_comp_unit_of_inverse`: when the counit followed by `μ` is the identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type u} [Bicategory.{w, v} B] {a b p : B} {L : a ⟶ b} {F : b ⟶ a}
  {P₁ P₂ : a ⟶ p} {Q : p ⟶ a} {D : p ⟶ a} {E : a ⟶ p}

/-- Let `L ⊣ F` and `F ⊣ L`. If the unit of the first adjunction is a retraction of the counit of
the second, then the counit of the first followed by the unit of the second is the identity. -/
theorem counit_comp_unit_of_inverse (A : L ⊣ F) (A' : F ⊣ L) (h : A'.counit ≫ A.unit = 𝟙 _) :
    A.counit ≫ A'.unit = 𝟙 _ := by
  have h₁ : L ◁ A'.unit = 𝟙 _ ⊗≫ A.unit ▷ L ⊗≫ 𝟙 _ := by
    calc L ◁ A'.unit = L ◁ A'.unit ⊗≫ (𝟙 (L ≫ F)) ▷ L ⊗≫ 𝟙 _ := by bicategory
      _ = (rightZigzag A'.unit A'.counit) ⊗≫ A.unit ▷ L ⊗≫ 𝟙 _ := by
        rw [← h]; dsimp only [rightZigzag]; bicategory
      _ = _ := by rw [A'.right_triangle]; bicategory
  calc A.counit ≫ A'.unit = 𝟙 _ ⊗≫ (A.counit ▷ 𝟙 b ≫ 𝟙 b ◁ A'.unit) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ (L ◁ A'.unit) ⊗≫ A.counit ▷ (F ≫ L) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (rightZigzag A.unit A.counit) ▷ L ⊗≫ 𝟙 _ := by
      rw [h₁]; dsimp only [rightZigzag]; bicategory
    _ = _ := by rw [A.right_triangle]; bicategory

/-- The unit of `L ⊣ F` factors through the mate of `θ` when `θ D` is `F (P₂ D ≅ 𝟙 ⟶ P₁ D)` and the
2-morphism `E Q ⟶ 𝟙` adjunct to `𝟙 ⟶ P₁ D` is invertible. -/
theorem comp_mateEquiv_symm_eq_unit (A : L ⊣ F) (A₁ : Q ⊣ P₁) (φ : D ≫ E ⟶ 𝟙 p)
    (e₁ : 𝟙 a ⟶ P₁ ≫ D) (e₂ : P₂ ≫ D ≅ 𝟙 a) (θ : F ≫ P₂ ⟶ F ≫ P₁)
    (hθ : θ ▷ D = (α_ _ _ _).hom ≫ F ◁ (e₂.hom ≫ e₁) ≫ (α_ _ _ _).inv) (c : E ≫ Q ≅ 𝟙 a)
    (hc : c.hom = 𝟙 _ ⊗≫ e₁ ▷ (E ≫ Q) ⊗≫ P₁ ◁ φ ▷ Q ⊗≫ A₁.counit) :
    (c.inv ⊗≫ e₂.inv ▷ (E ≫ Q) ⊗≫ P₂ ◁ φ ▷ Q ⊗≫ 𝟙 (P₂ ≫ Q)) ≫ (mateEquiv A A₁).symm θ =
      A.unit := by
  calc _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (c.inv ⊗≫ e₂.inv ▷ (E ≫ Q) ⊗≫ P₂ ◁ φ ▷ Q ⊗≫ 𝟙 (P₂ ≫ Q)) ≫
          A.unit ▷ (P₂ ≫ Q)) ⊗≫ L ◁ θ ▷ Q ⊗≫ L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        rw [mateEquiv_symm_apply']
        bicategory
    _ = 𝟙 _ ⊗≫ A.unit ⊗≫ L ◁ F ◁ (c.inv ⊗≫ e₂.inv ▷ (E ≫ Q)) ⊗≫
          L ◁ ((F ≫ P₂) ◁ (φ ▷ Q) ≫ θ ▷ (𝟙 p ≫ Q)) ⊗≫ L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ A.unit ⊗≫ L ◁ F ◁ (c.inv ⊗≫ e₂.inv ▷ (E ≫ Q)) ⊗≫ L ◁ (θ ▷ D) ▷ (E ≫ Q) ⊗≫
          L ◁ F ◁ P₁ ◁ φ ▷ Q ⊗≫ L ◁ F ◁ A₁.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ A.unit ⊗≫ L ◁ F ◁ (c.inv ⊗≫ (e₂.inv ≫ e₂.hom) ▷ (E ≫ Q) ⊗≫
          (𝟙 (E ≫ Q) ⊗≫ e₁ ▷ (E ≫ Q) ⊗≫ P₁ ◁ φ ▷ Q ⊗≫ A₁.counit)) ⊗≫ 𝟙 _ := by
        rw [hθ]
        bicategory
    _ = 𝟙 _ ⊗≫ A.unit ⊗≫ L ◁ F ◁ (c.inv ≫ c.hom) ⊗≫ 𝟙 _ := by
        rw [← hc, e₂.inv_hom_id]
        bicategory
    _ = _ := by
        rw [c.inv_hom_id]
        bicategory

/-- If `φ` followed by `μ` is the identity, then so is `𝟙 ≅ P₂ D E Q ⟶ P₂ Q ⟶ P₂ D E Q ≅ 𝟙`. -/
theorem whisker_comp_inverse (φ : D ≫ E ⟶ 𝟙 p) (μ : 𝟙 p ⟶ D ≫ E) (hμ : φ ≫ μ = 𝟙 _)
    (e₂ : P₂ ≫ D ≅ 𝟙 a) (c : E ≫ Q ≅ 𝟙 a) :
    (c.inv ⊗≫ e₂.inv ▷ (E ≫ Q) ⊗≫ P₂ ◁ φ ▷ Q ⊗≫ 𝟙 (P₂ ≫ Q)) ≫
      P₂ ◁ ((λ_ Q).inv ≫ μ ▷ Q ≫ (α_ D E Q).hom) ≫ (α_ P₂ D (E ≫ Q)).inv ≫
        e₂.hom ▷ (E ≫ Q) ≫ (λ_ (E ≫ Q)).hom ≫ c.hom = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ c.inv ⊗≫ e₂.inv ▷ (E ≫ Q) ⊗≫ P₂ ◁ (φ ≫ μ) ▷ Q ⊗≫ e₂.hom ▷ (E ≫ Q) ⊗≫
        c.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c.inv ⊗≫ (e₂.inv ≫ e₂.hom) ▷ (E ≫ Q) ⊗≫ c.hom ⊗≫ 𝟙 _ := by
        rw [hμ]
        bicategory
    _ = 𝟙 _ ⊗≫ (c.inv ≫ c.hom) ⊗≫ 𝟙 _ := by
        rw [e₂.inv_hom_id]
        bicategory
    _ = _ := by
        rw [c.inv_hom_id]
        bicategory

section Kernel

variable (A : L ⊣ F) (A₁ : Q ⊣ P₁) (A₂ : E ⊣ D) {S S' : a ⟶ a} (A₀ : S' ⊣ S) (u : S ≅ 𝟙 a)
  {H : b ⟶ p} {T : b ⟶ a} (k : T ≅ H ≫ D) (s : T ≅ F ≫ S) (t₁ : H ≅ F ≫ P₁) (t₂ : H ≅ F ≫ P₂)
  (d₁ : S ≅ P₁ ≫ D) (d₂ : S ≅ P₂ ≫ D)
  (h₁ : k.hom ≫ t₁.hom ▷ D ≫ (α_ _ _ _).hom = s.hom ≫ F ◁ d₁.hom)
  (h₂ : k.hom ≫ t₂.hom ▷ D ≫ (α_ _ _ _).hom = s.hom ≫ F ◁ d₂.hom)
  (μ : 𝟙 p ⟶ D ≫ E)

include h₁ h₂

/-- If the counit of the diagonal followed by `μ` is the identity, the unit followed by the
transformation that `μ` defines is the identity. -/
theorem unit_comp_of_diagonal (hμ : A₂.counit ≫ μ = 𝟙 _)
    [IsIso ((mateEquiv A A₁).symm (t₂.inv ≫ t₁.hom))] {ν : L ≫ F ⟶ 𝟙 a}
    (hν : ν = inv ((mateEquiv A A₁).symm (t₂.inv ≫ t₁.hom)) ≫
      P₂ ◁ ((λ_ Q).inv ≫ μ ▷ Q ≫ (α_ D E Q).hom) ≫ (α_ P₂ D (E ≫ Q)).inv ≫
        (d₂.inv ≫ u.hom) ▷ (E ≫ Q) ≫ (λ_ (E ≫ Q)).hom ≫
        ((conjugateIsoEquiv A₀ (A₂.comp A₁)).symm d₁).hom ≫
        ((conjugateIsoEquiv (Adjunction.id a) A₀).symm u.symm).hom) :
    A.unit ≫ ν = 𝟙 _ := by
  have hκ := comp_mateEquiv_symm_eq_unit A A₁ A₂.counit (u.inv ≫ d₁.hom) (d₂.symm ≪≫ u)
    (t₂.inv ≫ t₁.hom) (by
      rw [whiskerRight_inv_comp_of_cocycle k s t₁ t₂ d₁ d₂ h₁ h₂]
      simp) ((conjugateIsoEquiv A₀ (A₂.comp A₁)).symm d₁ ≪≫
        (conjugateIsoEquiv (Adjunction.id a) A₀).symm u.symm)
    ((conjugateEquiv_symm_comp _ _ _ _ _).trans (conjugateEquiv_symm_id_comp _ _ _))
  rw [← hκ, Category.assoc, hν, IsIso.hom_inv_id_assoc]
  exact whisker_comp_inverse A₂.counit μ hμ (d₂.symm ≪≫ u) _

end Kernel

end ComplementaryLemmas

import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Strips

/-!
# Oriented mates of framed cells over units and counits

A framed cell over the oriented class of a unit or of a counit of an adjunction is that unit or
counit composed with a whiskered cell, and the whiskered cell lies over an identification: its
oriented class is computed by the same pasting as that of the unit or counit alone.

## Main results

* `CobordismLow.FramedTwoCell.exists_eq_unit_comp_whiskerRight_of_heq` and its mirror
  `CobordismLow.FramedTwoCell.exists_eq_whiskerRight_comp_counit_of_heq`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.FramedTwoCell

open Generation

variable {b c : FramedPoints}

/-- A class under a framed class is heterogeneously equal to the oriented class. -/
theorem Underlies.heq_oriented {X Y : FramedPoints} {X' Y' : Canon.BordismPoints ℤˣ}
    {M N : X ⟶ Y} {A B : X' ⟶ Y'} {η : M ⟶ N} {T : A ⟶ B} (h : Underlies η T) :
    HEq T (FramedTwoCell.oriented η) := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  exact heq_of_eq h.eq_oriented

/-- A class with an identity under it has an identification as oriented class. -/
theorem Underlies.oriented_eq_eqToHom {X Y : FramedPoints} {X' Y' : Canon.BordismPoints ℤˣ}
    {M N : X ⟶ Y} {A : X' ⟶ Y'} {η : M ⟶ N} (h : Underlies η (𝟙 A))
    (hMN : FramedBordism.oriented M = FramedBordism.oriented N) :
    FramedTwoCell.oriented η = CategoryTheory.eqToHom hMN := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  rw [← eq_of_heq (h.heq_oriented.symm.trans (eqToHom_heq_id_dom _ _ hMN).symm)]

variable {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)

/-- A class over the unit into a composite ending in the right adjoint is the unit followed by a
whiskered class over an identification. -/
theorem exists_eq_unit_comp_whiskerRight_of_heq {h : b ⟶ c}
    (hlh : FramedBordism.oriented l = FramedBordism.oriented h) (θ : 𝟙 b ⟶ h ≫ r)
    (hθ : HEq (FramedTwoCell.oriented θ) (FramedTwoCell.oriented adj.unit)) :
    ∃ j : l ⟶ h, θ = adj.unit ≫ j ▷ r ∧
      FramedTwoCell.oriented j = CategoryTheory.eqToHom hlh := by
  have hl : FramedBordism.Underlies l (FramedBordism.oriented l) := .oriented l
  have hr : FramedBordism.Underlies r (FramedBordism.oriented r) := .oriented r
  have hh : FramedBordism.Underlies h (FramedBordism.oriented l) := hlh ▸ .oriented h
  obtain ⟨C, hC⟩ := Underlies.exists_cell (hr.comp hl) (.id hl.target) adj.counit
  obtain ⟨T, hT⟩ := Underlies.exists_cell (.id hl.source) (hl.comp hr) adj.unit
  obtain ⟨T', hT'⟩ := Underlies.exists_cell (.id hl.source) (hh.comp hr) θ
  obtain rfl := eq_of_heq (hT'.heq_oriented.trans (hθ.trans hT.heq_oriented.symm))
  obtain ⟨j, rfl⟩ := (bijective_unit_comp_whiskerRight adj h).surjective θ
  refine ⟨j, rfl, Underlies.oriented_eq_eqToHom
    (A := FramedBordism.oriented l) ?_ hlh⟩
  have key : ∀ (g : b ⟶ c) (k : l ⟶ g), k = (λ_ l).inv ≫ (adj.unit ≫ k ▷ r) ▷ l ≫
      (α_ g r l).hom ≫ g ◁ adj.counit ≫ (ρ_ g).hom := fun g k ↦ by
    rw [← Adjunction.homEquiv₂_symm_apply, Iso.eq_inv_comp, Equiv.eq_symm_apply,
      Adjunction.homEquiv₂_apply]
    bicategory
  have h₀ := (((Underlies.leftUnitor hl).inv (e := λ_ l)).comp ((hT.whiskerRight hl).comp
    ((Underlies.associator hl hr hl).comp
      ((Underlies.whiskerLeft hl hC).comp (Underlies.rightUnitor hl)))))
  have h₁ := (((Underlies.leftUnitor hl).inv (e := λ_ l)).comp ((hT'.whiskerRight hl).comp
    ((Underlies.associator hh hr hl).comp
      ((Underlies.whiskerLeft hh hC).comp (Underlies.rightUnitor hh)))))
  rw [← key h j] at h₁
  have he := key l (𝟙 l)
  rw [Bicategory.id_whiskerRight, Category.comp_id adj.unit] at he
  rw [← he] at h₀
  rwa [h₀.unique (.id hl)] at h₁

/-- A class over the counit out of a composite ending in the left adjoint is a whiskered class
over an identification followed by the counit. -/
theorem exists_eq_whiskerRight_comp_counit_of_heq {h : c ⟶ b}
    (hhr : FramedBordism.oriented h = FramedBordism.oriented r) (θ : h ≫ l ⟶ 𝟙 c)
    (hθ : HEq (FramedTwoCell.oriented θ) (FramedTwoCell.oriented adj.counit)) :
    ∃ j : h ⟶ r, θ = j ▷ l ≫ adj.counit ∧
      FramedTwoCell.oriented j = CategoryTheory.eqToHom hhr := by
  have hl : FramedBordism.Underlies l (FramedBordism.oriented l) := .oriented l
  have hr : FramedBordism.Underlies r (FramedBordism.oriented r) := .oriented r
  have hh : FramedBordism.Underlies h (FramedBordism.oriented r) := hhr ▸ .oriented h
  obtain ⟨C, hC⟩ := Underlies.exists_cell (.id hl.source) (hl.comp hr) adj.unit
  obtain ⟨T, hT⟩ := Underlies.exists_cell (hr.comp hl) (.id hl.target) adj.counit
  obtain ⟨T', hT'⟩ := Underlies.exists_cell (hh.comp hl) (.id hl.target) θ
  obtain rfl := eq_of_heq (hT'.heq_oriented.trans (hθ.trans hT.heq_oriented.symm))
  obtain ⟨j, rfl⟩ := (bijective_whiskerRight_comp_counit adj h).surjective θ
  refine ⟨j, rfl, Underlies.oriented_eq_eqToHom
    (A := FramedBordism.oriented r) ?_ hhr⟩
  have key : ∀ (g : c ⟶ b) (k : g ⟶ r), k = (ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ g l r).inv ≫
      (k ▷ l ≫ adj.counit) ▷ r ≫ (λ_ r).hom := fun g k ↦ by
    rw [← Category.assoc (α_ g l r).inv, ← Category.assoc (g ◁ adj.unit),
      ← Category.assoc (ρ_ g).inv, ← Adjunction.homEquiv₂_apply, ← Iso.comp_inv_eq,
      ← Equiv.symm_apply_eq, Adjunction.homEquiv₂_symm_apply]
    bicategory
  have h₀ := (((Underlies.rightUnitor hr).inv (e := ρ_ r)).comp
    ((Underlies.whiskerLeft hr hC).comp (((Underlies.associator hr hl hr).inv (e := α_ r l r)).comp
      ((hT.whiskerRight hr).comp (Underlies.leftUnitor hr)))))
  have h₁ := (((Underlies.rightUnitor hh).inv (e := ρ_ h)).comp
    ((Underlies.whiskerLeft hh hC).comp (((Underlies.associator hh hl hr).inv (e := α_ h l r)).comp
      ((hT'.whiskerRight hr).comp (Underlies.leftUnitor hr)))))
  rw [← key h j] at h₁
  have he := key r (𝟙 r)
  rw [Bicategory.id_whiskerRight, Category.id_comp adj.counit] at he
  rw [← he] at h₀
  rwa [h₀.unique (.id hr)] at h₁

end CobordismLow.FramedTwoCell

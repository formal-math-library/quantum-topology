/-
Invertibility of mates between equivalences.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Mates of invertible squares over equivalences

* `CategoryTheory.Bicategory.isIso_mateEquiv`: the mate of an invertible square whose vertical
  1-cells are equivalences is invertible.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Left whiskering with a 1-cell that has a left inverse up to an invertible 2-cell reflects
invertible 2-cells. -/
theorem isIso_of_isIso_whiskerLeft {a b c : B} {u : a ⟶ b} {u' : b ⟶ a} (i : u' ≫ u ≅ 𝟙 b)
    {p q : b ⟶ c} (x : p ⟶ q) [IsIso (u ◁ x)] : IsIso x := by
  have key : x = (λ_ p).inv ≫ i.inv ▷ p ≫ (α_ u' u p).hom ≫ u' ◁ u ◁ x ≫
      (α_ u' u q).inv ≫ i.hom ▷ q ≫ (λ_ q).hom := by
    calc
      x = (λ_ p).inv ≫ (𝟙 b ◁ x ≫ i.inv ▷ q) ≫ i.hom ▷ q ≫ (λ_ q).hom := by
        simp
      _ = (λ_ p).inv ≫ (i.inv ▷ p ≫ (u' ≫ u) ◁ x) ≫ i.hom ▷ q ≫ (λ_ q).hom := by
        rw [whisker_exchange]
      _ = _ := by
        bicategory
  rw [key]
  infer_instance

/-- Right whiskering with a 1-cell that has a right inverse up to an invertible 2-cell reflects
invertible 2-cells. -/
theorem isIso_of_isIso_whiskerRight {a b c : B} {u : b ⟶ c} {u' : c ⟶ b} (i : u ≫ u' ≅ 𝟙 b)
    {p q : a ⟶ b} (x : p ⟶ q) [IsIso (x ▷ u)] : IsIso x := by
  have key : x = (ρ_ p).inv ≫ p ◁ i.inv ≫ (α_ p u u').inv ≫ (x ▷ u) ▷ u' ≫
      (α_ q u u').hom ≫ q ◁ i.hom ≫ (ρ_ q).hom := by
    calc
      x = (ρ_ p).inv ≫ (x ▷ 𝟙 b ≫ q ◁ i.inv) ≫ q ◁ i.hom ≫ (ρ_ q).hom := by
        simp
      _ = (ρ_ p).inv ≫ (p ◁ i.inv ≫ x ▷ (u ≫ u')) ≫ q ◁ i.hom ≫ (ρ_ q).hom := by
        rw [whisker_exchange]
      _ = _ := by
        bicategory
  rw [key]
  infer_instance

/-- The mate of an invertible 2-cell in a square whose two vertical 1-cells are equivalences
is invertible: with adjoint inverses of the two equivalences the mate of the mate is the
conjugate of the 2-cell, which is invertible, and it differs from the mate by whiskering with
the inverses and by invertible units and counits. -/
theorem isIso_mateEquiv {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c}
    {l₂ : e ⟶ f} {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (hg : IsEquivalence g)
    (hh : IsEquivalence h) (σ : g ≫ l₂ ⟶ l₁ ≫ h) [IsIso σ] :
    IsIso (mateEquiv adj₁ adj₂ σ) := by
  obtain ⟨g', ⟨ηg⟩, ⟨εg⟩⟩ := hg
  obtain ⟨h', ⟨ηh⟩, ⟨εh⟩⟩ := hh
  let Eg := Equivalence.mkOfAdjointifyCounit ηg εg
  let Eh := Equivalence.mkOfAdjointifyCounit ηh εh
  let adj₃ : g ⊣ g' := ⟨Eg.unit.hom, Eg.counit.hom, Eg.left_triangle_hom, Eg.right_triangle_hom⟩
  let adj₄ : h ⊣ h' := ⟨Eh.unit.hom, Eh.counit.hom, Eh.left_triangle_hom, Eh.right_triangle_hom⟩
  have i₁ : IsIso (mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ σ)) := by
    rw [iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adj₃ adj₄ σ]
    infer_instance
  have : IsIso adj₃.unit := inferInstanceAs (IsIso ηg.hom)
  have : IsIso adj₄.counit := inferInstanceAs (IsIso Eh.counit.hom)
  rw [mateEquiv_apply'] at i₁
  simp only [bicategoricalComp, isIso_comp_left_iff, isIso_comp_right_iff] at i₁
  have : IsIso (mateEquiv adj₁ adj₂ σ ▷ g') :=
    isIso_of_isIso_whiskerLeft (u := h') (u' := h) ηh.symm _
  exact isIso_of_isIso_whiskerRight (u := g') (u' := g) εg _

end CategoryTheory.Bicategory

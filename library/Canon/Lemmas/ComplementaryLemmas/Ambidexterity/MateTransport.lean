import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Mates and transports

Let `L ⊣ R` and `L' ⊣ R'` be adjunctions in a bicategory and `θ : R ≫ G' ⟶ G ≫ R'` a 2-cell.  If
`θ` is compatible with 2-cells to a further object `e`, then so is its mate.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type*} [Bicategory B] {a b c d e e' : B}

/-- The mate of a 2-cell that joins two factorisations joins the transposed factorisations. -/
theorem mate_transport {Sa : a ⟶ e} {Sb : b ⟶ e} {Sc : c ⟶ e} {Sd : d ⟶ e} {L : b ⟶ d} {R : d ⟶ b}
    (A : Bicategory.Adjunction L R) {L' : a ⟶ c} {R' : c ⟶ a} (A' : Bicategory.Adjunction L' R')
    {G' : b ⟶ a} {G : d ⟶ c} (θ : R ≫ G' ⟶ G ≫ R') {P : Sb ⟶ L ≫ Sd} {P' : Sa ⟶ L' ≫ Sc}
    {Q : R ≫ Sb ⟶ Sd} {Q' : R' ≫ Sa ⟶ Sc} {W' : G' ≫ Sa ⟶ Sb} {W : G ≫ Sc ⟶ Sd}
    (hP : A.homEquiv₁ P = Q) (hP' : A'.homEquiv₁ P' = Q')
    (hθ : θ ▷ Sa ≫ (α_ G R' Sa).hom ≫ G ◁ Q' ≫ W = (α_ R G' Sa).hom ≫ R ◁ W' ≫ Q) :
    G' ◁ P' ≫ (α_ G' L' Sc).inv ≫ (mateEquiv A A').symm θ ▷ Sc ≫ (α_ L G Sc).hom ≫ L ◁ W =
      W' ≫ P := by
  obtain rfl : P = A.homEquiv₁.symm Q := by rw [← hP, Equiv.symm_apply_apply]
  calc _ = 𝟙 _ ⊗≫ (G' ◁ P' ≫ (A.homEquiv₁.symm θ) ▷ (L' ≫ Sc)) ⊗≫
          L ◁ G ◁ (A'.counit ▷ Sc) ⊗≫ L ◁ W := by
        rw [mateEquiv_symm_apply, Adjunction.homEquiv₂_symm_apply]; bicategory
    _ = (A.homEquiv₁.symm θ) ▷ Sa ⊗≫ L ◁ G ◁ A'.homEquiv₁ P' ⊗≫ L ◁ W := by
        rw [whisker_exchange, Adjunction.homEquiv₁_apply]; bicategory
    _ = 𝟙 _ ⊗≫ A.unit ▷ (G' ≫ Sa) ⊗≫ L ◁ (θ ▷ Sa ≫ (α_ G R' Sa).hom ≫ G ◁ Q' ≫ W) := by
        rw [hP', Adjunction.homEquiv₁_symm_apply]; bicategory
    _ = 𝟙 _ ⊗≫ (A.unit ▷ (G' ≫ Sa) ≫ (L ≫ R) ◁ W') ⊗≫ L ◁ Q := by
        rw [hθ]; bicategory
    _ = _ := by
        rw [← whisker_exchange, Adjunction.homEquiv₁_symm_apply]; bicategory

/-- Transposition commutes with whiskering on the right. -/
theorem homEquiv₁_whiskerRight {S : a ⟶ e} {T : b ⟶ e} {L : a ⟶ b} {R : b ⟶ a}
    (A : Bicategory.Adjunction L R) (P : S ⟶ L ≫ T) (M : e ⟶ e') :
    A.homEquiv₁ (P ▷ M ≫ (α_ L T M).hom) = (α_ R S M).inv ≫ A.homEquiv₁ P ▷ M := by
  rw [Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_apply]
  bicategory

/-- The unit of an adjunction transposes `P` to `Q` if it joins the two. -/
theorem homEquiv₁_eq_of_unit {S : a ⟶ e} {T : b ⟶ e} {L : a ⟶ b} {R : b ⟶ a}
    (A : Bicategory.Adjunction L R) {P : S ⟶ L ≫ T} {Q : R ≫ S ⟶ T}
    (h : A.unit ▷ S ≫ (α_ L R S).hom ≫ L ◁ Q = (λ_ S).hom ≫ P) : A.homEquiv₁ P = Q := by
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv₁_symm_apply, h, Iso.inv_hom_id_assoc]

/-- Two isomorphisms that join the same 2-cell to two factorisations join these. -/
theorem inv_comp_hom_transport {Sa : a ⟶ e} {Sb : b ⟶ e} {Sc : c ⟶ e} {Sd : d ⟶ e} {K : d ⟶ a}
    {R : d ⟶ b} {G' : b ⟶ a} {G : d ⟶ c} {R' : c ⟶ a} (φ₁ : K ≅ G ≫ R') (φ₂ : K ≅ R ≫ G')
    {Q : R ≫ Sb ⟶ Sd} {Q' : R' ≫ Sa ⟶ Sc} {W' : G' ≫ Sa ⟶ Sb} {W : G ≫ Sc ⟶ Sd}
    {Z : K ≫ Sa ⟶ Sd} (h₁ : φ₁.hom ▷ Sa ≫ (α_ G R' Sa).hom ≫ G ◁ Q' ≫ W = Z)
    (h₂ : φ₂.hom ▷ Sa ≫ (α_ R G' Sa).hom ≫ R ◁ W' ≫ Q = Z) :
    (φ₂.inv ≫ φ₁.hom) ▷ Sa ≫ (α_ G R' Sa).hom ≫ G ◁ Q' ≫ W =
      (α_ R G' Sa).hom ≫ R ◁ W' ≫ Q := by
  rw [comp_whiskerRight, Category.assoc, h₁, ← h₂, inv_hom_whiskerRight_assoc]

end ComplementaryLemmas

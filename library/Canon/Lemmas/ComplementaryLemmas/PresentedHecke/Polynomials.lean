import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.Layers

/-!
# Polynomials in the regions of a Soergel graph

Polynomials in the leftmost and in the rightmost region slide along every morphism, multiply, and
are compared in the region between two objects.
-/

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {C : Type*} [Category C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)

/-- A polynomial in the leftmost region slides along every morphism. -/
@[reassoc]
theorem polyLeft_comp (f : SymmetricAlgebra k (Dual k h)) {X Y : C} (φ : X ⟶ Y) :
    G.polyLeft f X ≫ φ = φ ≫ G.polyLeft f Y := by
  simp only [SoergelGenerators.polyLeft, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- Two polynomials in the leftmost region multiply. -/
@[reassoc]
theorem polyLeft_comp_polyLeft (f g : SymmetricAlgebra k (Dual k h)) (X : C) :
    G.polyLeft f X ≫ G.polyLeft g X = G.polyLeft (g * f) X := by
  have : (G.box (g * f) : 𝟙_ C ⟶ 𝟙_ C) = G.box f ≫ G.box g := by rw [map_mul]; rfl
  simp only [SoergelGenerators.polyLeft, Category.assoc, Iso.hom_inv_id_assoc, this,
    comp_whiskerRight]

/-- The polynomial `1` is the empty picture. -/
theorem polyLeft_one (X : C) : G.polyLeft 1 X = 𝟙 X := by
  have : (G.box 1 : 𝟙_ C ⟶ 𝟙_ C) = 𝟙 _ := by rw [map_one]; rfl
  simp [SoergelGenerators.polyLeft, this]

/-- In the empty region the polynomial is the box. -/
theorem polyLeft_unit (f : SymmetricAlgebra k (Dual k h)) : G.polyLeft f (𝟙_ C) = G.box f := by
  have key (b : 𝟙_ C ⟶ 𝟙_ C) : (λ_ _).inv ≫ b ▷ 𝟙_ C ≫ (λ_ _).hom = b := by monoidal
  exact key _

/-- In the empty region the polynomial is the box, also when put at the right. -/
theorem polyRight_unit (f : SymmetricAlgebra k (Dual k h)) : G.polyRight f (𝟙_ C) = G.box f := by
  have key (b : 𝟙_ C ⟶ 𝟙_ C) : (ρ_ _).inv ≫ 𝟙_ C ◁ b ≫ (ρ_ _).hom = b := by monoidal
  exact key _

/-- The leftmost region of a tensor product is the one of its left factor. -/
theorem polyLeft_tensor (f : SymmetricAlgebra k (Dual k h)) (X Y : C) :
    G.polyLeft f (X ⊗ Y) = G.polyLeft f X ▷ Y := by
  have key (b : 𝟙_ C ⟶ 𝟙_ C) : (λ_ _).inv ≫ b ▷ (X ⊗ Y) ≫ (λ_ _).hom =
      ((λ_ _).inv ≫ b ▷ X ≫ (λ_ _).hom) ▷ Y := by monoidal
  exact key _

/-- The rightmost region of a tensor product is the one of its right factor. -/
theorem polyRight_tensor (f : SymmetricAlgebra k (Dual k h)) (X Y : C) :
    G.polyRight f (X ⊗ Y) = X ◁ G.polyRight f Y := by
  have key (b : 𝟙_ C ⟶ 𝟙_ C) : (ρ_ _).inv ≫ (X ⊗ Y) ◁ b ≫ (ρ_ _).hom =
      X ◁ ((ρ_ _).inv ≫ Y ◁ b ≫ (ρ_ _).hom) := by monoidal
  exact key _

/-- The region between two strands is at the right of the one and at the left of the other. -/
theorem polyRight_whiskerRight (f : SymmetricAlgebra k (Dual k h)) (X Y : C) :
    G.polyRight f X ▷ Y = X ◁ G.polyLeft f Y := by
  have key (b : 𝟙_ C ⟶ 𝟙_ C) : ((ρ_ _).inv ≫ X ◁ b ≫ (ρ_ _).hom) ▷ Y =
      X ◁ ((λ_ _).inv ≫ b ▷ Y ≫ (λ_ _).hom) := by monoidal
  exact key _

end ComplementaryLemmas.SoergelCalculus

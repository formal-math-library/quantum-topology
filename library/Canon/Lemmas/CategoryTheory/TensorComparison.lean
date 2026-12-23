/-
Comparison of the values of a monoidal functor with chosen objects.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Comparing the values of a monoidal functor with chosen objects

Let `L` be a monoidal functor, and let morphisms from its values to chosen objects respect tensor
products and the unit. Then they are natural in the associators, in the unitors, in tensor products
of morphisms in which they are natural and, if `L` is braided, in the braidings. An isomorphism from
the value of an object that has a dual and its mate carry the values of the coevaluation and of the
evaluation to the coevaluation and the evaluation of the chosen objects.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] (L : A ⥤ B)

/-- Naturality at an isomorphism gives naturality at its inverse. -/
theorem map_inv_comp_eq {x y : A} {X Y : B} (f : x ≅ y) (g : X ≅ Y) (a : L.obj x ⟶ X)
    (b : L.obj y ⟶ Y) (h : L.map f.hom ≫ b = a ≫ g.hom) : L.map f.inv ≫ a = b ≫ g.inv := by
  rw [← cancel_epi (L.map f.hom), ← L.map_comp_assoc, f.hom_inv_id, reassoc_of% h, g.hom_inv_id,
    L.map_id, Category.id_comp, Category.comp_id]

variable [MonoidalCategory A] [MonoidalCategory B]

section Monoidal

variable [L.Monoidal]

/-- Morphisms that respect tensor products are natural in tensor products of morphisms. -/
theorem map_tensorHom_comp_eq {x y x' y' : A} {X Y X' Y' : B} {a : L.obj x ⟶ X} {b : L.obj y ⟶ Y}
    {a' : L.obj x' ⟶ X'} {b' : L.obj y' ⟶ Y'} {aa : L.obj (x ⊗ x') ⟶ X ⊗ X'}
    {bb : L.obj (y ⊗ y') ⟶ Y ⊗ Y'} (haa : μ L x x' ≫ aa = a ⊗ₘ a') (hbb : μ L y y' ≫ bb = b ⊗ₘ b')
    {f : x ⟶ y} {f' : x' ⟶ y'} {g : X ⟶ Y} {g' : X' ⟶ Y'} (h : L.map f ≫ b = a ≫ g)
    (h' : L.map f' ≫ b' = a' ≫ g') : L.map (f ⊗ₘ f') ≫ bb = aa ≫ (g ⊗ₘ g') := by
  rw [← cancel_epi (μ L x x'), reassoc_of% haa, ← Functor.LaxMonoidal.μ_natural_assoc, hbb,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, h']

/-- Morphisms that respect tensor products are natural in the associators. -/
theorem map_associator_comp_eq {x y z : A} {X Y Z : B} (a : L.obj x ⟶ X) (b : L.obj y ⟶ Y)
    (c : L.obj z ⟶ Z) (ab : L.obj (x ⊗ y) ⟶ X ⊗ Y) (bc : L.obj (y ⊗ z) ⟶ Y ⊗ Z)
    (abc : L.obj ((x ⊗ y) ⊗ z) ⟶ (X ⊗ Y) ⊗ Z) (abc' : L.obj (x ⊗ (y ⊗ z)) ⟶ X ⊗ (Y ⊗ Z))
    (hab : μ L x y ≫ ab = a ⊗ₘ b) (hbc : μ L y z ≫ bc = b ⊗ₘ c)
    (habc : μ L (x ⊗ y) z ≫ abc = ab ⊗ₘ c) (habc' : μ L x (y ⊗ z) ≫ abc' = a ⊗ₘ bc) :
    L.map (α_ x y z).hom ≫ abc' = abc ≫ (α_ X Y Z).hom := by
  rw [← cancel_epi (μ L (x ⊗ y) z), ← cancel_epi (μ L x y ▷ L.obj z),
    Functor.LaxMonoidal.associativity_assoc, habc', reassoc_of% habc, ← tensorHom_id,
    ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, hab, hbc,
    Category.id_comp, Category.id_comp, associator_naturality]

variable {x : A} {X : B} (a : L.obj x ⟶ X) (u : L.obj (𝟙_ A) ⟶ 𝟙_ B) (hu : ε L ≫ u = 𝟙 (𝟙_ B))

include hu in
/-- Morphisms that respect tensor products and the unit are natural in the left unitors. -/
theorem map_leftUnitor_comp_eq (ua : L.obj (𝟙_ A ⊗ x) ⟶ 𝟙_ B ⊗ X)
    (hua : μ L (𝟙_ A) x ≫ ua = u ⊗ₘ a) : L.map (λ_ x).hom ≫ a = ua ≫ (λ_ X).hom := by
  rw [← cancel_epi (μ L (𝟙_ A) x), ← cancel_epi (ε L ▷ L.obj x), reassoc_of% hua, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, hu, Category.id_comp, id_tensorHom, leftUnitor_naturality,
    tensorHom_id, Functor.LaxMonoidal.left_unitality, Category.assoc, Category.assoc]

include hu in
/-- Morphisms that respect tensor products and the unit are natural in the right unitors. -/
theorem map_rightUnitor_comp_eq (au : L.obj (x ⊗ 𝟙_ A) ⟶ X ⊗ 𝟙_ B)
    (hau : μ L x (𝟙_ A) ≫ au = a ⊗ₘ u) : L.map (ρ_ x).hom ≫ a = au ≫ (ρ_ X).hom := by
  rw [← cancel_epi (μ L x (𝟙_ A)), ← cancel_epi (L.obj x ◁ ε L), reassoc_of% hau, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, hu, Category.id_comp, tensorHom_id, rightUnitor_naturality,
    id_tensorHom, Functor.LaxMonoidal.right_unitality, Category.assoc, Category.assoc]

end Monoidal

/-- Morphisms that respect tensor products are natural in the braidings. -/
theorem map_braiding_comp_eq [BraidedCategory A] [BraidedCategory B] [L.Braided] {x y : A} {X Y : B}
    {a : L.obj x ⟶ X} {b : L.obj y ⟶ Y} {ab : L.obj (x ⊗ y) ⟶ X ⊗ Y} {ba : L.obj (y ⊗ x) ⟶ Y ⊗ X}
    (hab : μ L x y ≫ ab = a ⊗ₘ b) (hba : μ L y x ≫ ba = b ⊗ₘ a) :
    L.map (β_ x y).hom ≫ ba = ab ≫ (β_ X Y).hom := by
  rw [← cancel_epi (μ L x y), reassoc_of% hab, Functor.LaxBraided.braided_assoc, hba,
    BraidedCategory.braiding_naturality]

section Duality

variable [L.Monoidal] {x y : A} [ExactPairing x y] {X Y : B} [ExactPairing X Y] (e : L.obj x ≅ X)

attribute [local instance] Functor.Monoidal.mapExactPairing

/-- An isomorphism from the value of an object and its mate carry the value of the coevaluation to
the coevaluation. -/
theorem map_coevaluation_comp_rightMateIso :
    L.map (η_ x y) ≫ δ L x y ≫ (e.hom ⊗ₘ (ExactPairing.rightMateIso e : L.obj y ≅ Y).hom) =
      η L ≫ η_ X Y := by
  have h := ExactPairing.coevaluation_comp_rightMateIso (B := L.obj y) (B' := Y) e
  rw [← h]
  change _ = η L ≫ (ε L ≫ L.map (η_ x y) ≫ δ L x y) ≫ _
  rw [Category.assoc, Category.assoc, Functor.Monoidal.η_ε_assoc]

/-- An isomorphism from the value of an object and its mate carry the value of the evaluation to the
evaluation. -/
theorem map_evaluation_comp_η :
    L.map (ε_ x y) ≫ η L =
      (δ L y x ≫ ((ExactPairing.rightMateIso e : L.obj y ≅ Y).hom ⊗ₘ e.hom)) ≫ ε_ X Y := by
  have h := ExactPairing.rightMateIso_comp_evaluation (B := L.obj y) (B' := Y) e
  rw [Category.assoc, h]
  change _ = δ L y x ≫ μ L y x ≫ L.map (ε_ x y) ≫ η L
  rw [Functor.Monoidal.δ_μ_assoc]

end Duality

end CategoryTheory.Functor

/-
Scalars in the closed network of the generalised 15j symbol.
-/
import Canon.CraneYetter.FifteenJ
import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Scalars in the closed network

Lemmas on scalar multiples for the closed network of `CraneYetter.fifteenJ`.

* `CraneYetter.endScalar_units_smul`: the scalar of a unit multiple of an endomorphism.
* `CraneYetter.doubleBraiding_comp_of_twist`, `CraneYetter.comp_doubleBraiding_of_twist`: for
  a twist that is a scalar on three objects, the double braiding of two of them multiplies a
  morphism between their tensor product and the third by a quotient of these scalars.
* `CraneYetter.network_smul`, `CraneYetter.networkMirror_smul`: the closed network and its
  mirror image are linear in each of their five morphisms.
* `CraneYetter.exists_units_smul_id_of_simple`: an automorphism of the identity functor is a
  unit scalar on simple objects whose endomorphisms are the scalars.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat fifteenJ

universe w v u

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The scalar of a multiple of an endomorphism by a unit of the field is the multiple of
its scalar, on every object. -/
theorem endScalar_units_smul {X : C} (a : kˣ) (f : X ⟶ X) :
    endScalar k ((a : k) • f) = a * endScalar k f := by
  have hiff : ∀ b : k, b • 𝟙 X = (a : k) • f ↔ ((a⁻¹ : kˣ) * b : k) • 𝟙 X = f := by
    intro b
    constructor
    · intro h
      rw [mul_smul, h, smul_smul, Units.inv_mul, one_smul]
    · intro h
      rw [← h, smul_smul, ← mul_assoc, Units.mul_inv, one_mul]
  by_cases hf : ∃! b : k, b • 𝟙 X = f
  · obtain ⟨b, hb, hu⟩ := id hf
    have hb : b • 𝟙 X = f := hb
    have hu : ∀ y : k, y • 𝟙 X = f → y = b := hu
    have hu' : ∀ y : k, y • 𝟙 X = (a : k) • f → y = a * b := by
      intro y hy
      have h2 : ((a⁻¹ : kˣ) : k) * y = b := hu _ ((hiff y).1 hy)
      rw [← h2, ← mul_assoc, Units.mul_inv, one_mul]
    have hab : ((a : k) * b) • 𝟙 X = (a : k) • f := by rw [mul_smul, hb]
    have hf' : ∃! b' : k, b' • 𝟙 X = (a : k) • f := ⟨a * b, hab, hu'⟩
    unfold endScalar
    rw [dif_pos hf, dif_pos hf', hu' _ hf'.choose_spec.1, hu _ hf.choose_spec.1]
  · have hf' : ¬ ∃! b : k, b • 𝟙 X = (a : k) • f := by
      rintro ⟨b, hb, hu⟩
      have hb : b • 𝟙 X = (a : k) • f := hb
      have hu : ∀ y : k, y • 𝟙 X = (a : k) • f → y = b := hu
      refine hf ⟨(a⁻¹ : kˣ) * b, (hiff b).1 hb, fun b' hb' => ?_⟩
      have hb' : b' • 𝟙 X = f := hb'
      have h1 : ((a : k) * b') • 𝟙 X = (a : k) • f := by rw [mul_smul, hb']
      rw [← hu _ h1, ← mul_assoc, Units.inv_mul, one_mul]
    unfold endScalar
    rw [dif_neg hf, dif_neg hf', mul_zero]

end Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Simple

variable {I : Type*} (S : I → C)

/-- An automorphism of the identity functor is a non-zero scalar on every simple object
whose endomorphisms form a space of dimension one. -/
theorem exists_units_smul_id_of_simple (θ : 𝟭 C ≅ 𝟭 C) (hS : ∀ a, Simple (S a))
    (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1) :
    ∃ t : I → kˣ, ∀ a, θ.hom.app (S a) = (t a : k) • 𝟙 (S a) := by
  have key : ∀ a, ∃ u : kˣ, θ.hom.app (S a) = (u : k) • 𝟙 (S a) := by
    intro a
    have := hS a
    have hne : 𝟙 (S a) ≠ 0 := id_nonzero (S a)
    obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 (S a)) hne).1 (hend a)
      (θ.hom.app (S a))
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hs
      have h1 : θ.hom.app (S a) ≫ θ.inv.app (S a) = 𝟙 (S a) := by
        rw [← NatTrans.comp_app, Iso.hom_inv_id]
        rfl
      rw [← hs, Limits.zero_comp] at h1
      exact hne h1.symm
    exact ⟨Units.mk0 s hs0, hs.symm⟩
  exact ⟨fun a => (key a).choose, fun a => (key a).choose_spec⟩

end Simple

variable [MonoidalCategory C] [BraidedCategory C]

section Twist

variable [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] in
/-- A tensor product of scalar multiples of identities is the multiple of the identity by
the product of the scalars. -/
theorem smul_id_tensorHom_smul_id (a b : k) (X Y : C) :
    ((a • 𝟙 X) ⊗ₘ (b • 𝟙 Y)) = (a * b) • 𝟙 (X ⊗ Y) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, id_whiskerRight, whiskerLeft_id,
    Category.comp_id]

/-- The double braiding before a morphism out of a tensor product, for a twist that is a
scalar on the two factors and on the target: the morphism is multiplied by the scalar of
the target divided by those of the factors. -/
theorem doubleBraiding_comp_of_twist (hθ : IsTwist θ) {X Y Z : C} {tX tY tZ : kˣ}
    (hX : θ.hom.app X = (tX : k) • 𝟙 X) (hY : θ.hom.app Y = (tY : k) • 𝟙 Y)
    (hZ : θ.hom.app Z = (tZ : k) • 𝟙 Z) (f : X ⊗ Y ⟶ Z) :
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ f = ((tZ * tX⁻¹ * tY⁻¹ : kˣ) : k) • f := by
  have h : f ≫ θ.hom.app Z = θ.hom.app (X ⊗ Y) ≫ f := θ.hom.naturality f
  simp only [hθ X Y, hX, hY, hZ, smul_id_tensorHom_smul_id, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.assoc] at h
  have h' := congrArg (fun g => ((tX⁻¹ * tY⁻¹ : kˣ) : k) • g) h
  simp only [smul_smul] at h'
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul] at h'
  have e1 : tX⁻¹ * tY⁻¹ * (tX * tY) = 1 := by
    rw [mul_comm tX tY, mul_assoc, ← mul_assoc tY⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]
  have e2 : tX⁻¹ * tY⁻¹ * tZ = tZ * tX⁻¹ * tY⁻¹ := by
    rw [mul_comm (tX⁻¹ * tY⁻¹) tZ, mul_assoc]
  rw [e1, e2, Units.val_one, one_smul] at h'
  exact h'.symm

/-- The double braiding after a morphism into a tensor product, for a twist that is a
scalar on the two factors and on the source: the morphism is multiplied by the scalar of
the source divided by those of the factors. -/
theorem comp_doubleBraiding_of_twist (hθ : IsTwist θ) {X Y Z : C} {tX tY tZ : kˣ}
    (hX : θ.hom.app X = (tX : k) • 𝟙 X) (hY : θ.hom.app Y = (tY : k) • 𝟙 Y)
    (hZ : θ.hom.app Z = (tZ : k) • 𝟙 Z) (g : Z ⟶ X ⊗ Y) :
    g ≫ (β_ X Y).hom ≫ (β_ Y X).hom = ((tZ * tX⁻¹ * tY⁻¹ : kˣ) : k) • g := by
  have h : g ≫ θ.hom.app (X ⊗ Y) = θ.hom.app Z ≫ g := θ.hom.naturality g
  dsimp only [Functor.id_obj] at h
  simp only [hθ X Y, hX, hY, hZ, smul_id_tensorHom_smul_id, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  have h' := congrArg (fun g => ((tX⁻¹ * tY⁻¹ : kˣ) : k) • g) h
  simp only [smul_smul] at h'
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul] at h'
  have e1 : tX⁻¹ * tY⁻¹ * (tX * tY) = 1 := by
    rw [mul_comm tX tY, mul_assoc, ← mul_assoc tY⁻¹, inv_mul_cancel, one_mul, inv_mul_cancel]
  have e2 : tX⁻¹ * tY⁻¹ * tZ = tZ * tX⁻¹ * tY⁻¹ := by
    rw [mul_comm (tX⁻¹ * tY⁻¹) tZ, mul_assoc]
  rw [e1, e2, Units.val_one, one_smul] at h'
  exact h'

end Twist

section Network

variable [RightRigidCategory C]

variable (k) in
/-- The closed network is linear in each of its five morphisms, the two morphisms of dual
objects being compared through their left mates. -/
theorem network_smul [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C} (a₄ a₂ a₀ a₃ a₁ : k)
    {u₄ u₄' : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃} {u₂ u₂' : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄}
    {u₀ u₀' : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄} {d₃ d₃' : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ}
    {d₁ d₁' : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ}
    (h₄ : u₄' = a₄ • u₄) (h₂ : u₂' = a₂ • u₂) (h₀ : u₀' = a₀ • u₀)
    (h₃ : (ᘁd₃' : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) = a₃ • (ᘁd₃))
    (h₁ : (ᘁd₁' : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) = a₁ • (ᘁd₁)) :
    network θ u₄' u₂' u₀' d₃' d₁' = (a₄ * a₂ * a₀ * a₃ * a₁) • network θ u₄ u₂ u₀ d₃ d₁ := by
  subst h₄ h₂ h₀
  unfold network
  rw [h₃, h₁]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, ribbonTrace_smul, smul_smul]
  congr 1
  ring

variable (k) in
/-- For a ribbon structure the mirror image of the closed network is linear in each of its
five morphisms, the three morphisms of dual objects being compared through their left
mates. -/
theorem networkMirror_smul [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}
    (a₁ a₃ a₀ a₂ a₄ : k) {u₁ u₁' : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄}
    {u₃ u₃' : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄}
    {d₀ d₀' : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ} {d₂ d₂' : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ}
    {d₄ d₄' : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ}
    (h₁ : u₁' = a₁ • u₁) (h₃ : u₃' = a₃ • u₃)
    (h₀ : (ᘁd₀' : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) = a₀ • (ᘁd₀))
    (h₂ : (ᘁd₂' : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) = a₂ • (ᘁd₂))
    (h₄ : (ᘁd₄' : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) = a₄ • (ᘁd₄)) :
    networkMirror θ u₁' u₃' d₀' d₂' d₄' =
      (a₁ * a₃ * a₀ * a₂ * a₄) • networkMirror θ u₁ u₃ d₀ d₂ d₄ := by
  subst h₁ h₃
  rw [networkMirror_eq θ hθ, networkMirror_eq θ hθ, h₀, h₂, h₄]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, ribbonTrace_smul, smul_smul]
  congr 1
  ring

end Network

end CraneYetter

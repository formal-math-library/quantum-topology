/-
The closed network of a 4-simplex is linear in each of its five morphisms.
-/
import Canon.Lemmas.CraneYetter.TraceDual

/-!
# The closed network is linear in each morphism

The scalar of the closed network of a 4-simplex (`CraneYetter.fifteenJ.network`), and of its
mirror image for a ribbon structure, is a linear function of each of the five morphisms on
its coupons, the others held fixed; the morphisms of dual objects are taken as the duals of
morphisms in the direction opposite to the fusion spaces.

* `CraneYetter.fifteenJ.isLinearMap_network₄`, `…₂`, `…₀`, `…₃`, `…₁`: the network.
* `CraneYetter.fifteenJ.isLinearMap_networkMirror₁`, `…₃`, `…₀`, `…₂`, `…₄`: its mirror image.
-/

namespace CraneYetter

namespace fifteenJ

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
  (θ : 𝟭 C ≅ 𝟭 C) {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

include hunit

section Network

variable (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
  (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ)
  (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ)

/-- The scalar of the closed network is linear in the morphism of the tetrahedron `0123`. -/
theorem isLinearMap_network₄ :
    IsLinearMap k fun x : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃ => endScalar k (network θ x u₂ u₀ d₃ d₁) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> unfold network
  · simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      ribbonTrace_add, endScalar_add hunit]
  · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the closed network is linear in the morphism of the tetrahedron `0134`. -/
theorem isLinearMap_network₂ :
    IsLinearMap k fun x : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄ => endScalar k (network θ u₄ x u₀ d₃ d₁) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> unfold network
  · simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      ribbonTrace_add, endScalar_add hunit]
  · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the closed network is linear in the morphism of the tetrahedron `1234`. -/
theorem isLinearMap_network₀ :
    IsLinearMap k fun x : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄ => endScalar k (network θ u₄ u₂ x d₃ d₁) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> unfold network
  · simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      ribbonTrace_add, endScalar_add hunit]
  · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the closed network is linear in the morphism of the tetrahedron `0124`,
which enters through its dual. -/
theorem isLinearMap_network₃ :
    IsLinearMap k fun g : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄ =>
      endScalar k (network θ u₄ u₂ u₀ (gᘁ) d₁) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> unfold network
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, ribbonTrace_add, endScalar_add hunit]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the closed network is linear in the morphism of the tetrahedron `0234`,
which enters through its dual. -/
theorem isLinearMap_network₁ :
    IsLinearMap k fun g : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄ =>
      endScalar k (network θ u₄ u₂ u₀ d₃ (gᘁ)) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> unfold network
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add, ribbonTrace_add, endScalar_add hunit]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

end Network

section Mirror

variable {θ} (hθ : IsRibbon θ) (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄)
  (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄) (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ)
  (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ) (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ)

include hθ

/-- The scalar of the mirror image is linear in the morphism of the tetrahedron `0234`. -/
theorem isLinearMap_networkMirror₁ :
    IsLinearMap k fun x : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄ =>
      endScalar k (networkMirror θ x u₃ d₀ d₂ d₄) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> simp only [networkMirror_eq θ hθ]
  · simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ribbonTrace_add,
      endScalar_add hunit]
  · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, ribbonTrace_smul,
      endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the mirror image is linear in the morphism of the tetrahedron `0124`. -/
theorem isLinearMap_networkMirror₃ :
    IsLinearMap k fun x : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄ =>
      endScalar k (networkMirror θ u₁ x d₀ d₂ d₄) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> simp only [networkMirror_eq θ hθ]
  · simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      ribbonTrace_add, endScalar_add hunit]
  · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the mirror image is linear in the morphism of the tetrahedron `1234`, which
enters through its dual. -/
theorem isLinearMap_networkMirror₀ :
    IsLinearMap k fun g : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄ =>
      endScalar k (networkMirror θ u₁ u₃ (gᘁ) d₂ d₄) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> simp only [networkMirror_eq θ hθ]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, ribbonTrace_add, endScalar_add hunit]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the mirror image is linear in the morphism of the tetrahedron `0134`, which
enters through its dual. -/
theorem isLinearMap_networkMirror₂ :
    IsLinearMap k fun g : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄ =>
      endScalar k (networkMirror θ u₁ u₃ d₀ (gᘁ) d₄) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> simp only [networkMirror_eq θ hθ]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, ribbonTrace_add, endScalar_add hunit]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

/-- The scalar of the mirror image is linear in the morphism of the tetrahedron `0123`, which
enters through its dual. -/
theorem isLinearMap_networkMirror₄ :
    IsLinearMap k fun g : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃ =>
      endScalar k (networkMirror θ u₁ u₃ d₀ d₂ (gᘁ)) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> simp only [networkMirror_eq θ hθ]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add, ribbonTrace_add, endScalar_add hunit]
  · simp only [leftAdjointMate_rightAdjointMate, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, ribbonTrace_smul, endScalar_smul hunit, smul_eq_mul]

end Mirror

end fifteenJ

end CraneYetter

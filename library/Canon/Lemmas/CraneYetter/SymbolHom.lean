/-
The symbol of a 4-simplex as a function of the morphisms on its five coupons.
-/
import Canon.CraneYetter.InvariantValue
import Canon.Lemmas.CraneYetter.CofaceRoles
import Canon.Lemmas.CraneYetter.NetworkLinear

/-!
# The symbol of a 4-simplex on arbitrary coupons

The symbol `CraneYetter.IsInvariantValue.symbol` of a 4-simplex in a state is the value, at
the basis vectors and the dual vectors of the state, of a function of two families of
morphisms: one morphism `u τ` of the fusion space and one morphism `g τ` in the opposite
direction for every tetrahedron `τ`.  This function depends on the morphisms of the five
faces only, and it is linear in `u τ` when the 4-simplex induces on the face `τ` the
orientation of its vertex order, and in `g τ` when it induces the opposite one.

* `CraneYetter.IsInvariantValue.symbolHom`: the function; `symbol_eq_symbolHom`.
* `CraneYetter.IsInvariantValue.symbolHom_update_of_not_isFaceOf`: no dependence on the
  morphisms of a tetrahedron that is not a face.
* `CraneYetter.IsInvariantValue.exists_linearMap_symbolHom_update_of_isBasisFace`,
  `CraneYetter.IsInvariantValue.exists_linearMap_symbolHom_update_of_isDualFace`: linearity
  in the morphism of a face.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

section Faces

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The five faces of an ordered 4-simplex are distinct. -/
theorem OrdFourSimplex.faces_ne (ξ : K.OrdFourSimplex) :
    ξ.face0 ≠ ξ.face1 ∧ ξ.face0 ≠ ξ.face2 ∧ ξ.face0 ≠ ξ.face3 ∧ ξ.face0 ≠ ξ.face4 ∧
      ξ.face1 ≠ ξ.face2 ∧ ξ.face1 ≠ ξ.face3 ∧ ξ.face1 ≠ ξ.face4 ∧ ξ.face2 ≠ ξ.face3 ∧
      ξ.face2 ≠ ξ.face4 ∧ ξ.face3 ≠ ξ.face4 := by
  obtain ⟨⟨x₀, x₁, x₂, x₃, x₄⟩, h₀₁, h₁₂, h₂₃, h₃₄, -⟩ := ξ
  simp only at h₀₁ h₁₂ h₂₃ h₃₄
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have h' := congrArg Subtype.val h <;>
    simp only [OrdFourSimplex.face0, OrdFourSimplex.face1, OrdFourSimplex.face2,
      OrdFourSimplex.face3, OrdFourSimplex.face4, Prod.mk.injEq] at h'
  · exact h₀₁.ne' h'.1
  · exact h₀₁.ne' h'.1
  · exact h₀₁.ne' h'.1
  · exact h₀₁.ne' h'.1
  · exact h₁₂.ne' h'.2.1
  · exact h₁₂.ne' h'.2.1
  · exact h₁₂.ne' h'.2.1
  · exact h₂₃.ne' h'.2.2.1
  · exact h₂₃.ne' h'.2.2.1
  · exact h₃₄.ne' h'.2.2.2

end Faces

namespace IsInvariantValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}

/-- The space of the dual vectors of a tetrahedron: the morphisms in the direction opposite
to those of its fusion space. -/
abbrev CoFusionSpace (S : I → C) (l : K.OrdTriangle → I) (τ : K.OrdTetrahedron) : Type v :=
  S (l τ.face2) ⊗ S (l τ.face0) ⟶ S (l τ.face3) ⊗ S (l τ.face1)

variable (k) in
open Classical in
/-- The symbol of a 4-simplex `ξ`, positive when `positive` holds, on arbitrary coupons: a
morphism `u τ` of the fusion space and a morphism `g τ` in the opposite direction for every
tetrahedron `τ`, of which those of the faces on which `ξ` induces the orientation of the
vertex order, respectively the opposite one, are used. -/
noncomputable def symbolHom (θ : 𝟭 C ≅ 𝟭 C) (S : I → C) (l : K.OrdTriangle → I)
    (ξ : K.OrdFourSimplex) (positive : Prop) (u : ∀ τ, FusionSpace S l τ)
    (g : ∀ τ, CoFusionSpace S l τ) : k :=
  if positive then
    endScalar k (fifteenJ.network θ (u ξ.face4) (u ξ.face2) (u ξ.face0) ((g ξ.face3)ᘁ)
      ((g ξ.face1)ᘁ))
  else
    endScalar k (fifteenJ.networkMirror θ (u ξ.face1) (u ξ.face3) ((g ξ.face0)ᘁ)
      ((g ξ.face2)ᘁ) ((g ξ.face4)ᘁ))

/-- The symbol of a 4-simplex in a state is the symbol on the basis vectors and the dual
vectors of the state. -/
theorem symbol_eq_symbolHom (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (l : K.OrdTriangle → I)
    (b : ∀ τ, ι l τ) (ξ : K.OrdFourSimplex) (positive : Prop) :
    symbol k θ S B l b ξ positive =
      symbolHom k θ S l ξ positive (fun τ => B l τ (b τ))
        (fun τ => dualVector k θ (B l τ) (b τ)) :=
  rfl

open Classical in
/-- The symbol of a 4-simplex does not depend on the coupons of a tetrahedron that is not one
of its faces. -/
theorem symbolHom_update_of_not_isFaceOf (θ : 𝟭 C ≅ 𝟭 C) (S : I → C) (l : K.OrdTriangle → I)
    (ξ : K.OrdFourSimplex) (positive : Prop) {τ₀ : K.OrdTetrahedron} (h : ¬ IsFaceOf τ₀ ξ)
    (u : ∀ τ, FusionSpace S l τ) (g : ∀ τ, CoFusionSpace S l τ) (x : FusionSpace S l τ₀)
    (y : CoFusionSpace S l τ₀) :
    symbolHom k θ S l ξ positive (Function.update u τ₀ x) (Function.update g τ₀ y) =
      symbolHom k θ S l ξ positive u g := by
  unfold IsFaceOf at h
  simp only [not_or] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold symbolHom
  rw [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h0,
    Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
    Function.update_of_ne h4]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

open Classical in
/-- The symbol of a 4-simplex is a linear function of the coupon of a face on which the
4-simplex induces the orientation of the vertex order, and it does not depend on the coupon
in the opposite direction of that face. -/
theorem exists_linearMap_symbolHom_update_of_isBasisFace
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (S : I → C) (l : K.OrdTriangle → I) (ξ : K.OrdFourSimplex)
    (positive : Prop) {τ₀ : K.OrdTetrahedron} (h : IsBasisFace positive τ₀ ξ)
    (u : ∀ τ, FusionSpace S l τ) (g : ∀ τ, CoFusionSpace S l τ) :
    ∃ L : FusionSpace S l τ₀ →ₗ[k] k, ∀ (x : FusionSpace S l τ₀) (y : CoFusionSpace S l τ₀),
      symbolHom k θ S l ξ positive (Function.update u τ₀ x) (Function.update g τ₀ y) = L x := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := OrdFourSimplex.faces_ne ξ
  rcases h with ⟨hp, rfl | rfl | rfl⟩ | ⟨hp, rfl | rfl⟩
  · refine ⟨(fifteenJ.isLinearMap_network₄ hunit θ (u ξ.face2) (u ξ.face0) ((g ξ.face3)ᘁ)
      ((g ξ.face1)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_pos hp, Function.update_self, Function.update_of_ne h24, Function.update_of_ne h04,
      Function.update_of_ne h34, Function.update_of_ne h14]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_network₂ hunit θ (u ξ.face4) (u ξ.face0) ((g ξ.face3)ᘁ)
      ((g ξ.face1)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_pos hp, Function.update_self, Function.update_of_ne h24.symm,
      Function.update_of_ne h02, Function.update_of_ne h23.symm, Function.update_of_ne h12]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_network₀ hunit θ (u ξ.face4) (u ξ.face2) ((g ξ.face3)ᘁ)
      ((g ξ.face1)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_pos hp, Function.update_self, Function.update_of_ne h04.symm,
      Function.update_of_ne h02.symm, Function.update_of_ne h03.symm,
      Function.update_of_ne h01.symm]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_networkMirror₁ hunit hθ (u ξ.face3) ((g ξ.face0)ᘁ)
      ((g ξ.face2)ᘁ) ((g ξ.face4)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_neg hp, Function.update_self, Function.update_of_ne h13.symm,
      Function.update_of_ne h01, Function.update_of_ne h12.symm,
      Function.update_of_ne h14.symm]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_networkMirror₃ hunit hθ (u ξ.face1) ((g ξ.face0)ᘁ)
      ((g ξ.face2)ᘁ) ((g ξ.face4)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_neg hp, Function.update_self, Function.update_of_ne h13,
      Function.update_of_ne h03, Function.update_of_ne h23,
      Function.update_of_ne h34.symm]
    rfl

open Classical in
/-- The symbol of a 4-simplex is a linear function of the coupon, in the direction opposite
to the fusion space, of a face on which the 4-simplex induces the orientation opposite to
the vertex order, and it does not depend on the coupon of the fusion space of that face. -/
theorem exists_linearMap_symbolHom_update_of_isDualFace
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (S : I → C) (l : K.OrdTriangle → I) (ξ : K.OrdFourSimplex)
    (positive : Prop) {τ₀ : K.OrdTetrahedron} (h : IsDualFace positive τ₀ ξ)
    (u : ∀ τ, FusionSpace S l τ) (g : ∀ τ, CoFusionSpace S l τ) :
    ∃ L : CoFusionSpace S l τ₀ →ₗ[k] k, ∀ (x : FusionSpace S l τ₀) (y : CoFusionSpace S l τ₀),
      symbolHom k θ S l ξ positive (Function.update u τ₀ x) (Function.update g τ₀ y) = L y := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := OrdFourSimplex.faces_ne ξ
  rcases h with ⟨hp, rfl | rfl⟩ | ⟨hp, rfl | rfl | rfl⟩
  · refine ⟨(fifteenJ.isLinearMap_network₃ hunit θ (u ξ.face4) (u ξ.face2) (u ξ.face0)
      ((g ξ.face1)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_pos hp, Function.update_self, Function.update_of_ne h34.symm,
      Function.update_of_ne h23, Function.update_of_ne h03, Function.update_of_ne h13]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_network₁ hunit θ (u ξ.face4) (u ξ.face2) (u ξ.face0)
      ((g ξ.face3)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_pos hp, Function.update_self, Function.update_of_ne h14.symm,
      Function.update_of_ne h12.symm, Function.update_of_ne h01, Function.update_of_ne h13.symm]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_networkMirror₀ hunit hθ (u ξ.face1) (u ξ.face3)
      ((g ξ.face2)ᘁ) ((g ξ.face4)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_neg hp, Function.update_self, Function.update_of_ne h01.symm,
      Function.update_of_ne h03.symm, Function.update_of_ne h02.symm,
      Function.update_of_ne h04.symm]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_networkMirror₂ hunit hθ (u ξ.face1) (u ξ.face3)
      ((g ξ.face0)ᘁ) ((g ξ.face4)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_neg hp, Function.update_self, Function.update_of_ne h12,
      Function.update_of_ne h23.symm, Function.update_of_ne h02,
      Function.update_of_ne h24.symm]
    rfl
  · refine ⟨(fifteenJ.isLinearMap_networkMirror₄ hunit hθ (u ξ.face1) (u ξ.face3)
      ((g ξ.face0)ᘁ) ((g ξ.face2)ᘁ)).mk' _, fun x y => ?_⟩
    unfold symbolHom
    rw [if_neg hp, Function.update_self, Function.update_of_ne h14,
      Function.update_of_ne h34, Function.update_of_ne h04,
      Function.update_of_ne h24]
    rfl

end IsInvariantValue

end CraneYetter

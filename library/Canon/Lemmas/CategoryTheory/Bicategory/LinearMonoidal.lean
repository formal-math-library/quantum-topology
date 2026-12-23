import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory

/-!
# Linear monoidal 2-categories in terms of their objects

A tensor product of 2-morphisms is linear in each variable as soon as tensoring with every object
is a linear 2-functor on either side.

## Main results

* `CategoryTheory.Bicategory.MonoidalBicategory.isLinear_iff_forall_object`: the criterion.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalBicategory

universe w w' v u

variable {B : Type u} [Bicategory.{w', v} B] (M : MonoidalBicategory B) {a b a' b' : B}

theorem exists_tensorHom₂_eq_right {f g : a ⟶ b} (f' g' : a' ⟶ b') (η : f ⟶ g) :
    ∃ α β, ∀ θ : f' ⟶ g', M.tensorHom₂ η θ =
      α ≫ M.tensor.map (g ×ₘ 𝟙 a') ◁ M.tensorHom₂ (𝟙 (𝟙 b)) θ ≫ β := by
  refine ⟨M.tensor.map₂ (f := f ×ₘ f') (g := (g ≫ 𝟙 b) ×ₘ (𝟙 a' ≫ f'))
    (η ≫ (ρ_ g).inv ×ₘ (λ_ f').inv) ≫ (M.tensor.mapComp (g ×ₘ 𝟙 a') (𝟙 b ×ₘ f')).hom,
    (M.tensor.mapComp (g ×ₘ 𝟙 a') (𝟙 b ×ₘ g')).inv ≫ M.tensor.map₂
      (f := (g ≫ 𝟙 b) ×ₘ (𝟙 a' ≫ g')) (g := g ×ₘ g') ((ρ_ g).hom ×ₘ (λ_ g').hom), fun θ => ?_⟩
  rw [Category.assoc, reassoc_of% (M.tensor.map₂_whisker_left (g ×ₘ 𝟙 a') (g := 𝟙 b ×ₘ f')
    (h := 𝟙 b ×ₘ g') (𝟙 (𝟙 b) ×ₘ θ)).symm]
  erw [← M.tensor.map₂_comp, ← M.tensor.map₂_comp]
  exact congrArg M.tensor.map₂ (Prod.ext (by simp) (by simp))

theorem exists_tensorHom₂_eq_left (f g : a ⟶ b) {f' g' : a' ⟶ b'} (θ : f' ⟶ g') :
    ∃ α β, ∀ η : f ⟶ g, M.tensorHom₂ η θ =
      α ≫ M.tensor.map (𝟙 a ×ₘ g') ◁ M.tensorHom₂ η (𝟙 (𝟙 b')) ≫ β := by
  refine ⟨M.tensor.map₂ (f := f ×ₘ f') (g := (𝟙 a ≫ f) ×ₘ (g' ≫ 𝟙 b'))
    ((λ_ f).inv ×ₘ θ ≫ (ρ_ g').inv) ≫ (M.tensor.mapComp (𝟙 a ×ₘ g') (f ×ₘ 𝟙 b')).hom,
    (M.tensor.mapComp (𝟙 a ×ₘ g') (g ×ₘ 𝟙 b')).inv ≫ M.tensor.map₂
      (f := (𝟙 a ≫ g) ×ₘ (g' ≫ 𝟙 b')) (g := g ×ₘ g') ((λ_ g).hom ×ₘ (ρ_ g').hom), fun η => ?_⟩
  rw [Category.assoc, reassoc_of% (M.tensor.map₂_whisker_left (𝟙 a ×ₘ g') (g := f ×ₘ 𝟙 b')
    (h := g ×ₘ 𝟙 b') (η ×ₘ 𝟙 (𝟙 b'))).symm]
  erw [← M.tensor.map₂_comp, ← M.tensor.map₂_comp]
  exact congrArg M.tensor.map₂ (Prod.ext (by simp) (by simp))

variable {k : Type w} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- **A monoidal 2-category is linear exactly when its 2-category is linear and, for all objects
`A`, the 2-functors `A ⊗ −` and `− ⊗ A` are linear.** -/
theorem isLinear_iff_forall_object : M.IsLinear k ↔ LocallyLinear k B ∧ ∀ A : B,
    ((Prod.sectR A B).toPseudofunctor.comp M.tensor).LocallyLinear k ∧
      ((Prod.sectL B A).toPseudofunctor.comp M.tensor).LocallyLinear k := by
  refine ⟨fun h => ⟨h.toLocallyLinear, fun A =>
    ⟨⟨fun η θ => (?_ : M.tensorHom₂ (𝟙 (𝟙 A)) (η + θ) =
      M.tensorHom₂ (𝟙 (𝟙 A)) η + M.tensorHom₂ (𝟙 (𝟙 A)) θ), fun {_ _ f g} r η =>
      (?_ : M.tensorHom₂ (𝟙 (𝟙 A)) (r • η) = r • M.tensorHom₂ (𝟙 (𝟙 A)) η)⟩,
    ⟨fun η θ => (?_ : M.tensorHom₂ (η + θ) (𝟙 (𝟙 A)) =
      M.tensorHom₂ η (𝟙 (𝟙 A)) + M.tensorHom₂ θ (𝟙 (𝟙 A))), fun {_ _ f g} r η =>
      (?_ : M.tensorHom₂ (r • η) (𝟙 (𝟙 A)) = r • M.tensorHom₂ η (𝟙 (𝟙 A)))⟩⟩⟩, fun ⟨h₀, h⟩ =>
      { toLocallyLinear := h₀
        map₂_add_smul_right := fun {_ b _ _ _ _ f' g'} η θ θ' c => ?_
        map₂_add_smul_left := fun {_ _ _ b' f g _ _} η η' θ c => ?_ }⟩
  · simpa using h.map₂_add_smul_right (𝟙 (𝟙 A)) η θ 1
  · have h₁ : M.tensorHom₂ (𝟙 (𝟙 A)) (0 : f ⟶ g) = 0 := by
      simpa using h.map₂_add_smul_right (𝟙 (𝟙 A)) (0 : f ⟶ g) 0 1
    simpa [h₁] using h.map₂_add_smul_right (𝟙 (𝟙 A)) 0 η r
  · simpa using h.map₂_add_smul_left η θ (𝟙 (𝟙 A)) 1
  · have h₁ : M.tensorHom₂ (0 : f ⟶ g) (𝟙 (𝟙 A)) = 0 := by
      simpa using h.map₂_add_smul_left (0 : f ⟶ g) 0 (𝟙 (𝟙 A)) 1
    simpa [h₁] using h.map₂_add_smul_left 0 η (𝟙 (𝟙 A)) r
  · obtain ⟨α, β, H⟩ := M.exists_tensorHom₂_eq_right f' g' η
    have h₁ : M.tensorHom₂ (𝟙 (𝟙 b)) (θ + c • θ') =
        M.tensorHom₂ (𝟙 (𝟙 b)) θ + c • M.tensorHom₂ (𝟙 (𝟙 b)) θ' :=
      ((h b).1.map₂_add θ (c • θ')).trans (congrArg _ ((h b).1.map₂_smul c θ'))
    simp [H, h₁, h₀.whiskerLeft_add, h₀.whiskerLeft_smul]
  · obtain ⟨α, β, H⟩ := M.exists_tensorHom₂_eq_left f g θ
    have h₁ : M.tensorHom₂ (η + c • η') (𝟙 (𝟙 b')) =
        M.tensorHom₂ η (𝟙 (𝟙 b')) + c • M.tensorHom₂ η' (𝟙 (𝟙 b')) :=
      ((h b').2.map₂_add η (c • η')).trans (congrArg _ ((h b').2.map₂_smul c η'))
    simp [H, h₁, h₀.whiskerLeft_add, h₀.whiskerLeft_smul]

end CategoryTheory.Bicategory.MonoidalBicategory

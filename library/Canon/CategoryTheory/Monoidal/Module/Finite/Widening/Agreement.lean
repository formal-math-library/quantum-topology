import Canon.CategoryTheory.Monoidal.Module.Finite

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]

/-- The printed condition of a left `C`-module transformation against `NatTrans.IsLeftLinear`.
Douglas–Schommer-Pries–Snyder, *Dualizable tensor categories*, Definition 2.2.8 (pdf page 40,
printed page 32), print `(id_c ⊗ η_m) ∘ f_{c,m} = g_{c,m} ∘ η_{c⊗m}` for module functors with
structure isomorphisms `f_{c,m} : F (c ⊗ m) → c ⊗ F (m)` and `g_{c,m}`. Dictionary: `f = δₗ F`,
`g = δₗ G` and `μₗ = f⁻¹`. `NatTrans.IsLeftLinear` is posed for lax left linear functors (the
lineator `μₗ` alone); the printed form needs `f`, so the two are compared for strong left linear
functors (`Functor.LeftLinear`, where `δₗ` is the inverse of `μₗ`), DSPS's module functors.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8, p. 40. -/
theorem NatTrans.isLeftLinear_iff_δₗ {F G : M ⥤ N} [MonoidalLeftAction C M]
    [MonoidalLeftAction C N] [F.LeftLinear C] [G.LeftLinear C] (η : F ⟶ G) :
    NatTrans.IsLeftLinear C η ↔
      ∀ (c : C) (m : M), δₗ F c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δₗ G c m := by
  refine forall_congr' fun c => forall_congr' fun m => ⟨fun h => ?_, fun h => ?_⟩
  · calc δₗ F c m ≫ c ⊴ₗ η.app m
          = δₗ F c m ≫ (c ⊴ₗ η.app m ≫ μₗ G c m) ≫ δₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
      _ = δₗ F c m ≫ (μₗ F c m ≫ η.app (c ⊙ₗ m)) ≫ δₗ G c m := by rw [h]
      _ = η.app (c ⊙ₗ m) ≫ δₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  · calc c ⊴ₗ η.app m ≫ μₗ G c m
          = μₗ F c m ≫ (δₗ F c m ≫ c ⊴ₗ η.app m) ≫ μₗ G c m := by
            rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
      _ = μₗ F c m ≫ (η.app (c ⊙ₗ m) ≫ δₗ G c m) ≫ μₗ G c m := by rw [h]
      _ = μₗ F c m ≫ η.app (c ⊙ₗ m) := by
            rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ,
              Category.comp_id]

/-- The condition defining a right `C`-module transformation, compared with
`NatTrans.IsRightLinear`: the right-handed mirror of Douglas–Schommer-Pries–Snyder, *Dualizable
tensor categories*, Definition 2.2.8, i.e. `(η_m ⊗ id_c) ∘ f_{m,c} = g_{m,c} ∘ η_{m⊗c}` with
`f = δᵣ F`, `g = δᵣ G` and `μᵣ = f⁻¹`. `NatTrans.IsRightLinear` is posed for lax right linear
functors (the lineator `μᵣ` alone); the two are compared for strong right linear functors
(`Functor.RightLinear`). A bimodule transformation has no declaration of its own: it is a natural
transformation with both `NatTrans.IsLeftLinear` and `NatTrans.IsRightLinear`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.8, p. 40. -/
theorem NatTrans.isRightLinear_iff_δᵣ {F G : M ⥤ N} [MonoidalRightAction C M]
    [MonoidalRightAction C N] [F.RightLinear C] [G.RightLinear C] (η : F ⟶ G) :
    NatTrans.IsRightLinear C η ↔
      ∀ (m : M) (c : C), δᵣ F m c ≫ η.app m ⊵ᵣ c = η.app (m ⊙ᵣ c) ≫ δᵣ G m c := by
  refine forall_congr' fun m => forall_congr' fun c => ⟨fun h => ?_, fun h => ?_⟩
  · calc δᵣ F m c ≫ η.app m ⊵ᵣ c
          = δᵣ F m c ≫ (η.app m ⊵ᵣ c ≫ μᵣ G m c) ≫ δᵣ G m c := by
            rw [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id]
      _ = δᵣ F m c ≫ (μᵣ F m c ≫ η.app (m ⊙ᵣ c)) ≫ δᵣ G m c := by rw [h]
      _ = η.app (m ⊙ᵣ c) ≫ δᵣ G m c := by
            rw [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
  · calc η.app m ⊵ᵣ c ≫ μᵣ G m c
          = μᵣ F m c ≫ (δᵣ F m c ≫ η.app m ⊵ᵣ c) ≫ μᵣ G m c := by
            rw [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
      _ = μᵣ F m c ≫ (η.app (m ⊙ᵣ c) ≫ δᵣ G m c) ≫ μᵣ G m c := by rw [h]
      _ = μᵣ F m c ≫ η.app (m ⊙ᵣ c) := by
            rw [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ,
              Category.comp_id]

end CategoryTheory

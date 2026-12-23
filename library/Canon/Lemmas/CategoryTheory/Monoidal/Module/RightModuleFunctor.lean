/-
Right module functors are left module functors over the reversed tensor product.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Right module functors as left module functors

A right action of a monoidal category `C` is a left action of `C` with the reversed tensor product.
The right module functors are then the left module functors.

## Main results

* `CategoryTheory.RightModuleFunctor.exists_equivalence`: right `C`-module functors are left module
  functors over the reversed tensor product.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction MonoidalOpposite
  Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace CategoryTheory.RightModuleFunctor

attribute [local instance] monoidalOppositeLeftAction

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalRightAction C N]

/-- **Right module functors are left module functors** over the monoidal category with the reversed
tensor product: the functors and their isomorphisms are the same, and so are the transformations. -/
theorem exists_equivalence :
    ∃ e : RightModuleFunctor k C M N ≌ LeftModuleFunctor k Cᴹᵒᵖ M N,
      ∀ F, ∃ i : (e.functor.obj F).functor ≅ F.functor, ∀ (m : M) (c : C),
        i.hom.app m ⊵ᵣ c ≫ μᵣ F.functor m c =
          μₗ (e.functor.obj F).functor (mop c) m ≫ i.hom.app (m ⊙ᵣ c) := by
  let left : RightModuleFunctor k C M N ⥤ LeftModuleFunctor k Cᴹᵒᵖ M N :=
    { obj := fun F =>
        { functor := F.functor
          leftLinear :=
            { μₗ := fun c m => μᵣ F.functor m (unmop c)
              μₗ_naturality_left := fun f m => μᵣ_naturality_right F.functor m f.unmop
              μₗ_naturality_right := fun c _ _ f => μᵣ_naturality_left F.functor f (unmop c)
              μₗ_associativity := fun c c' m => μᵣ_associativity F.functor m (unmop c') (unmop c)
              μₗ_unitality := fun m => μᵣ_unitality F.functor m
              δₗ := fun c m => δᵣ F.functor m (unmop c)
              δₗ_naturality_left := fun f m => δᵣ_naturality_right F.functor m f.unmop
              δₗ_naturality_right := fun c _ _ f => δᵣ_naturality_left F.functor f (unmop c)
              δₗ_associativity := fun c c' m => δᵣ_associativity F.functor m (unmop c') (unmop c)
              δₗ_unitality_inv := fun m => δᵣ_unitality_inv F.functor m
              μₗ_comp_δₗ := fun c m => Functor.RightLinear.μᵣ_comp_δᵣ F.functor m (unmop c)
              δₗ_comp_μₗ := fun c m => Functor.RightLinear.δᵣ_comp_μᵣ F.functor m (unmop c) }
          isRightExactLinear := F.isRightExactLinear }
      map := fun η => ⟨η.1, fun c m => η.2 m (unmop c)⟩ }
  let right : LeftModuleFunctor k Cᴹᵒᵖ M N ⥤ RightModuleFunctor k C M N :=
    { obj := fun F =>
        { functor := F.functor
          rightLinear :=
            { μᵣ := fun m c => μₗ F.functor (mop c) m
              μᵣ_naturality_right := fun m _ _ f => μₗ_naturality_left F.functor f.mop m
              μᵣ_naturality_left := fun f c => μₗ_naturality_right F.functor (mop c) f
              μᵣ_associativity := fun m c c' => μₗ_associativity F.functor (mop c') (mop c) m
              μᵣ_unitality := fun m => μₗ_unitality (C := Cᴹᵒᵖ) F.functor m
              δᵣ := fun m c => δₗ F.functor (mop c) m
              δᵣ_naturality_right := fun m _ _ f => δₗ_naturality_left F.functor f.mop m
              δᵣ_naturality_left := fun f c => δₗ_naturality_right F.functor (mop c) f
              δᵣ_associativity := fun m c c' => δₗ_associativity F.functor (mop c') (mop c) m
              δᵣ_unitality_inv := fun m => δₗ_unitality_inv (C := Cᴹᵒᵖ) F.functor m
              μᵣ_comp_δᵣ := fun m c => Functor.LeftLinear.μₗ_comp_δₗ F.functor (mop c) m
              δᵣ_comp_μᵣ := fun m c => Functor.LeftLinear.δₗ_comp_μₗ F.functor (mop c) m }
          isRightExactLinear := F.isRightExactLinear }
      map := fun η => ⟨η.1, fun m c => η.2 (mop c) m⟩ }
  exact ⟨CategoryTheory.Equivalence.mk left right (Iso.refl _) (Iso.refl _), fun F =>
    ⟨Iso.refl _, fun m c => ((MonoidalRightAction.id_actionHomLeft c (F.functor.obj m) =≫ _).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm⟩⟩

end CategoryTheory.RightModuleFunctor

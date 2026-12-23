/-
The tensor product with one variable fixed.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Products.Basic

/-!
# The tensor product with one variable fixed

The functor `(A, B) ↦ H (F A ⊗ G B)` with `A` fixed is tensoring with `F A`, and likewise for `B`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.KernelComposition

/-- The tensor product with the first variable fixed. -/
def sectRTensor {𝒜 ℬ 𝒞 ℰ : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [MonoidalCategory 𝒞]
    [Category* ℰ] (F : 𝒜 ⥤ 𝒞) (G : ℬ ⥤ 𝒞) (H : 𝒞 ⥤ ℰ) (A : 𝒜) :
    Prod.sectR A ℬ ⋙ F.prod G ⋙ tensor 𝒞 ⋙ H ≅ G ⋙ tensorLeft (F.obj A) ⋙ H :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change H.map (F.map (𝟙 A) ⊗ₘ G.map f) = H.map (F.obj A ◁ G.map f)
    rw [F.map_id, id_tensorHom]

/-- The tensor product with the second variable fixed. -/
def sectLTensor {𝒜 ℬ 𝒞 ℰ : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [MonoidalCategory 𝒞]
    [Category* ℰ] (F : 𝒜 ⥤ 𝒞) (G : ℬ ⥤ 𝒞) (H : 𝒞 ⥤ ℰ) (B : ℬ) :
    Prod.sectL 𝒜 B ⋙ F.prod G ⋙ tensor 𝒞 ⋙ H ≅ F ⋙ tensorRight (G.obj B) ⋙ H :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change H.map (F.map f ⊗ₘ G.map (𝟙 B)) = H.map (F.map f ▷ G.obj B)
    rw [G.map_id, tensorHom_id]

end ComplementaryLemmas.KernelComposition

import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Algebra.Hom

/-!
# Actions on images

An algebra that acts on the source and the target of a morphism acts on its image.

## Main results

* `CategoryTheory.Limits.exists_imageAction`
-/

namespace CategoryTheory.Limits

variable {k A C : Type*} [CommRing k] [CommRing A] [Algebra k A] [Category* C] [Abelian C]
  [Linear k C] {M N : C} {w : M ⟶ N} {α : A →ₐ[k] End M} {β : A →ₐ[k] End N}

/-- **The action on the image** of a morphism that commutes with actions. -/
theorem exists_imageAction (h : ∀ a, α a ≫ w = w ≫ β a) : ∃ γ : A →ₐ[k] End (image w),
    (∀ a, α a ≫ factorThruImage w = factorThruImage w ≫ γ a) ∧
      ∀ a, γ a ≫ image.ι w = image.ι w ≫ β a := by
  let q (a : A) : Arrow.mk w ⟶ Arrow.mk w := Arrow.homMk (α a) (β a) (h a)
  let φ (a : A) : image w ⟶ image w := image.map (q a)
  have h₀ (a : A) : factorThruImage w ≫ φ a = α a ≫ factorThruImage w := image.factor_map (q a)
  have h₁ (a : A) : φ a ≫ image.ι w = image.ι w ≫ β a := image.map_ι (q a)
  have h₂ {a : A} {f : image w ⟶ image w} (hf : f ≫ image.ι w = image.ι w ≫ β a) : φ a = f :=
    (cancel_mono (image.ι w)).1 ((h₁ a).trans hf.symm)
  refine ⟨{
    toFun := φ
    map_one' := h₂ ?_
    map_mul' a b := h₂ ?_
    map_zero' := h₂ ?_
    map_add' a b := h₂ ?_
    commutes' r := h₂ ?_ }, fun a => (h₀ a).symm, h₁⟩
  · rw [map_one, End.one_def, End.one_def, Category.comp_id, Category.id_comp]
  · rw [map_mul, End.mul_def, End.mul_def, Category.assoc, h₁ a, reassoc_of% h₁ b]
  · rw [map_zero]
    exact zero_comp.trans comp_zero.symm
  · rw [_root_.map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans ((congrArg₂ (· + ·) (h₁ a) (h₁ b)).trans
      (Preadditive.comp_add _ _ _ _ _ _).symm)
  · rw [β.commutes]
    change (r • 𝟙 _) ≫ image.ι w = image.ι w ≫ (r • 𝟙 N)
    simp

end CategoryTheory.Limits

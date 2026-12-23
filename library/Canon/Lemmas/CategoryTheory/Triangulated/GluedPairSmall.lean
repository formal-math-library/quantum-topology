import Canon.Lemmas.CategoryTheory.Triangulated.GluedPair
import Mathlib.Logic.Small.Basic

/-!
# Small sets of morphisms in a glued pair

In a glued pair a composite of two morphisms that vanish on both parts is zero, and a morphism
vanishing on both parts is determined, up to an endomorphism of its source, by its class on the
intersection.  So the morphisms out of an object form small sets when those out of its restrictions
do.

## Main results

* `CategoryTheory.Triangulated.GluedPair.comp_eq_zero_of_map_eq_zero`: composites of phantoms.
* `CategoryTheory.Triangulated.GluedPair.small_hom`: small sets of morphisms.
-/

universe w v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

namespace CategoryTheory.Triangulated.GluedPair

open Category Limits Pretriangulated

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C]
  {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁]
  {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁} (P : GluedPair R₀ R₁ S₀ S₁)
  [S₀.Additive] [S₁.Additive] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₁.IsTriangulated]

include P

/-- Composites of morphisms vanishing on both parts are zero. -/
theorem comp_eq_zero_of_map_eq_zero {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h₀ : R₀.map f = 0)
    (h₁ : R₁.map f = 0) (g₁ : R₁.map g = 0) : f ≫ g = 0 := by
  obtain ⟨w, hw, -⟩ := P.exists_forall_comp_eq_zero f h₀ h₁
  exact hw g ⟨0, by rw [map_zero, g₁, S₁.map_zero, comp_zero]⟩

/-- **Morphisms out of an object form a small set** when those out of its restrictions, and of
its translate on the intersection, do. -/
theorem small_hom (X Y : C) [∀ Z, Small.{w} (R₀.obj X ⟶ R₀.obj Z)]
    [∀ Z, Small.{w} (R₁.obj X ⟶ R₁.obj Z)]
    [Small.{w} (S₀.obj (R₀.obj (X⟦(1 : ℤ)⟧)) ⟶ S₁.obj (R₁.obj Y))] : Small.{w} (X ⟶ Y) := by
  classical
  let cl : ∀ {Z : C}, (X ⟶ Z) → (R₀.obj X ⟶ R₀.obj Z) × (R₁.obj X ⟶ R₁.obj Z) :=
    fun f => (R₀.map f, R₁.map f)
  -- the morphisms vanishing on both parts
  let K := {f : X ⟶ Y // cl f = 0}
  choose w hw hcone using fun f : K =>
    P.exists_forall_comp_eq_zero f.1 (Prod.ext_iff.1 f.2).1 (Prod.ext_iff.1 f.2).2
  -- a representative of each class
  have : Nonempty K := ⟨⟨0, Prod.ext (R₀.map_zero _ _) (R₁.map_zero _ _)⟩⟩
  let rep : K → K := Function.invFun w ∘ w
  have hrep : ∀ f, w (rep f) = w f := fun f => Function.invFun_eq ⟨f, rfl⟩
  have hfac : ∀ f : K, ∃ a : X ⟶ X, f.1 = a ≫ (rep f).1 := fun f => by
    obtain ⟨E, i, δ, hT, hr⟩ := hcone (rep f)
    rw [hrep f] at hr
    exact Triangle.coyoneda_exact₂ _ hT f.1
      (hw f i hr)
  choose a ha using hfac
  have : Small.{w} K := small_of_injective (f := fun f => (w f, cl (a f))) fun f f' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    have hr : rep f = rep f' := congrArg (Function.invFun w) h₁
    refine Subtype.ext ((ha f).trans (Eq.trans ?_ (ha f').symm))
    rw [← hr, ← sub_eq_zero, ← Preadditive.sub_comp]
    refine P.comp_eq_zero_of_map_eq_zero _ _ ?_ ?_ ((Prod.ext_iff.1 (rep f).2).2)
    · rw [R₀.map_sub, sub_eq_zero]
      exact (Prod.ext_iff.1 h₂).1
    · rw [R₁.map_sub, sub_eq_zero]
      exact (Prod.ext_iff.1 h₂).2
  refine small_of_surjective
    (f := fun p : Set.range (cl (Z := Y)) × K => p.1.2.choose + p.2.1) fun f => ?_
  let c : Set.range (cl (Z := Y)) := ⟨cl f, f, rfl⟩
  refine ⟨(c, ⟨f - c.2.choose, ?_⟩), add_sub_cancel _ _⟩
  simp only [cl, R₀.map_sub, R₁.map_sub]
  exact (congrArg (cl f - ·) c.2.choose_spec).trans (sub_self _)

end CategoryTheory.Triangulated.GluedPair

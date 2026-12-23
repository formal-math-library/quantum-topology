import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# The sign of the connecting map of a triangle

In a triangulated category a distinguished triangle need not stay distinguished when its connecting
map changes sign.  For multiplication by three on an object without endomorphisms of order three
this happens only when three is invertible on the object.

## Main definitions and results

* `InfinityCat.negConnectingIso`: isomorphic triangles stay isomorphic when both connecting maps
  change sign.
* `InfinityCat.exists_smul_eq_id`: the criterion for multiplication by three.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

namespace InfinityCat

variable {H : Type u} [Category.{v} H] [Preadditive H]

/-- The inverses of two opposite isomorphisms are opposite, up to equalities of objects. -/
theorem neg_comp_inv {X X' X₀ Y Y' Z W : H} {i : X ≅ Y} {i' : X' ≅ Y'} {p : X' = X} {q : Y = Y'}
    (e : i'.hom = eqToHom p ≫ (-i.hom) ≫ eqToHom q) (c : Z ⟶ W) (h : W = Y) (h' : X = X₀)
    {a : X' ⟶ X₀} {b : X ⟶ X₀} (ha : a = eqToHom (p.trans h')) (hb : b = eqToHom h') :
    -(c ≫ eqToHom (h.trans q) ≫ i'.inv ≫ a) = c ≫ eqToHom h ≫ i.inv ≫ b := by
  subst p q h h' ha hb
  have : i'.inv = -i.inv := by
    rw [← cancel_epi i'.hom, i'.hom_inv_id, e]
    simp
  simp [this]

variable [HasShift H ℤ]

/-- Isomorphic triangles stay isomorphic when both connecting maps change sign. -/
def negConnectingIso {T T' : Triangle H} (i : T ≅ T') :
    Triangle.mk T.mor₁ T.mor₂ (-T.mor₃) ≅ Triangle.mk T'.mor₁ T'.mor₂ (-T'.mor₃) :=
  Triangle.isoMk _ _ (Triangle.π₁.mapIso i) (Triangle.π₂.mapIso i) (Triangle.π₃.mapIso i)
    i.hom.comm₁ i.hom.comm₂ (by
      change (-T.mor₃) ≫ i.hom.hom₁⟦(1 : ℤ)⟧' = i.hom.hom₃ ≫ (-T'.mor₃)
      rw [Preadditive.neg_comp, Preadditive.comp_neg, i.hom.comm₃])

/-- Let multiplication by three on `X`, which has no endomorphism of order three, start a triangle
that stays distinguished when its connecting map changes sign.  Then three is invertible on `X`. -/
theorem exists_smul_eq_id [HasZeroObject H] [∀ n : ℤ, (shiftFunctor H n).Additive]
    [Pretriangulated H] {X Z : H} {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk ((3 : ℤ) • 𝟙 X) g h ∈ distTriang H)
    (h₂ : Triangle.mk ((3 : ℤ) • 𝟙 X) g (-h) ∈ distTriang H)
    (hX : ∀ e : X ⟶ X, (3 : ℤ) • e = 0 → e = 0) : ∃ r : X ⟶ X, (3 : ℤ) • r = 𝟙 X := by
  have h₃ : (3 : ℤ) • h = 0 := by
    have : h ≫ ((3 : ℤ) • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ h₁
    rwa [Functor.map_zsmul, CategoryTheory.Functor.map_id, Preadditive.comp_zsmul,
      Category.comp_id] at this
  obtain ⟨c, hc, hc'⟩ : ∃ c : Z ⟶ Z, g ≫ c = 𝟙 X ≫ g ∧ h ≫ (𝟙 X)⟦(1 : ℤ)⟧' = c ≫ (-h) :=
    complete_distinguished_triangle_morphism _ _ h₁ h₂ (𝟙 X) (𝟙 X)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨k, hk⟩ : ∃ k : X⟦(1 : ℤ)⟧ ⟶ Z, c - 𝟙 Z = h ≫ k :=
    Triangle.yoneda_exact₃ _ h₁ (c - 𝟙 Z) (show g ≫ (c - 𝟙 Z) = 0 by
      rw [Preadditive.comp_sub, hc, Category.id_comp, Category.comp_id, sub_self])
  have hkh : k ≫ h = 0 := by
    obtain ⟨e, he⟩ := (shiftFunctor H (1 : ℤ)).map_surjective (k ≫ h)
    rw [← he, hX e ((shiftFunctor H (1 : ℤ)).map_injective ?_), Functor.map_zero]
    rw [Functor.map_zsmul, he, ← Preadditive.comp_zsmul, h₃, comp_zero, Functor.map_zero]
  have h₄ : (2 : ℤ) • h = 0 := by
    rw [sub_eq_iff_eq_add.1 hk, CategoryTheory.Functor.map_id, Category.comp_id,
      Preadditive.comp_neg, Preadditive.add_comp, Category.assoc, hkh, comp_zero, zero_add,
      Category.id_comp] at hc'
    rw [two_smul]
    nth_rewrite 1 [hc']
    exact neg_add_cancel h
  obtain rfl : h = 0 := by simpa [h₃, h₄] using sub_smul (3 : ℤ) 2 h
  obtain ⟨r, hr⟩ : ∃ r : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧,
      𝟙 _ = (-(shiftFunctor H (1 : ℤ)).map ((3 : ℤ) • 𝟙 X)) ≫ r :=
    Triangle.yoneda_exact₃ _ (rot_of_distTriang _ h₁) (𝟙 _) zero_comp
  obtain ⟨r, rfl⟩ := (shiftFunctor H (1 : ℤ)).map_surjective r
  refine ⟨-r, (shiftFunctor H (1 : ℤ)).map_injective ?_⟩
  rw [CategoryTheory.Functor.map_id, hr, ← Functor.map_neg, ← Functor.map_comp]
  simp

end InfinityCat

end

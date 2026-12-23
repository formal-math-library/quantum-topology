import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The cone of a composition

The cones of two maps and of their composition form a distinguished triangle, if there are no maps
of degree `-1` to the second cone. This holds in every pretriangulated category: the octahedral
axiom is not needed.

## Main results

* `CategoryTheory.Pretriangulated.distinguished_of_comp`: the triangle.
* `CategoryTheory.Pretriangulated.trW_comp`: maps with cones in a class of objects.
-/

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace CategoryTheory.Pretriangulated

/-- The cones of two maps and of their composition form a distinguished triangle, if there are no
maps of degree `-1` to the second cone. -/
theorem distinguished_of_comp {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    {p₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {p₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧}
    {p₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} (h₁₂ : Triangle.mk a p₁₂ w₁₂ ∈ distTriang C)
    (h₂₃ : Triangle.mk b p₂₃ w₂₃ ∈ distTriang C) (h₁₃ : Triangle.mk (a ≫ b) p₁₃ w₁₃ ∈ distTriang C)
    {u : Z₁₂ ⟶ Z₁₃} {v : Z₁₃ ⟶ Z₂₃} (hu : p₁₂ ≫ u = b ≫ p₁₃) (hu' : u ≫ w₁₃ = w₁₂)
    (hv : p₁₃ ≫ v = p₂₃) (hv' : w₁₃ ≫ a⟦(1 : ℤ)⟧' = v ≫ w₂₃) (h₁ : ∀ f : X₁⟦(1 : ℤ)⟧ ⟶ Z₂₃, f = 0)
    (h₂ : ∀ f : X₂⟦(1 : ℤ)⟧ ⟶ Z₂₃, f = 0) :
    Triangle.mk u v (w₂₃ ≫ (shiftFunctor C (1 : ℤ)).map p₁₂) ∈ distTriang C := by
  have hap : a ≫ p₁₂ = 0 := comp_distTriang_mor_zero₁₂ _ h₁₂
  have hwa : w₁₃ ≫ (a ≫ b)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ h₁₃
  have hbp : b ≫ p₂₃ = 0 := comp_distTriang_mor_zero₁₂ _ h₂₃
  have huv : u ≫ v = 0 := by
    obtain ⟨g, hg⟩ : ∃ g : X₁⟦(1 : ℤ)⟧ ⟶ Z₂₃, u ≫ v = w₁₂ ≫ g := Triangle.yoneda_exact₃ _ h₁₂ _ (by
      change p₁₂ ≫ u ≫ v = 0
      rw [reassoc_of% hu, hv, hbp])
    rw [hg, h₁ g, comp_zero]
  have hvδ : v ≫ w₂₃ ≫ p₁₂⟦(1 : ℤ)⟧' = 0 := by
    rw [← reassoc_of% hv', ← Functor.map_comp, hap, Functor.map_zero, comp_zero]
  -- the sequence of the cones is exact for maps into it
  have ex₂ {N : C} (γ : N ⟶ Z₁₃) (hγ : γ ≫ v = 0) : ∃ ε : N ⟶ Z₁₂, γ = ε ≫ u := by
    obtain ⟨ε, hε⟩ : ∃ ε : N ⟶ Z₁₂, γ ≫ w₁₃ = ε ≫ w₁₂ := Triangle.coyoneda_exact₁ _ h₁₂ _ (by
      change (γ ≫ w₁₃) ≫ a⟦(1 : ℤ)⟧' = 0
      rw [Category.assoc, hv', reassoc_of% hγ, zero_comp])
    obtain ⟨l, hl⟩ : ∃ l : N ⟶ X₃, γ - ε ≫ u = l ≫ p₁₃ := Triangle.coyoneda_exact₃ _ h₁₃ _ (by
      change (γ - ε ≫ u) ≫ w₁₃ = 0
      rw [Preadditive.sub_comp, Category.assoc, hu', hε, sub_self])
    obtain ⟨m, rfl⟩ : ∃ m : N ⟶ X₂, l = m ≫ b := Triangle.coyoneda_exact₂ _ h₂₃ l (by
      change l ≫ p₂₃ = 0
      rw [← hv, ← Category.assoc, ← hl, Preadditive.sub_comp, Category.assoc, huv, hγ, comp_zero,
        sub_zero])
    exact ⟨ε + m ≫ p₁₂, by rw [Preadditive.add_comp, Category.assoc, hu, ← Category.assoc, ← hl,
      add_sub_cancel]⟩
  have ex₃ {N : C} (σ : N ⟶ Z₁₂⟦(1 : ℤ)⟧) (hσ : σ ≫ u⟦(1 : ℤ)⟧' = 0) :
      ∃ β : N ⟶ Z₂₃, σ = β ≫ w₂₃ ≫ p₁₂⟦(1 : ℤ)⟧' := by
    obtain ⟨τ, hτ⟩ : ∃ τ : N ⟶ X₂⟦(1 : ℤ)⟧, σ = τ ≫ (-(shiftFunctor C (1 : ℤ)).map p₁₂) :=
      Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ (rot_of_distTriang _ h₁₂)) σ (by
        change σ ≫ w₁₂⟦(1 : ℤ)⟧' = 0
        rw [← hu', Functor.map_comp, reassoc_of% hσ, zero_comp])
    obtain ⟨r, hr⟩ : ∃ r : N ⟶ X₁⟦(1 : ℤ)⟧,
        τ ≫ b⟦(1 : ℤ)⟧' = r ≫ (-(shiftFunctor C (1 : ℤ)).map (a ≫ b)) :=
      Triangle.coyoneda_exact₁ _ (rot_of_distTriang _ h₁₃) _ (by
        change (τ ≫ (shiftFunctor C (1 : ℤ)).map b) ≫ p₁₃⟦(1 : ℤ)⟧' = 0
        rw [Category.assoc, ← Functor.map_comp, ← hu, Functor.map_comp, ← Category.assoc]
        rw [hτ, Preadditive.comp_neg, Preadditive.neg_comp, neg_eq_zero] at hσ
        exact hσ)
    obtain ⟨β, hβ⟩ : ∃ β : N ⟶ Z₂₃, τ + r ≫ a⟦(1 : ℤ)⟧' = β ≫ w₂₃ :=
      Triangle.coyoneda_exact₁ _ h₂₃ _ (by
        change (τ + r ≫ (shiftFunctor C (1 : ℤ)).map a) ≫ b⟦(1 : ℤ)⟧' = 0
        rw [Preadditive.add_comp, hr, Category.assoc, ← Functor.map_comp, Preadditive.comp_neg,
          neg_add_cancel])
    refine ⟨-β, ?_⟩
    rw [Preadditive.neg_comp, ← Category.assoc, ← hβ, Preadditive.add_comp, Category.assoc,
      ← Functor.map_comp, hap, Functor.map_zero, comp_zero, add_zero, hτ, Preadditive.comp_neg]
  -- the cone of the first map is the last object
  obtain ⟨D, p, d, hD⟩ := distinguished_cocone_triangle u
  have hup : u ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hD
  have hpd : p ≫ d = 0 := comp_distTriang_mor_zero₂₃ _ hD
  have hdu : d ≫ u⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hD
  obtain ⟨φ, hφ⟩ : ∃ φ : D ⟶ Z₂₃, v = p ≫ φ := Triangle.yoneda_exact₂ _ hD v huv
  obtain ⟨χ, hχ, hχ'⟩ : ∃ χ : Z₂₃ ⟶ D, p₂₃ ≫ χ = p₁₃ ≫ p ∧ w₂₃ ≫ p₁₂⟦(1 : ℤ)⟧' = χ ≫ d :=
    complete_distinguished_triangle_morphism _ _ h₂₃ hD p₁₂ p₁₃ hu.symm
  have hχφ : χ ≫ φ = 𝟙 _ := by
    obtain ⟨g, hg⟩ : ∃ g : X₂⟦(1 : ℤ)⟧ ⟶ Z₂₃, χ ≫ φ - 𝟙 _ = w₂₃ ≫ g :=
      Triangle.yoneda_exact₃ _ h₂₃ _ (by
        change p₂₃ ≫ (χ ≫ φ - 𝟙 _) = 0
        rw [Preadditive.comp_sub, reassoc_of% hχ, ← hφ, hv, Category.comp_id, sub_self])
    rwa [h₂ g, comp_zero, sub_eq_zero] at hg
  have inj {N : C} (i : N ⟶ D) (hi : i ≫ φ = 0) : i = 0 := by
    obtain ⟨β, hβ⟩ := ex₃ (i ≫ d) (by rw [Category.assoc, hdu, comp_zero])
    obtain ⟨γ, hγ⟩ : ∃ γ : N ⟶ Z₁₃, i - β ≫ χ = γ ≫ p := Triangle.coyoneda_exact₃ _ hD _ (by
      change (i - β ≫ χ) ≫ d = 0
      rw [Preadditive.sub_comp, hβ, Category.assoc, hχ', sub_self])
    have hβ' : β = -γ ≫ v := by
      have := congrArg (· ≫ φ) hγ
      simp only [Preadditive.sub_comp, hi, Category.assoc, hχφ, Category.comp_id, zero_sub,
        ← hφ] at this
      rw [← this, neg_neg]
    obtain ⟨γ', rfl⟩ : ∃ γ' : N ⟶ Z₁₃, i = γ' ≫ p := Triangle.coyoneda_exact₃ _ hD i (by
      change i ≫ d = 0
      rw [hβ, hβ', Preadditive.neg_comp, Category.assoc, hvδ, comp_zero, neg_zero])
    obtain ⟨ε, rfl⟩ := ex₂ γ' (by rw [hφ, ← Category.assoc, hi])
    rw [Category.assoc, hup, comp_zero]
  have hφχ : φ ≫ χ = 𝟙 _ := sub_eq_zero.1 (inj _ (by
    rw [Preadditive.sub_comp, Category.assoc, hχφ, Category.comp_id, Category.id_comp, sub_self]))
  refine isomorphic_distinguished _ hD _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ⟨χ, φ, hχφ, hφχ⟩ ?_ ?_ ?_)
  · exact (Category.comp_id u).trans (Category.id_comp u).symm
  · change v ≫ χ = 𝟙 _ ≫ p
    rw [hφ, Category.assoc, hφχ, Category.comp_id, Category.id_comp]
  · change (w₂₃ ≫ (shiftFunctor C (1 : ℤ)).map p₁₂) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = χ ≫ d
    rw [Functor.map_id, Category.comp_id, hχ']

/-- Let a class of objects be closed under extensions. The cone of a composition lies in it, if the
cones of the two maps do, and there are no maps of degree `-1` to the objects of the class. -/
theorem trW_comp {P : ObjectProperty C} [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms]
    {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} (hX : ∀ ⦃W⦄, P W → ∀ f : X⟦(1 : ℤ)⟧ ⟶ W, f = 0)
    (hY : ∀ ⦃W⦄, P W → ∀ f : Y⟦(1 : ℤ)⟧ ⟶ W, f = 0) (ha : P.trW a) (hb : P.trW b) :
    P.trW (a ≫ b) := by
  obtain ⟨U, p₁₂, w₁₂, h₁₂, hU⟩ := ha
  obtain ⟨V, p₂₃, w₂₃, h₂₃, hV⟩ := hb
  obtain ⟨W, p₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle (a ≫ b)
  obtain ⟨u, hu, hu'⟩ : ∃ u : U ⟶ W, p₁₂ ≫ u = b ≫ p₁₃ ∧ w₁₂ ≫ (𝟙 X)⟦(1 : ℤ)⟧' = u ≫ w₁₃ :=
    complete_distinguished_triangle_morphism _ _ h₁₂ h₁₃ (𝟙 _) b (Category.id_comp _).symm
  obtain ⟨v, hv, hv'⟩ : ∃ v : W ⟶ V, p₁₃ ≫ v = 𝟙 Z ≫ p₂₃ ∧ w₁₃ ≫ a⟦(1 : ℤ)⟧' = v ≫ w₂₃ :=
    complete_distinguished_triangle_morphism _ _ h₁₃ h₂₃ a (𝟙 _) (Category.comp_id _)
  exact ⟨W, p₁₃, w₁₃, h₁₃, P.ext_of_isTriangulatedClosed₂ _ (distinguished_of_comp h₁₂ h₂₃ h₁₃ hu
    (by simpa using hu'.symm) (by simpa using hv) hv' (hX hV) (hY hV)) hU hV⟩

end CategoryTheory.Pretriangulated

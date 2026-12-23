import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Adjunctions whose right adjoint has an inverse

The unit and the counit of an adjunction `L ⊣ R` in a bicategory are invertible if `R` has an
inverse up to isomorphism.
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas

variable {B : Type*} [Bicategory B] {a b c : B} {R : a ⟶ b} {G : b ⟶ a}

/-- A 2-cell in terms of its whiskering with a 1-morphism that has a left inverse. -/
theorem eq_conj_whiskerRight (e : R ≫ G ≅ 𝟙 a) {s t : c ⟶ a} (n : s ⟶ t) :
    n = ((ρ_ s).inv ≫ s ◁ e.inv ≫ (α_ s R G).inv) ≫ n ▷ R ▷ G ≫
      ((α_ t R G).hom ≫ t ◁ e.hom ≫ (ρ_ t).hom) := by
  calc n = 𝟙 _ ⊗≫ s ◁ e.inv ⊗≫ (s ◁ e.hom ≫ n ▷ 𝟙 a) ⊗≫ 𝟙 _ := by
        simp [bicategoricalComp]
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Whiskering with a 1-morphism that has a left inverse is injective on 2-cells. -/
theorem injective_whiskerRight (e : R ≫ G ≅ 𝟙 a) (s t : c ⟶ a) :
    Function.Injective fun m : s ⟶ t => m ▷ R := by
  intro m m' h
  dsimp only at h
  rw [eq_conj_whiskerRight e m, eq_conj_whiskerRight e m', h]

/-- Whiskering with a 1-morphism that has an inverse is bijective on 2-cells. -/
theorem bijective_whiskerRight (e : R ≫ G ≅ 𝟙 a) (e' : G ≫ R ≅ 𝟙 b) (s t : c ⟶ a) :
    Function.Bijective fun m : s ⟶ t => m ▷ R := by
  refine ⟨injective_whiskerRight e s t, fun n => ?_⟩
  refine ⟨((ρ_ s).inv ≫ s ◁ e.inv ≫ (α_ s R G).inv) ≫ n ▷ G ≫
    ((α_ t R G).hom ≫ t ◁ e.hom ≫ (ρ_ t).hom), injective_whiskerRight e' _ _ ?_⟩
  have h := eq_conj_whiskerRight e (((ρ_ s).inv ≫ s ◁ e.inv ≫ (α_ s R G).inv) ≫ n ▷ G ≫
    ((α_ t R G).hom ≫ t ◁ e.hom ≫ (ρ_ t).hom))
  rw [cancel_epi, cancel_mono] at h
  exact h.symm

/-- The counit of an adjunction whose right adjoint has an inverse is invertible. -/
theorem isIso_counit_of_inverse {L : b ⟶ a} (A : Bicategory.Adjunction L R) (e : R ≫ G ≅ 𝟙 a)
    (e' : G ≫ R ≅ 𝟙 b) : IsIso A.counit := by
  have key {t : a ⟶ a} (m : 𝟙 a ⟶ t) : A.homEquiv₂ (A.counit ≫ m) = (λ_ R).inv ≫ m ▷ R := by
    calc _ = (ρ_ R).inv ≫ rightZigzag A.unit A.counit ≫ m ▷ R := by
          rw [Adjunction.homEquiv₂_apply]; simp [rightZigzag, bicategoricalComp]
      _ = _ := by rw [A.right_triangle]; simp
  have hb (t : a ⟶ a) : Function.Bijective fun m : 𝟙 a ⟶ t => A.counit ≫ m := by
    rw [← (A.homEquiv₂ (g := R) (h := t)).bijective.of_comp_iff',
      show A.homEquiv₂ ∘ (fun m : 𝟙 a ⟶ t => A.counit ≫ m) = fun m => (λ_ R).inv ≫ m ▷ R from
        funext key]
    exact (λ_ R).homFromEquiv.bijective.comp (bijective_whiskerRight e e' (𝟙 a) t)
  obtain ⟨m, hm⟩ := (hb (R ≫ L)).2 (𝟙 _)
  exact ⟨m, hm, (hb _).1 (by dsimp only at hm ⊢; rw [reassoc_of% hm, Category.comp_id])⟩

/-- The unit of an adjunction whose right adjoint has an inverse is invertible. -/
theorem isIso_unit_of_inverse {L : b ⟶ a} (A : Bicategory.Adjunction L R) (e : R ≫ G ≅ 𝟙 a)
    (e' : G ≫ R ≅ 𝟙 b) : IsIso A.unit := by
  have := isIso_counit_of_inverse A e e'
  have h₁ : R ◁ A.unit = ((ρ_ R).hom ≫ (λ_ R).inv) ≫ inv (A.counit ▷ R) ≫ (α_ R L R).hom := by
    rw [← A.right_triangle]
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso, Category.assoc,
      IsIso.hom_inv_id_assoc]
    simp
  have h₂ : A.unit = ((λ_ (𝟙 b)).inv ≫ e'.inv ▷ 𝟙 b ≫ (α_ G R (𝟙 b)).hom) ≫ G ◁ R ◁ A.unit ≫
      ((α_ G R (L ≫ R)).inv ≫ e'.hom ▷ (L ≫ R) ≫ (λ_ (L ≫ R)).hom) := by
    calc A.unit = 𝟙 _ ⊗≫ e'.inv ▷ 𝟙 b ⊗≫ (e'.hom ▷ 𝟙 b ≫ 𝟙 b ◁ A.unit) ⊗≫ 𝟙 _ := by
          simp [bicategoricalComp]
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [h₂, h₁]
  infer_instance

/-- An adjunction with invertible unit and counit can be turned round. -/
theorem exists_adjunction_of_isIso {L : b ⟶ a} (A : Bicategory.Adjunction L R) [IsIso A.unit]
    [IsIso A.counit] :
    ∃ A' : Bicategory.Adjunction R L, A'.unit = inv A.counit ∧ A'.counit = inv A.unit := by
  have h₁ := A.right_triangle
  have h₂ := A.left_triangle
  simp only [rightZigzag, leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom,
    whiskerRight_comp, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h₁ h₂
  rw [← IsIso.inv_eq_inv] at h₁ h₂
  refine ⟨{ unit := inv A.counit, counit := inv A.unit, left_triangle := ?_, right_triangle := ?_ },
    rfl, rfl⟩
  · simpa [leftZigzag, bicategoricalComp] using h₁
  · simpa [rightZigzag, bicategoricalComp] using h₂

end ComplementaryLemmas

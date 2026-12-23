import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.Lemmas.TensorCat.Component
import Mathlib.CategoryTheory.Preadditive.Schur

universe w v u

namespace CategoryTheory

open Limits

namespace MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a multi-fusion category with `𝟙 ≅ ⨁_{i ∈ J} 𝟙_i` and `e_i ∈ End(𝟙)` the idempotent onto
`𝟙_i` (projection to `𝟙_i` followed by the inclusion), an object `X` lies in
`TensorCat.componentSubcategory e_m e_n` iff every simple summand `S` of `X` (a simple `S` with maps
`i : S ⟶ X`, `r : X ⟶ S`, `i ≫ r = 𝟙 S`) has `𝟙_m ⊗ S ≠ 0` and `S ⊗ 𝟙_n ≠ 0`.
The module `Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic` defines `TensorCat.componentSubcategory`.
Catalogue: qt-def-component-categories. -/
theorem componentCategory_iff_simple_summands {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C] {J : Type} [Finite J]
    (one : J → C) (ψ : 𝟙_ C ≅ ⨁ one) (m n : J) (X : C) :
    TensorCat.componentSubcategory (ψ.hom ≫ biproduct.π one m ≫ biproduct.ι one m ≫ ψ.inv)
        (ψ.hom ≫ biproduct.π one n ≫ biproduct.ι one n ≫ ψ.inv) X ↔
      ∀ S : C, Simple S → ∀ (i : S ⟶ X) (r : X ⟶ S), i ≫ r = 𝟙 S →
        ¬ IsZero (one m ⊗ S) ∧ ¬ IsZero (S ⊗ one n) := by
  have key : ∀ t : ∀ Y : C, Y ⟶ Y, (∀ {Y Z : C} (f : Y ⟶ Z), f ≫ t Z = t Y ≫ f) →
      (∀ Y, t Y ≫ t Y = t Y) → (t X = 𝟙 X ↔
        ∀ S : C, Simple S → ∀ (i : S ⟶ X) (r : X ⟶ S), i ≫ r = 𝟙 S → t S ≠ 0) := by
    intro t nat idem
    constructor
    · intro h S hS i r hir
      have hS1 : t S = 𝟙 S := by
        calc t S = t S ≫ i ≫ r := by rw [hir, Category.comp_id]
          _ = i ≫ t X ≫ r := by rw [← Category.assoc, ← nat i, Category.assoc]
          _ = 𝟙 S := by rw [h, Category.id_comp, hir]
      rw [hS1]
      exact id_nonzero S
    · intro h
      obtain ⟨N, S, hS, ⟨φ⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := k) X
      have hS1 : ∀ j, t (S j) = 𝟙 (S j) := fun j => by
        have := hS j
        have hne := h (S j) (hS j) (biproduct.ι S j ≫ φ.inv) (φ.hom ≫ biproduct.π S j)
          (by simp)
        have : IsIso (t (S j)) := isIso_of_hom_simple hne
        rw [← cancel_epi (t (S j)), idem, Category.comp_id]
      rw [← cancel_epi φ.inv, Category.comp_id]
      refine biproduct.hom_ext' _ _ fun j => ?_
      rw [← Category.assoc, nat, hS1 j, Category.id_comp]
  have hzL : ∀ {A : C} (b : 𝟙_ C ⟶ A) (a : A ⟶ 𝟙_ C), a ≫ b = 𝟙 A → ∀ S : C,
      ((λ_ S).inv ≫ (b ≫ a) ▷ S ≫ (λ_ S).hom = 0 ↔ IsZero (A ⊗ S)) := by
    intro A b a hab S
    constructor
    · intro h
      have h2 : (b ≫ a) ▷ S = 0 := by
        have : (b ≫ a) ▷ S =
            (λ_ S).hom ≫ ((λ_ S).inv ≫ (b ≫ a) ▷ S ≫ (λ_ S).hom) ≫ (λ_ S).inv := by simp
        rw [this, h]
        simp
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (A ⊗ S) = (a ≫ b ≫ a ≫ b) ▷ S := by
            rw [reassoc_of% hab, hab, id_whiskerRight]
        _ = a ▷ S ≫ (b ≫ a) ▷ S ≫ b ▷ S := by simp only [comp_whiskerRight, Category.assoc]
        _ = 0 := by rw [h2]; simp
    · intro h
      rw [comp_whiskerRight, h.eq_of_src (a ▷ S) 0]
      simp
  have hzR : ∀ {A : C} (b : 𝟙_ C ⟶ A) (a : A ⟶ 𝟙_ C), a ≫ b = 𝟙 A → ∀ S : C,
      ((ρ_ S).inv ≫ S ◁ (b ≫ a) ≫ (ρ_ S).hom = 0 ↔ IsZero (S ⊗ A)) := by
    intro A b a hab S
    constructor
    · intro h
      have h2 : S ◁ (b ≫ a) = 0 := by
        have : S ◁ (b ≫ a) =
            (ρ_ S).hom ≫ ((ρ_ S).inv ≫ S ◁ (b ≫ a) ≫ (ρ_ S).hom) ≫ (ρ_ S).inv := by simp
        rw [this, h]
        simp
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 (S ⊗ A) = S ◁ (a ≫ b ≫ a ≫ b) := by
            rw [reassoc_of% hab, hab, whiskerLeft_id]
        _ = S ◁ a ≫ S ◁ (b ≫ a) ≫ S ◁ b := by simp only [whiskerLeft_comp, Category.assoc]
        _ = 0 := by rw [h2]; simp
    · intro h
      rw [whiskerLeft_comp, h.eq_of_src (S ◁ a) 0]
      simp
  have main : ∀ {A B : C} (b : 𝟙_ C ⟶ A) (a : A ⟶ 𝟙_ C) (b' : 𝟙_ C ⟶ B) (a' : B ⟶ 𝟙_ C),
      a ≫ b = 𝟙 A → a' ≫ b' = 𝟙 B → (TensorCat.componentSubcategory (b ≫ a) (b' ≫ a') X ↔
        ∀ S : C, Simple S → ∀ (i : S ⟶ X) (r : X ⟶ S), i ≫ r = 𝟙 S →
          ¬ IsZero (A ⊗ S) ∧ ¬ IsZero (S ⊗ B)) := by
    intro A B b a b' a' hab hab'
    have idemL : (b ≫ a) ≫ (b ≫ a) = b ≫ a := by simp [reassoc_of% hab]
    have idemR : (b' ≫ a') ≫ (b' ≫ a') = b' ≫ a' := by simp [reassoc_of% hab']
    have kL := key (fun Y => (λ_ Y).inv ≫ (b ≫ a) ▷ Y ≫ (λ_ Y).hom)
      (fun f => by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
        simp only [Category.assoc])
      (fun Y => by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc, idemL])
    have kR := key (fun Y => (ρ_ Y).inv ≫ Y ◁ (b' ≫ a') ≫ (ρ_ Y).hom)
      (fun f => by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
        simp only [Category.assoc])
      (fun Y => by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← whiskerLeft_comp_assoc, idemR])
    rw [TensorCat.componentSubcategory_iff_unitor, kL, kR]
    constructor
    · rintro ⟨hL, hR⟩ S hS i r hir
      exact ⟨fun hz => hL S hS i r hir ((hzL b a hab S).2 hz),
        fun hz => hR S hS i r hir ((hzR b' a' hab' S).2 hz)⟩
    · intro h
      exact ⟨fun S hS i r hir hz => (h S hS i r hir).1 ((hzL b a hab S).1 hz),
        fun S hS i r hir hz => (h S hS i r hir).2 ((hzR b' a' hab' S).1 hz)⟩
  have := main (ψ.hom ≫ biproduct.π one m) (biproduct.ι one m ≫ ψ.inv)
    (ψ.hom ≫ biproduct.π one n) (biproduct.ι one n ≫ ψ.inv) (by simp) (by simp)
  simpa only [Category.assoc] using this

/-- A step towards the printed `|V|²`, not the printed right-dual formula itself: for a nonzero
`x` with `End(x) = k · 𝟙`, the left-dual value `componentSquaredNorm k p q x h` does not depend
on the chosen isomorphism: for every `g : ᘁᘁx ≅ x` it equals the scalar at `p` of
`η ≫ g ▷ ᘁx ≫ ε` times the scalar at `q` of the trace of the left mate of `g⁻¹` on `ᘁx`.
The module `Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic` defines `componentSquaredNorm`.
Catalogue: qt-def-global-dimension-of-an-off-diagonal-component. -/
theorem componentSquaredNorm_eq_of_iso {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [LeftRigidCategory C] (p q : 𝟙_ C ⟶ 𝟙_ C) (x : C) (hx0 : ¬ IsZero x)
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (g : (ᘁ(ᘁx)) ≅ x) :
    componentSquaredNorm k p q x ⟨g⟩ =
      unitComponentScalar k p (η_ (ᘁ(ᘁx)) (ᘁx) ≫ g.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
        unitComponentScalar k q
          (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫ leftAdjointMate g.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx)) := by
  have hsc : ∀ (r t : 𝟙_ C ⟶ 𝟙_ C) (a : k), a ≠ 0 →
      unitComponentScalar k r (a • t) = a * unitComponentScalar k r t := by
    intro r t a ha
    have key : ∀ e : k, (r ≫ (a • t) =e • r ↔ r ≫ t = (a⁻¹ * e) • r) := by
      intro e
      rw [Linear.comp_smul]
      constructor
      · intro h
        rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
      · intro h
        rw [h, smul_smul, mul_inv_cancel_left₀ ha]
    unfold unitComponentScalar
    by_cases h : ∃! e : k, r ≫ t = e • r
    · have h' : ∃! e : k, r ≫ (a • t) =e • r := by
        obtain ⟨e, he, hu⟩ := h
        refine ⟨a * e, (key _).2 (by rw [inv_mul_cancel_left₀ ha]; exact he), fun y hy => ?_⟩
        have := hu _ ((key y).1 hy)
        rw [← this, mul_inv_cancel_left₀ ha]
      rw [dif_pos h, dif_pos h']
      have := h.unique ((key _).1 h'.exists.choose_spec) h.exists.choose_spec
      rw [← this, mul_inv_cancel_left₀ ha]
    · have h' : ¬ ∃! e : k, r ≫ (a • t) =e • r := by
        rintro ⟨e, he, hu⟩
        apply h
        refine ⟨a⁻¹ * e, (key e).1 he, fun y hy => ?_⟩
        have := hu (a * y) ((key _).2 (by rw [inv_mul_cancel_left₀ ha]; exact hy))
        rw [← this, inv_mul_cancel_left₀ ha]
      rw [dif_neg h, dif_neg h', mul_zero]
  set G := (⟨g⟩ : Nonempty ((ᘁ(ᘁx)) ≅ x)).some with hGdef
  obtain ⟨c, hc⟩ := hx (g.inv ≫ G.hom)
  obtain ⟨d, hd⟩ := hx (G.inv ≫ g.hom)
  have hG1 : G.hom = c • g.hom := by
    calc G.hom = g.hom ≫ (g.inv ≫ G.hom) := by simp
      _ = c • g.hom := by rw [hc]; simp
  have hG2 : G.inv = d • g.inv := by
    calc G.inv = (G.inv ≫ g.hom) ≫ g.inv := by simp
      _ = d • g.inv := by rw [hd]; simp
  have hcd : c * d = 1 := by
    have h1 : (c * d) • 𝟙 x = 𝟙 x := by
      calc (c * d) • 𝟙 x = (g.inv ≫ G.hom) ≫ (G.inv ≫ g.hom) := by
            rw [hc, hd]
            simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
            rw [mul_comm d c]
        _ = 𝟙 x := by simp
    by_contra hne
    apply hx0
    rw [IsZero.iff_id_eq_zero]
    have h2 : (c * d - 1) • 𝟙 x = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  have hmate : leftAdjointMate (d • g.inv) = d • leftAdjointMate g.inv := by
    simp [leftAdjointMate]
  rw [componentSquaredNorm, ← hGdef, hG1, hG2, hmate]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp]
  rw [hsc _ _ _ (left_ne_zero_of_mul_eq_one hcd), hsc _ _ _ (right_ne_zero_of_mul_eq_one hcd)]
  linear_combination (unitComponentScalar k p (η_ (ᘁ(ᘁx)) (ᘁx) ≫ g.hom ▷ (ᘁx) ≫ ε_ (ᘁx) x) *
    unitComponentScalar k q
      (η_ (ᘁ(ᘁ(ᘁx))) (ᘁ(ᘁx)) ≫ leftAdjointMate g.inv ▷ (ᘁ(ᘁx)) ≫ ε_ (ᘁ(ᘁx)) (ᘁx))) * hcd

end MonoidalCategory

end CategoryTheory

/-
Adjunctions in bicategories whose composites are presented.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.Anabicategory
import Canon.Lemmas.CategoryTheory.Bicategory.MateUnique
import Canon.Lemmas.CategoryTheory.Bicategory.Zigzag

/-!
# Adjunctions in an anabicategory

The triangle identities of an adjunction can be read with any composites. This file compares them
with those of the bicategory that a choice of composites makes.

## Main definitions

* `CategoryTheory.Anabicategory.IsAdjunction c d η ε`: `η` and `ε` are the unit and the counit of an
  adjunction, for given composites `c` and `d` of the two morphisms.

## Main results

* `CategoryTheory.Anabicategory.isAdjunction_prod_iff`: these are the adjunctions of the bicategory.
* `CategoryTheory.Anabicategory.IsAdjunction.exists_iso`: the unit and the counit are unique up to
  an automorphism of the left adjoint.
-/

universe w v u t

namespace CategoryTheory.Anabicategory

open Bicategory

variable {B : Type t} {T : Anabicategory.{w, v, u} B} {a b : B} {f : T.Hom a b} {g : T.Hom b a}
  {gf gf' : T.Hom a a} {fg fg' : T.Hom b b}

/-- `η` and `ε` are the unit and the counit of an adjunction between `f` and `g`: the triangle
identities hold for all composites. -/
structure IsAdjunction (c : T.Composite f g gf) (d : T.Composite g f fg) (η : T.one a ⟶ gf)
    (ε : fg ⟶ T.one b) : Prop where
  left {x y : T.Hom a b} (p : T.Composite gf f x) (q : T.Composite f fg y) :
    T.map (T.leftUnit f) p η (𝟙 f) ≫ (T.assoc c p d q).hom ≫ T.map q (T.rightUnit f) (𝟙 f) ε = 𝟙 f
  right {x y : T.Hom b a} (p : T.Composite g gf x) (q : T.Composite fg g y) :
    T.map (T.rightUnit g) p (𝟙 g) η ≫ (T.assoc d q c p).inv ≫ T.map q (T.leftUnit g) ε (𝟙 g) = 𝟙 g

/-- The first triangle does not depend on the composites. -/
theorem left_eq {x x' y y' : T.Hom a b} (c : T.Composite f g gf) (c' : T.Composite f g gf')
    (d : T.Composite g f fg) (d' : T.Composite g f fg') (p : T.Composite gf f x)
    (p' : T.Composite gf' f x') (q : T.Composite f fg y) (q' : T.Composite f fg' y')
    (η : T.one a ⟶ gf) (ε : fg ⟶ T.one b) :
    T.map (T.leftUnit f) p' (η ≫ (comparison c c').hom) (𝟙 f) ≫ (T.assoc c' p' d' q').hom ≫
        T.map q' (T.rightUnit f) (𝟙 f) ((comparison d' d).hom ≫ ε) =
      T.map (T.leftUnit f) p η (𝟙 f) ≫ (T.assoc c p d q).hom ≫
        T.map q (T.rightUnit f) (𝟙 f) ε := by
  have e := T.assoc_naturality c p d q c' p' d' q' (𝟙 f) (𝟙 g) (𝟙 f)
  have h : T.map (T.leftUnit f) p' (η ≫ (comparison c c').hom) (𝟙 f) =
      T.map (T.leftUnit f) p η (𝟙 f) ≫ T.map p p' (T.map c c' (𝟙 f) (𝟙 g)) (𝟙 f) := by simp
  rw [h, Category.assoc, reassoc_of% e]
  simp

/-- The second triangle does not depend on the composites. -/
theorem right_eq {x x' y y' : T.Hom b a} (c : T.Composite f g gf) (c' : T.Composite f g gf')
    (d : T.Composite g f fg) (d' : T.Composite g f fg') (p : T.Composite g gf x)
    (p' : T.Composite g gf' x') (q : T.Composite fg g y) (q' : T.Composite fg' g y')
    (η : T.one a ⟶ gf) (ε : fg ⟶ T.one b) :
    T.map (T.rightUnit g) p' (𝟙 g) (η ≫ (comparison c c').hom) ≫ (T.assoc d' q' c' p').inv ≫
        T.map q' (T.leftUnit g) ((comparison d' d).hom ≫ ε) (𝟙 g) =
      T.map (T.rightUnit g) p (𝟙 g) η ≫ (T.assoc d q c p).inv ≫
        T.map q (T.leftUnit g) ε (𝟙 g) := by
  have e := T.assoc_naturality d q c p d' q' c' p' (𝟙 g) (𝟙 f) (𝟙 g)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at e
  have h : T.map (T.rightUnit g) p' (𝟙 g) (η ≫ (comparison c c').hom) =
      T.map (T.rightUnit g) p (𝟙 g) η ≫ T.map p p' (𝟙 g) (T.map c c' (𝟙 f) (𝟙 g)) := by simp
  rw [h, Category.assoc, ← reassoc_of% e]
  simp

/-- One composite for each triangle is enough. -/
theorem IsAdjunction.mk' {c : T.Composite f g gf} {d : T.Composite g f fg} {η : T.one a ⟶ gf}
    {ε : fg ⟶ T.one b} {x y : T.Hom a b} {p : T.Composite gf f x} {q : T.Composite f fg y}
    (h : T.map (T.leftUnit f) p η (𝟙 f) ≫ (T.assoc c p d q).hom ≫
      T.map q (T.rightUnit f) (𝟙 f) ε = 𝟙 f)
    {x' y' : T.Hom b a} {p' : T.Composite g gf x'} {q' : T.Composite fg g y'}
    (h' : T.map (T.rightUnit g) p' (𝟙 g) η ≫ (T.assoc d q' c p').inv ≫
      T.map q' (T.leftUnit g) ε (𝟙 g) = 𝟙 g) : T.IsAdjunction c d η ε where
  left p₁ q₁ := by simpa using (left_eq c c d d p p₁ q q₁ η ε).trans h
  right p₁ q₁ := by simpa using (right_eq c c d d p' p₁ q' q₁ η ε).trans h'

/-- An adjunction for other composites. -/
theorem IsAdjunction.change {c : T.Composite f g gf} {d : T.Composite g f fg} {η : T.one a ⟶ gf}
    {ε : fg ⟶ T.one b} (h : T.IsAdjunction c d η ε) (c' : T.Composite f g gf')
    (d' : T.Composite g f fg') :
    T.IsAdjunction c' d' (η ≫ (comparison c c').hom) ((comparison d' d).hom ≫ ε) where
  left p q := (left_eq c c' d d' (T.prod gf f) p (T.prod f fg) q η ε).trans (h.left _ _)
  right p q := (right_eq c c' d d' (T.prod g gf) p (T.prod fg g) q η ε).trans (h.right _ _)

/-- A morphism of an anabicategory as one of the bicategory. -/
def hom (f : T.Hom a b) : (⟨a⟩ : T.Object) ⟶ ⟨b⟩ :=
  f

private theorem hom_comp_inv_iff {C : Type*} [Category* C] {x y z : C} (i : x ≅ y) (j : z ≅ y)
    {t : y ⟶ y} : i.hom ≫ t ≫ j.inv = i.hom ≫ j.inv ↔ t = 𝟙 y := by
  rw [cancel_epi, ← cancel_mono j.inv, Category.id_comp]

/-- The first triangle identity of the bicategory. -/
theorem leftZigzag_hom_eq_iff {η : T.one a ⟶ T.comp f g} {ε : T.comp g f ⟶ T.one b} :
    leftZigzag (f := hom f) (g := hom g) η ε = (λ_ (hom f)).hom ≫ (ρ_ (hom f)).inv ↔
      T.map (T.leftUnit f) (T.prod _ f) η (𝟙 f) ≫
        (T.assoc (T.prod f g) (T.prod _ f) (T.prod g f) (T.prod f _)).hom ≫
          T.map (T.prod f _) (T.rightUnit f) (𝟙 f) ε = 𝟙 f := by
  have h : T.map (T.prod _ f) (T.prod _ f) η (𝟙 f) ≫
        (T.assoc (T.prod f g) (T.prod _ f) (T.prod g f) (T.prod f _)).hom ≫
          T.map (T.prod f _) (T.prod f _) (𝟙 f) ε =
      T.map (T.prod _ f) (T.leftUnit f) (𝟙 _) (𝟙 f) ≫
        (T.map (T.leftUnit f) (T.prod _ f) η (𝟙 f) ≫
          (T.assoc (T.prod f g) (T.prod _ f) (T.prod g f) (T.prod f _)).hom ≫
            T.map (T.prod f _) (T.rightUnit f) (𝟙 f) ε) ≫
              T.map (T.rightUnit f) (T.prod f _) (𝟙 f) (𝟙 _) := by simp
  have e := (leftZigzag_eq (f := hom f) (g := hom g) η ε).trans h
  exact ⟨fun h => (hom_comp_inv_iff (λ_ (hom f)) (ρ_ (hom f))).1 (e.symm.trans h),
    fun h => e.trans ((hom_comp_inv_iff (λ_ (hom f)) (ρ_ (hom f))).2 h)⟩

/-- The second triangle identity of the bicategory. -/
theorem rightZigzag_hom_eq_iff {η : T.one a ⟶ T.comp f g} {ε : T.comp g f ⟶ T.one b} :
    rightZigzag (f := hom f) (g := hom g) η ε = (ρ_ (hom g)).hom ≫ (λ_ (hom g)).inv ↔
      T.map (T.rightUnit g) (T.prod g _) (𝟙 g) η ≫
        (T.assoc (T.prod g f) (T.prod _ g) (T.prod f g) (T.prod g _)).inv ≫
          T.map (T.prod _ g) (T.leftUnit g) ε (𝟙 g) = 𝟙 g := by
  have h : T.map (T.prod g _) (T.prod g _) (𝟙 g) η ≫
        (T.assoc (T.prod g f) (T.prod _ g) (T.prod f g) (T.prod g _)).inv ≫
          T.map (T.prod _ g) (T.prod _ g) ε (𝟙 g) =
      T.map (T.prod g _) (T.rightUnit g) (𝟙 g) (𝟙 _) ≫
        (T.map (T.rightUnit g) (T.prod g _) (𝟙 g) η ≫
          (T.assoc (T.prod g f) (T.prod _ g) (T.prod f g) (T.prod g _)).inv ≫
            T.map (T.prod _ g) (T.leftUnit g) ε (𝟙 g)) ≫
              T.map (T.leftUnit g) (T.prod _ g) (𝟙 _) (𝟙 g) := by simp
  have e := (rightZigzag_eq (f := hom f) (g := hom g) η ε).trans h
  exact ⟨fun h => (hom_comp_inv_iff (ρ_ (hom g)) (λ_ (hom g))).1 (e.symm.trans h),
    fun h => e.trans ((hom_comp_inv_iff (ρ_ (hom g)) (λ_ (hom g))).2 h)⟩

/-- **Adjunctions with chosen composites** are those of the bicategory. -/
theorem isAdjunction_prod_iff {η : T.one a ⟶ T.comp f g} {ε : T.comp g f ⟶ T.one b} :
    T.IsAdjunction (T.prod f g) (T.prod g f) η ε ↔
      ∃ adj : hom f ⊣ hom g, adj.unit = η ∧ adj.counit = ε := by
  constructor
  · exact fun h => ⟨⟨η, ε, leftZigzag_hom_eq_iff.2 (h.left _ _),
      rightZigzag_hom_eq_iff.2 (h.right _ _)⟩, rfl, rfl⟩
  · rintro ⟨adj, rfl, rfl⟩
    exact .mk' (leftZigzag_hom_eq_iff.1 adj.left_triangle)
      (rightZigzag_hom_eq_iff.1 adj.right_triangle)

/-- The unit and the counit of an adjunction are determined up to an automorphism of the left
adjoint. -/
theorem IsAdjunction.exists_iso {c : T.Composite f g gf} {d : T.Composite g f fg}
    {η η' : T.one a ⟶ gf} {ε ε' : fg ⟶ T.one b} (h : T.IsAdjunction c d η ε)
    (h' : T.IsAdjunction c d η' ε') :
    ∃ e : f ≅ f, η' = η ≫ T.map c c e.hom (𝟙 g) ∧ ε' = T.map d d (𝟙 g) e.inv ≫ ε := by
  obtain ⟨adj, hη, hε⟩ := isAdjunction_prod_iff.1 (h.change (T.prod f g) (T.prod g f))
  obtain ⟨adj', hη', hε'⟩ := isAdjunction_prod_iff.1 (h'.change (T.prod f g) (T.prod g f))
  let e : f ≅ f := @asIso _ _ _ _ (Bicategory.comparison adj' adj) (isIso_comparison adj' adj)
  have h₁ : (η ≫ (comparison c (T.prod f g)).hom) ≫ T.map (T.prod f g) (T.prod f g) e.hom (𝟙 g) =
      η' ≫ (comparison c (T.prod f g)).hom := by
    rw [← hη, ← hη']
    exact unit_comparison adj' adj
  have h₂ : T.map (T.prod g f) (T.prod g f) (𝟙 g) e.hom ≫ (comparison (T.prod g f) d).hom ≫ ε' =
      (comparison (T.prod g f) d).hom ≫ ε := by
    rw [← hε, ← hε']
    exact comparison_counit adj' adj
  refine ⟨e, ?_, ?_⟩
  · rw [← Iso.comp_inv_eq] at h₁
    simpa using h₁.symm
  · rw [← Iso.inv_comp_eq] at h₂
    rw [← h₂]
    simp

end CategoryTheory.Anabicategory

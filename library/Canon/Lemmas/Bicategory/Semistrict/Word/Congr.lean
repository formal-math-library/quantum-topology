import Canon.CategoryTheory.Bicategory.Semistrict.Basic

/-!
# Heterogeneous equality in a strict bicategory

Congruence rules for heterogeneous equality of 1-morphisms and of 2-morphisms of a bicategory,
over equalities of their objects.  In each rule the implicit objects are all free, so a rule
applies to any two sides that agree up to such equalities.

## Main definitions

* `CategoryTheory.Bicategory.homCast`: the identity functor along two equalities of objects.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c d a' b' c' d' : B}

/-- The functor between categories of 1-morphisms of equal objects which is the identity. -/
def homCast (ha : a = a') (hb : b = b') : (a ⟶ b) ⥤ (a' ⟶ b') := by
  subst ha hb
  exact 𝟭 _

/-- Moving a 1-morphism along equalities of objects does nothing to it. -/
theorem homCast_obj (ha : a = a') (hb : b = b') (f : a ⟶ b) :
    HEq ((homCast ha hb).obj f) f := by
  subst ha hb
  rfl

/-- Moving a 2-morphism along equalities of objects does nothing to it. -/
theorem homCast_map (ha : a = a') (hb : b = b') {f g : a ⟶ b} (α : f ⟶ g) :
    HEq ((homCast ha hb).map α) α := by
  subst ha hb
  rfl

/-- Identity 1-morphisms of equal objects. -/
theorem id_hom_heq (ha : a = a') : HEq (𝟙 a) (𝟙 a') := by
  subst ha
  rfl

/-- Identity 2-morphisms of equal 1-morphisms. -/
theorem id_cell_heq (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') :
    HEq (𝟙 f) (𝟙 f') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rfl

/-- The 2-morphism of an equality of 1-morphisms is the identity. -/
theorem eqToHom_cell_heq (ha : a = a') (hb : b = b') {f g : a ⟶ b} (e : f = g) {f' : a' ⟶ b'}
    (hf : HEq f f') : HEq (eqToHom e) (𝟙 f') := by
  subst ha hb e
  obtain rfl := eq_of_heq hf
  rfl

/-- Vertical composites of equal 2-morphisms. -/
theorem comp_cell_heq (ha : a = a') (hb : b = b') {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') {α : f ⟶ g} {β : g ⟶ h} {α' : f' ⟶ g'}
    {β' : g' ⟶ h'} (hα : HEq α α') (hβ : HEq β β') : HEq (α ≫ β) (α' ≫ β') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  rw [eq_of_heq hα, eq_of_heq hβ]

/-- A leading and a trailing 2-morphism of an equality of 1-morphisms may be dropped. -/
theorem eqToHom_conj_cell_heq {f f₀ g g₀ : a ⟶ b} (e : f₀ = f) (e' : g = g₀) (α : f ⟶ g) :
    HEq (eqToHom e ≫ α ≫ eqToHom e') α := by
  subst e e'
  simp

/-- A leading 2-morphism of an equality of 1-morphisms may be dropped. -/
theorem eqToHom_comp_cell_heq {f f₀ g : a ⟶ b} (e : f₀ = f) (α : f ⟶ g) :
    HEq (eqToHom e ≫ α) α := by
  subst e
  simp

/-- A trailing 2-morphism of an equality of 1-morphisms may be dropped. -/
theorem comp_eqToHom_cell_heq {f g g₀ : a ⟶ b} (α : f ⟶ g) (e : g = g₀) :
    HEq (α ≫ eqToHom e) α := by
  subst e
  simp

/-- Whiskering on the left of equal 2-morphisms by equal 1-morphisms. -/
theorem whiskerLeft_cell_heq (ha : a = a') (hb : b = b') (hc : c = c') {p : a ⟶ b}
    {p' : a' ⟶ b'} {f g : b ⟶ c} {f' g' : b' ⟶ c'} (hp : HEq p p') (hf : HEq f f')
    (hg : HEq g g') {α : f ⟶ g} {α' : f' ⟶ g'} (hα : HEq α α') :
    HEq (p ◁ α) (p' ◁ α') := by
  subst ha hb hc
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq hα]

/-- Whiskering on the right of equal 2-morphisms by equal 1-morphisms. -/
theorem whiskerRight_cell_heq (ha : a = a') (hb : b = b') (hc : c = c') {q : b ⟶ c}
    {q' : b' ⟶ c'} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g')
    {α : f ⟶ g} {α' : f' ⟶ g'} (hα : HEq α α') (hq : HEq q q') :
    HEq (α ▷ q) (α' ▷ q') := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hq
  rw [eq_of_heq hα]

/-- A composite of two 2-morphisms along equalities, compared with a composite of two equal
2-morphisms. -/
theorem conj_comp_cell_heq {A C A' C' : B} (hA : A = A') (hC : C = C')
    {f₀ f₁ f₂ f₃ f₄ f₅ : A ⟶ C}
    {g₁ g₂ g₃ : A' ⟶ C'} (e : f₀ = f₁) (e' : f₂ = f₃) (e'' : f₄ = f₅) (hf₁ : HEq f₁ g₁)
    (hf₂ : HEq f₂ g₂) (hf₄ : HEq f₄ g₃) {x : f₁ ⟶ f₂} {y : f₃ ⟶ f₄} {x' : g₁ ⟶ g₂}
    {y' : g₂ ⟶ g₃} (hx : HEq x x') (hy : HEq y y') :
    HEq (eqToHom e ≫ x ≫ eqToHom e' ≫ y ≫ eqToHom e'') (x' ≫ y') := by
  subst hA hC e e' e''
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact comp_cell_heq rfl rfl hf₁ hf₂ hf₄ hx hy

variable [Bicategory.Strict B]

/-- Whiskering on the left by an identity 1-morphism does nothing. -/
theorem id_whiskerLeft_heq {f g : a ⟶ b} (α : f ⟶ g) : HEq (𝟙 a ◁ α) α := by
  rw [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact eqToHom_conj_cell_heq _ _ α

/-- Whiskering on the right by an identity 1-morphism does nothing. -/
theorem whiskerRight_id_heq {f g : a ⟶ b} (α : f ⟶ g) : HEq (α ▷ 𝟙 b) α := by
  rw [whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact eqToHom_conj_cell_heq _ _ α

/-- Whiskering twice on the left is whiskering by the composite. -/
theorem comp_whiskerLeft_heq (p : a ⟶ b) (q : b ⟶ c) {f g : c ⟶ d} (α : f ⟶ g) :
    HEq ((p ≫ q) ◁ α) (p ◁ q ◁ α) := by
  rw [comp_whiskerLeft, Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact eqToHom_conj_cell_heq _ _ _

/-- Whiskering twice on the right is whiskering by the composite. -/
theorem whiskerRight_comp_heq {f g : a ⟶ b} (α : f ⟶ g) (p : b ⟶ c) (q : c ⟶ d) :
    HEq (α ▷ (p ≫ q)) (α ▷ p ▷ q) := by
  rw [whiskerRight_comp, Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact eqToHom_conj_cell_heq _ _ _

/-- Whiskering on the two sides can be done in either order. -/
theorem whisker_assoc_heq (p : a ⟶ b) {f g : b ⟶ c} (α : f ⟶ g) (q : c ⟶ d) :
    HEq ((p ◁ α) ▷ q) (p ◁ α ▷ q) := by
  rw [whisker_assoc, Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv]
  exact eqToHom_conj_cell_heq _ _ _

/-- Whiskering on the left by the 1-morphism of an equality of objects does nothing. -/
theorem eqToHom_whiskerLeft_heq (e : a = b) {f g : b ⟶ c} (α : f ⟶ g) :
    HEq (eqToHom e ◁ α) α := by
  subst e
  exact id_whiskerLeft_heq α

/-- Whiskering on the right by the 1-morphism of an equality of objects does nothing. -/
theorem whiskerRight_eqToHom_heq (e : b = c) {f g : a ⟶ b} (α : f ⟶ g) :
    HEq (α ▷ eqToHom e) α := by
  subst e
  exact whiskerRight_id_heq α

/-- A leading and a trailing 1-morphism of an equality of objects may be dropped. -/
theorem eqToHom_conj_hom_heq (e : a = b) (f : b ⟶ c) (e' : c = d) :
    HEq (eqToHom e ≫ f ≫ eqToHom e') f := by
  subst e e'
  exact heq_of_eq ((Strict.id_comp _).trans (Strict.comp_id f))

omit [Bicategory.Strict B] in
/-- A composite along equalities, compared with a composite of equal 2-morphisms, one factor at
a time. -/
theorem conj_cons_cell_heq {A C A' C' : B} (hA : A = A') (hC : C = C') {f₀ f₁ f₂ f₃ : A ⟶ C}
    {g₁ g₂ g₃ : A' ⟶ C'} (e : f₀ = f₁) (hf₁ : HEq f₁ g₁) (hf₂ : HEq f₂ g₂) (hf₃ : HEq f₃ g₃)
    {x : f₁ ⟶ f₂} {y : f₂ ⟶ f₃} {x' : g₁ ⟶ g₂} {y' : g₂ ⟶ g₃} (hx : HEq x x') (hy : HEq y y') :
    HEq (eqToHom e ≫ x ≫ y) (x' ≫ y') := by
  subst hA hC e
  simp only [eqToHom_refl, Category.id_comp]
  exact comp_cell_heq rfl rfl hf₁ hf₂ hf₃ hx hy

end CategoryTheory.Bicategory

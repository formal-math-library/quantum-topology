import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Equality of 2-morphisms of a bicategory with a single object

In a strict bicategory with at most one object, two 1-morphisms between any objects can be
compared by heterogeneous equality, and so can two 2-morphisms together with their sources and
targets.  This file gives the congruence rules for this comparison: composites, whiskering,
identities, associativity, units and counits of adjunctions and conjugates.

## Main definitions and results

* `DouglasReutter.CellEq α α'`: the sources, the targets and the 2-morphisms are equal.
* `DouglasReutter.CellEq.comp`, `DouglasReutter.CellEq.whiskerLeft`,
  `DouglasReutter.CellEq.whiskerRight`: congruence.
-/

namespace DouglasReutter

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Subsingleton B]
  {a b c d a' b' c' d' : B}

/-- Composites of heterogeneously equal 1-morphisms of a bicategory with a single object are
equal. -/
theorem hom_comp_heq {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  obtain rfl := Subsingleton.elim c c'
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The identity 1-morphism of an equality of objects is the identity of any object. -/
theorem eqToHom_heq_id (h : a = b) (x : B) : HEq (eqToHom h) (𝟙 x) := by
  obtain rfl := Subsingleton.elim x a
  subst h
  rfl

/-- The composite with an identity 1-morphism on the left is the other 1-morphism. -/
theorem id_hom_comp_heq [Bicategory.Strict B] {f : a ⟶ b} {g : b ⟶ c} {g' : a' ⟶ c'}
    (hf : HEq f (𝟙 a')) (hg : HEq g g') : HEq (f ≫ g) g' :=
  (hom_comp_heq hf hg).trans (heq_of_eq (Strict.id_comp g'))

/-- The composite with an identity 1-morphism on the right is the other 1-morphism. -/
theorem hom_comp_id_heq [Bicategory.Strict B] {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g (𝟙 b')) : HEq (f ≫ g) f' :=
  (hom_comp_heq hf hg).trans (heq_of_eq (Strict.comp_id f'))

omit [Subsingleton B] in
/-- A composite of four 2-morphisms with its first three put together. -/
theorem comp_regroup {f₁ f₂ f₃ f₄ f₅ : a ⟶ b} (p : f₁ ⟶ f₂) (q : f₂ ⟶ f₃) (r : f₃ ⟶ f₄)
    (s : f₄ ⟶ f₅) : p ≫ q ≫ r ≫ s = (p ≫ q ≫ r) ≫ s := by
  simp

/-- Two 2-morphisms of a bicategory with a single object are equal, with their sources and
their targets. -/
def CellEq {f g : a ⟶ b} (α : f ⟶ g) {f' g' : a' ⟶ b'} (α' : f' ⟶ g') : Prop :=
  HEq f f' ∧ HEq g g' ∧ HEq α α'

namespace CellEq

variable {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'}

omit [Subsingleton B] in
/-- Every 2-morphism is equal to itself. -/
theorem rfl' (α : f ⟶ g) : CellEq α α :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

omit [Subsingleton B] in
/-- The equality is symmetric. -/
theorem symm {α : f ⟶ g} {α' : f' ⟶ g'} (h : CellEq α α') : CellEq α' α :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

omit [Subsingleton B] in
/-- The equality is transitive. -/
theorem trans {α : f ⟶ g} {α' : f' ⟶ g'} {f'' g'' : c ⟶ d} {α'' : f'' ⟶ g''}
    (h : CellEq α α') (h' : CellEq α' α'') : CellEq α α'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

omit [Subsingleton B] in
/-- 2-morphisms that are equal, between the same 1-morphisms, are equal. -/
theorem of_eq {α β : f ⟶ g} (h : α = β) : CellEq α β :=
  ⟨HEq.rfl, HEq.rfl, heq_of_eq h⟩

omit [Subsingleton B] in
/-- Equal 2-morphisms between the same 1-morphisms are equal on the nose. -/
theorem eq {α β : f ⟶ g} (h : CellEq α β) : α = β :=
  eq_of_heq h.2.2

/-- Vertical composites of equal 2-morphisms are equal. -/
theorem comp {α : f ⟶ g} {β : g ⟶ h} {α' : f' ⟶ g'} {β' : g' ⟶ h'} (hα : CellEq α α')
    (hβ : CellEq β β') : CellEq (α ≫ β) (α' ≫ β') := by
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  obtain ⟨h₁, h₂, h₃⟩ := hα
  obtain ⟨-, h₅, h₆⟩ := hβ
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₅
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₆
  exact rfl' _

/-- Identity 2-morphisms of equal 1-morphisms are equal. -/
theorem id (hf : HEq f f') : CellEq (𝟙 f) (𝟙 f') := by
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  obtain rfl := eq_of_heq hf
  exact rfl' _

/-- The 2-morphism of an equality of 1-morphisms is an identity. -/
theorem eqToHom (e : f = g) (hf : HEq f f') : CellEq (CategoryTheory.eqToHom e) (𝟙 f') := by
  subst e
  exact id hf

omit [Subsingleton B] in
/-- A leading 2-morphism of an equality of 1-morphisms may be dropped. -/
theorem eqToHom_comp (e : f = g) {α : g ⟶ h} {α' : f' ⟶ g'} (hα : CellEq α α') :
    CellEq (CategoryTheory.eqToHom e ≫ α) α' := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

omit [Subsingleton B] in
/-- A trailing 2-morphism of an equality of 1-morphisms may be dropped. -/
theorem comp_eqToHom {α : f ⟶ g} (e : g = h) {α' : f' ⟶ g'} (hα : CellEq α α') :
    CellEq (α ≫ CategoryTheory.eqToHom e) α' := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

/-- A middle identity may be dropped. -/
theorem id_comp {α : f ⟶ g} {β : g ⟶ h} {β' : f' ⟶ g'} (hα : CellEq α (𝟙 f'))
    (hβ : CellEq β β') : CellEq (α ≫ β) β' :=
  (hα.comp hβ).trans (of_eq (Category.id_comp _))

/-- A trailing identity may be dropped. -/
theorem comp_id {α : f ⟶ g} {β : g ⟶ h} {α' : f' ⟶ g'} (hα : CellEq α α')
    (hβ : CellEq β (𝟙 g')) : CellEq (α ≫ β) α' :=
  (hα.comp hβ).trans (of_eq (Category.comp_id _))

/-- Equal 2-morphisms whiskered on the left by equal 1-morphisms are equal. -/
theorem whiskerLeft {p : c ⟶ a} {p' : c' ⟶ a'} (hp : HEq p p') {α : f ⟶ g} {α' : f' ⟶ g'}
    (hα : CellEq α α') : CellEq (p ◁ α) (p' ◁ α') := by
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  obtain rfl := Subsingleton.elim c c'
  obtain rfl := eq_of_heq hp
  obtain ⟨h₁, h₂, h₃⟩ := hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  exact rfl' _

/-- Equal 2-morphisms whiskered on the right by equal 1-morphisms are equal. -/
theorem whiskerRight {α : f ⟶ g} {α' : f' ⟶ g'} (hα : CellEq α α') {q : b ⟶ c} {q' : b' ⟶ c'}
    (hq : HEq q q') : CellEq (α ▷ q) (α' ▷ q') := by
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  obtain rfl := Subsingleton.elim c c'
  obtain rfl := eq_of_heq hq
  obtain ⟨h₁, h₂, h₃⟩ := hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  exact rfl' _

section Strict

variable [Bicategory.Strict B]

omit [Subsingleton B] in
/-- The associator whose 1-morphisms are equal is dropped. -/
theorem associator_hom (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    CellEq (α_ p q r).hom (𝟙 (p ≫ q ≫ r)) := by
  rw [Strict.associator_eqToIso, eqToIso.hom]
  refine ⟨heq_of_eq (Strict.assoc p q r), HEq.rfl, ?_⟩
  generalize Strict.assoc p q r = e
  revert e
  generalize (p ≫ q) ≫ r = s
  rintro rfl
  rfl

/-- The inverse associator is dropped. -/
theorem associator_inv (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    CellEq (α_ p q r).inv (𝟙 (p ≫ q ≫ r)) := by
  rw [Strict.associator_eqToIso, eqToIso.inv]
  exact CellEq.eqToHom _ HEq.rfl

/-- The unitors are dropped. -/
theorem unitors (p : a ⟶ b) :
    CellEq (λ_ p).hom (𝟙 p) ∧ CellEq (λ_ p).inv (𝟙 p) ∧ CellEq (ρ_ p).hom (𝟙 p) ∧
      CellEq (ρ_ p).inv (𝟙 p) := by
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom,
    eqToIso.inv, eqToIso.inv]
  exact ⟨CellEq.eqToHom _ (heq_of_eq (Strict.id_comp p)), CellEq.eqToHom _ HEq.rfl,
    CellEq.eqToHom _ (heq_of_eq (Strict.comp_id p)), CellEq.eqToHom _ HEq.rfl⟩

omit [Subsingleton B] in
/-- Whiskering by an identity 1-morphism on the left changes nothing. -/
theorem id_whiskerLeft_self (α : f ⟶ g) : CellEq (𝟙 a ◁ α) α := by
  refine ⟨heq_of_eq (Strict.id_comp f), heq_of_eq (Strict.id_comp g), ?_⟩
  rw [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  simp

omit [Subsingleton B] in
/-- Whiskering by an identity 1-morphism on the right changes nothing. -/
theorem whiskerRight_id_self (α : f ⟶ g) : CellEq (α ▷ 𝟙 b) α := by
  refine ⟨heq_of_eq (Strict.comp_id f), heq_of_eq (Strict.comp_id g), ?_⟩
  rw [whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv]
  simp

/-- Whiskering by a 1-morphism which is an identity on the left changes nothing. -/
theorem whiskerLeft_of_heq_id {p : c ⟶ a} (hp : HEq p (𝟙 a')) {α : f ⟶ g} {α' : f' ⟶ g'}
    (hα : CellEq α α') : CellEq (p ◁ α) α' :=
  (whiskerLeft hp hα).trans (id_whiskerLeft_self α')

/-- Whiskering by a 1-morphism which is an identity on the right changes nothing. -/
theorem whiskerRight_of_heq_id {α : f ⟶ g} {α' : f' ⟶ g'} (hα : CellEq α α') {q : b ⟶ c}
    (hq : HEq q (𝟙 b')) : CellEq (α ▷ q) α' :=
  (whiskerRight hα hq).trans (whiskerRight_id_self α')

omit [Subsingleton B] in
/-- Whiskering on the two sides can be done in either order. -/
theorem whisker_assoc_self (p : c ⟶ a) (α : f ⟶ g) (q : b ⟶ d) :
    CellEq ((p ◁ α) ▷ q) (p ◁ α ▷ q) := by
  refine ⟨heq_of_eq (Strict.assoc p f q), heq_of_eq (Strict.assoc p g q), ?_⟩
  rw [whisker_assoc, Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv]
  simp

end Strict

/-- Conjugates of equal 2-morphisms under adjunctions between equal 1-morphisms with equal
units and counits are equal. -/
theorem conjugateEquiv {r₁ r₂ : b ⟶ a} {r₁' r₂' : b' ⟶ a'} {A₁ : f ⊣ r₁} {A₂ : g ⊣ r₂}
    {A₁' : f' ⊣ r₁'} {A₂' : g' ⊣ r₂'} (hr₁ : HEq r₁ r₁') (hr₂ : HEq r₂ r₂')
    (hA₁ : CellEq A₁.unit A₁'.unit ∧ CellEq A₁.counit A₁'.counit)
    (hA₂ : CellEq A₂.unit A₂'.unit ∧ CellEq A₂.counit A₂'.counit)
    {α : g ⟶ f} {α' : g' ⟶ f'} (hα : CellEq α α') :
    CellEq (Bicategory.conjugateEquiv A₁ A₂ α) (Bicategory.conjugateEquiv A₁' A₂' α') := by
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  obtain ⟨h₁, h₂, h₃⟩ := hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq hr₁
  obtain rfl := eq_of_heq hr₂
  have e₁ : A₁ = A₁' := by
    cases A₁; cases A₁'
    congr 1
    · exact hA₁.1.eq
    · exact hA₁.2.eq
  have e₂ : A₂ = A₂' := by
    cases A₂; cases A₂'
    congr 1
    · exact hA₂.1.eq
    · exact hA₂.2.eq
  subst e₁ e₂
  exact rfl' _

end CellEq

end DouglasReutter

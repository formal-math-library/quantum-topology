import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# 2-cells of a strict 2-category up to transports of their boundaries

`SameCell η θ` says that the 2-cells `η` and `θ` have equal boundaries and are equal after
transport along these equalities.  It is compatible with the three compositions and with
inverses, which is how the coherence cells of a Gray monoid are compared.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

/-- `η` and `θ` have equal boundaries and are equal up to transport along them. -/
def SameCell {a b : M} {f g f' g' : a ⟶ b} (η : f ⟶ g) (θ : f' ⟶ g') : Prop :=
  ∃ (hf : f = f') (hg : g = g'), η = eqToHom hf ≫ θ ≫ eqToHom hg.symm

namespace SameCell

variable {a b c : M} {f g h f' g' h' f'' g'' : a ⟶ b}

theorem refl (η : f ⟶ g) : SameCell η η := ⟨rfl, rfl, by simp⟩

theorem symm {η : f ⟶ g} {θ : f' ⟶ g'} (e : SameCell η θ) : SameCell θ η := by
  obtain ⟨rfl, rfl, rfl⟩ := e; simpa using refl θ

theorem trans {η : f ⟶ g} {θ : f' ⟶ g'} {ζ : f'' ⟶ g''} (e : SameCell η θ)
    (e' : SameCell θ ζ) : SameCell η ζ := by
  obtain ⟨rfl, rfl, rfl⟩ := e; simpa using e'

theorem heq {η : f ⟶ g} {θ : f' ⟶ g'} (e : SameCell η θ) : HEq η θ := by
  obtain ⟨rfl, rfl, rfl⟩ := e; simp

theorem of_heq (hf : f = f') (hg : g = g') {η : f ⟶ g} {θ : f' ⟶ g'} (e : HEq η θ) :
    SameCell η θ := by
  subst hf hg; cases e; exact refl η

theorem eq {η θ : f ⟶ g} (e : SameCell η θ) : η = θ := eq_of_heq e.heq

theorem comp {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'} {θ' : g' ⟶ h'} (e : SameCell η η')
    (e' : SameCell θ θ') : SameCell (η ≫ θ) (η' ≫ θ') := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨_, rfl, rfl⟩ := e'
  simpa using refl _

theorem eqToHom_left (p : f = g) (θ : g ⟶ h) : SameCell (eqToHom p ≫ θ) θ := by
  subst p; simpa using refl θ

theorem eqToHom_right (η : f ⟶ g) (p : g = h) : SameCell (η ≫ eqToHom p) η := by
  subst p; simpa using refl η

theorem of_eq {η θ : f ⟶ g} (e : η = θ) : SameCell η θ := e ▸ refl η

theorem id_congr (e : f = g) : SameCell (𝟙 f) (𝟙 g) := by subst e; exact refl _

theorem of_isId {η : f ⟶ g} (hη : ∃ e, η = eqToHom e) : SameCell η (𝟙 f) := by
  obtain ⟨rfl, rfl⟩ := hη; simpa using refl (𝟙 f)

theorem comp_isId {η : f ⟶ g} {θ : g ⟶ h} (hθ : ∃ e, θ = eqToHom e) : SameCell (η ≫ θ) η := by
  obtain ⟨e, rfl⟩ := hθ; exact eqToHom_right η e

theorem isId_comp {η : f ⟶ g} {θ : g ⟶ h} (hη : ∃ e, η = eqToHom e) : SameCell (η ≫ θ) θ := by
  obtain ⟨e, rfl⟩ := hη; exact eqToHom_left e θ

theorem of_comp_inv_isId {f' h' : a ⟶ b} {η : f ⟶ f'} {θ : f' ⟶ h'} {i : h ≅ h'}
    (hθ : ∃ e, θ = eqToHom e) (e : ∃ e, η ≫ θ ≫ i.inv = eqToHom e) : SameCell η i.hom := by
  obtain ⟨p, rfl⟩ := hθ; obtain ⟨q, hq⟩ := e
  subst p q
  simp only [eqToHom_refl, Category.id_comp] at hq
  rw [(Iso.comp_inv_eq _).1 hq, Category.id_comp]
  exact refl _

theorem inv {i : f ≅ g} {j : f' ≅ g'} (e : SameCell i.hom j.hom) : SameCell i.inv j.inv := by
  obtain ⟨rfl, rfl, h⟩ := e
  have : i = j := Iso.ext (by simpa using h)
  subst this; exact refl _

theorem whiskerLeft {p q : a ⟶ b} (hp : p = q) {f g f' g' : b ⟶ c} {η : f ⟶ g} {θ : f' ⟶ g'}
    (e : SameCell η θ) : SameCell (p ◁ η) (q ◁ θ) := by
  subst hp; obtain ⟨rfl, rfl, rfl⟩ := e; simpa using refl _

theorem whiskerRight {p q : b ⟶ c} (hp : p = q) {η : f ⟶ g} {θ : f' ⟶ g'}
    (e : SameCell η θ) : SameCell (η ▷ p) (θ ▷ q) := by
  subst hp; obtain ⟨rfl, rfl, rfl⟩ := e; simpa using refl _

variable [Bicategory.Strict M]

theorem whiskerRight_id (η : f ⟶ g) : SameCell (η ▷ 𝟙 b) η := by
  rw [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact (eqToHom_left _ _).trans (eqToHom_right η _)

theorem id_whiskerLeft (η : f ⟶ g) : SameCell (𝟙 a ◁ η) η := by
  rw [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact (eqToHom_left _ _).trans (eqToHom_right η _)

theorem associator_hom {d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ∃ e, (α_ f g h).hom = eqToHom e :=
  ⟨Bicategory.Strict.assoc f g h, by rw [Bicategory.Strict.associator_eqToIso]; rfl⟩

theorem associator_inv {d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ∃ e, (α_ f g h).inv = eqToHom e :=
  ⟨(Bicategory.Strict.assoc f g h).symm, by rw [Bicategory.Strict.associator_eqToIso]; rfl⟩

end SameCell

variable {a b c : M} {f g h : a ⟶ b}

/-- The inverse of a transport is a transport. -/
theorem exists_inv_eqToHom {i : f ≅ g} (e : ∃ e, i.hom = eqToHom e) :
    ∃ e, i.inv = eqToHom e := by
  obtain ⟨rfl, e⟩ := e
  exact ⟨rfl, by rw [show i = Iso.refl _ from Iso.ext e]; rfl⟩

/-- A whiskered transport is a transport. -/
theorem exists_whiskerLeft_eqToHom {d : M} (p : d ⟶ a) {η : f ⟶ g} (e : ∃ e, η = eqToHom e) :
    ∃ e, p ◁ η = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, Bicategory.whiskerLeft_id p f⟩

/-- A whiskered transport is a transport. -/
theorem exists_whiskerRight_eqToHom {η : f ⟶ g} (p : b ⟶ c) (e : ∃ e, η = eqToHom e) :
    ∃ e, η ▷ p = eqToHom e := by
  obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, Bicategory.id_whiskerRight f p⟩

end CategoryTheory.Bicategory

/-
Reduction of unit cells in pastings of a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.EqToHom

/-!
# Reduction of unit cells in a bicategory

A pasting in a bicategory may pass through endo-1-cells `t : a ⟶ a` that come with an
isomorphism `t ≅ 𝟙 a` (for instance `𝟙 ⊗ 𝟙` in a monoidal bicategory, with the unit comparison
of the tensor). To compare two such pastings it is enough to compare them after every such `t`
is replaced by the identity:

* `Triv t` records the isomorphism `t ≅ 𝟙 a`; `Red f` is a 1-cell `f` with a reduced form,
  found by instance search: trivialised cells reduce to identities, composites to composites
  of the reduced forms, everything else to itself.
* `Reduces φ φ₀` says that the 2-cell `φ` becomes `φ₀` between the reduced forms. It is
  compatible with vertical composition and whiskering (`Reduces.comp`, `Reduces.whiskerLeft`,
  `Reduces.whiskerRight`), associators and unitors reduce to associators and unitors, and two
  2-cells with equal reductions are equal (`Reduces.eq_of`).
* The reduction of a composite of whiskered 2-cells is found by `apply_rules` with the lemmas
  of the namespace `Reduces` from hypotheses on its unit cells, a 2-cell between 1-cells
  without unit cells reducing to itself (`Reduces.atom`).
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- A *trivialised* endo-1-cell: a 1-cell `t : a ⟶ a` with a chosen isomorphism to the
identity. -/
class Triv {a : C} (t : a ⟶ a) where
  /-- The isomorphism to the identity. -/
  iso : t ≅ 𝟙 a

/-- An identity 1-cell is trivialised by the identity. -/
instance Triv.id (a : C) : Triv (𝟙 a) :=
  ⟨Iso.refl (𝟙 a)⟩

/-- The trivialisation of an identity 1-cell. -/
theorem Triv.iso_id (a : C) : Triv.iso (t := 𝟙 a) = Iso.refl (𝟙 a) := rfl

/-- A *reduction* of a 1-cell: an isomorphic 1-cell, its reduced form. -/
class Red {a b : C} (f : a ⟶ b) where
  /-- The reduced form. -/
  tgt : a ⟶ b
  /-- The isomorphism to the reduced form. -/
  iso : f ≅ tgt

/-- Every 1-cell is its own reduced form, unless another reduction applies. -/
instance (priority := 10) Red.refl {a b : C} (f : a ⟶ b) : Red f :=
  ⟨f, Iso.refl f⟩

/-- A trivialised endo-1-cell reduces to the identity. -/
instance (priority := 900) Red.ofTriv {a : C} (t : a ⟶ a) [Triv t] : Red t :=
  ⟨𝟙 a, Triv.iso⟩

/-- A composite reduces to the composite of the reduced forms. -/
instance (priority := 100) Red.comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) [Red f] [Red g] :
    Red (f ≫ g) :=
  ⟨Red.tgt f ≫ Red.tgt g,
    whiskerRightIso (Red.iso (f := f)) g ≪≫ whiskerLeftIso (Red.tgt f) (Red.iso (f := g))⟩

/-- The reduced form of a composite. -/
theorem Red.tgt_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) [Red f] [Red g] :
    Red.tgt (f ≫ g) = Red.tgt f ≫ Red.tgt g := rfl

/-- The reduced form of a 1-cell reduced to itself. -/
theorem Red.tgt_refl {a b : C} (f : a ⟶ b) : @Red.tgt _ _ _ _ f (Red.refl f) = f := rfl

/-- The reduced form of a trivialised 1-cell. -/
theorem Red.tgt_ofTriv {a : C} (t : a ⟶ a) [Triv t] : Red.tgt t = 𝟙 a := rfl

/-- The reduction isomorphism of a composite. -/
theorem Red.iso_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) [Red f] [Red g] :
    Red.iso (f := f ≫ g) =
      whiskerRightIso (Red.iso (f := f)) g ≪≫ whiskerLeftIso (Red.tgt f) (Red.iso (f := g)) := rfl

/-- The reduction isomorphism of a 1-cell reduced to itself. -/
theorem Red.iso_refl {a b : C} (f : a ⟶ b) : @Red.iso _ _ _ _ f (Red.refl f) = Iso.refl f := rfl

/-- The reduction isomorphism of a trivialised 1-cell. -/
theorem Red.iso_ofTriv {a : C} (t : a ⟶ a) [Triv t] : Red.iso (f := t) = Triv.iso := rfl

/-- A 2-cell `φ : f ⟶ g` *reduces to* `φ₀` between the reduced forms of `f` and `g`. -/
def Reduces {a b : C} {f g : a ⟶ b} [Red f] [Red g] (φ : f ⟶ g)
    (φ₀ : Red.tgt f ⟶ Red.tgt g) : Prop :=
  φ ≫ (Red.iso (f := g)).hom = (Red.iso (f := f)).hom ≫ φ₀

namespace Reduces

/-- Reductions compose vertically. -/
theorem comp {a b : C} {f g h : a ⟶ b} [Red f] [Red g] [Red h] {φ : f ⟶ g} {ψ : g ⟶ h}
    {φ₀ : Red.tgt f ⟶ Red.tgt g} {ψ₀ : Red.tgt g ⟶ Red.tgt h} (h₁ : Reduces φ φ₀)
    (h₂ : Reduces ψ ψ₀) : Reduces (φ ≫ ψ) (φ₀ ≫ ψ₀) := by
  unfold Reduces at *
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

/-- Reductions are compatible with left whiskering. -/
theorem whiskerLeft {a b c : C} (f : a ⟶ b) [Red f] {g g' : b ⟶ c} [Red g] [Red g']
    {φ : g ⟶ g'} {φ₀ : Red.tgt g ⟶ Red.tgt g'} (h : Reduces φ φ₀) :
    Reduces (f ◁ φ) (Red.tgt f ◁ φ₀) := by
  unfold Reduces at *
  simp only [Red.iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp, h,
    whiskerLeft_comp, Category.assoc]

/-- Reductions are compatible with right whiskering. -/
theorem whiskerRight {a b c : C} {f f' : a ⟶ b} [Red f] [Red f'] {φ : f ⟶ f'}
    {φ₀ : Red.tgt f ⟶ Red.tgt f'} (h : Reduces φ φ₀) (g : b ⟶ c) [Red g] :
    Reduces (φ ▷ g) (φ₀ ▷ Red.tgt g) := by
  unfold Reduces at *
  simp only [Red.iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc,
    Category.assoc, whisker_exchange]

/-- An associator reduces to the associator of the reduced forms. -/
theorem associator_hom {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) [Red f] [Red g]
    [Red h] : Reduces (α_ f g h).hom (α_ (Red.tgt f) (Red.tgt g) (Red.tgt h)).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- An inverse associator reduces to the inverse associator of the reduced forms. -/
theorem associator_inv {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) [Red f] [Red g]
    [Red h] : Reduces (α_ f g h).inv (α_ (Red.tgt f) (Red.tgt g) (Red.tgt h)).inv := by
  unfold Reduces
  simp only [Red.iso_comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- A left unitor reduces to the left unitor of the reduced form. -/
theorem leftUnitor_hom {a b : C} (f : a ⟶ b) [Red f] :
    Reduces (λ_ f).hom (λ_ (Red.tgt f)).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  bicategory

/-- An inverse left unitor reduces to that of the reduced form. -/
theorem leftUnitor_inv {a b : C} (f : a ⟶ b) [Red f] :
    Reduces (λ_ f).inv (λ_ (Red.tgt f)).inv := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  bicategory

/-- A right unitor reduces to the right unitor of the reduced form. -/
theorem rightUnitor_hom {a b : C} (f : a ⟶ b) [Red f] :
    Reduces (ρ_ f).hom (ρ_ (Red.tgt f)).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  bicategory

/-- An inverse right unitor reduces to that of the reduced form. -/
theorem rightUnitor_inv {a b : C} (f : a ⟶ b) [Red f] :
    Reduces (ρ_ f).inv (ρ_ (Red.tgt f)).inv := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  bicategory

/-- A 2-cell between 1-cells that are their own reduced forms reduces to itself. -/
theorem atom {a b : C} {f g : a ⟶ b} [Red f] [Red g] (φ : f ⟶ g) (hf : Red.tgt f = f)
    (hg : Red.tgt g = g)
    (h : φ ≫ (Red.iso (f := g)).hom ≫ eqToHom hg = ((Red.iso (f := f)).hom ≫ eqToHom hf) ≫ φ) :
    Reduces φ (eqToHom hf ≫ φ ≫ eqToHom hg.symm) := by
  unfold Reduces
  rw [← Category.assoc (Red.iso (f := f)).hom, ← Category.assoc, ← h]
  simp

/-- The identity 2-cell reduces to the identity. -/
theorem id {a b : C} (f : a ⟶ b) [Red f] : Reduces (𝟙 f) (𝟙 (Red.tgt f)) := by
  unfold Reduces
  rw [Category.id_comp, Category.comp_id]

/-- The inverse unit square `λ ≫ ρ⁻¹ : 𝟙 ≫ x ⟶ x ≫ 𝟙` of a 1-cell reduces to itself. -/
theorem unitSquare_inv {a b : C} (x : a ⟶ b) :
    Reduces (f := 𝟙 a ≫ x) (g := x ≫ 𝟙 b) (ρ_ x ≪≫ (λ_ x).symm).inv
      ((λ_ x).hom ≫ (ρ_ x).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Triv.iso_id,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight,
    whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.trans_inv, Iso.symm_inv]

/-- The trivialisation of a trivialised 1-cell reduces to the identity. -/
theorem triv_hom {a : C} (t : a ⟶ a) [Triv t] :
    Reduces (Triv.iso (t := t)).hom (𝟙 (𝟙 a)) := by
  unfold Reduces
  exact (Category.comp_id _).trans (Category.comp_id _).symm

/-- The inverse of the trivialisation of a trivialised 1-cell reduces to the identity. -/
theorem triv_inv {a : C} (t : a ⟶ a) [Triv t] :
    Reduces (Triv.iso (t := t)).inv (𝟙 (𝟙 a)) := by
  unfold Reduces
  exact (Iso.inv_hom_id _).trans (Category.comp_id _).symm

/-- The inverse of an invertible 2-cell reduces to the inverse. -/
theorem iso_inv {a b : C} {f g : a ⟶ b} [Red f] [Red g] (e : f ≅ g)
    (e₀ : Red.tgt f ≅ Red.tgt g) (h : Reduces e.hom e₀.hom) : Reduces e.inv e₀.inv := by
  unfold Reduces at *
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Two 2-cells with equal reductions are equal. -/
theorem eq_of {a b : C} {f g : a ⟶ b} [Red f] [Red g] {φ ψ : f ⟶ g}
    {φ₀ ψ₀ : Red.tgt f ⟶ Red.tgt g} (h₁ : Reduces φ φ₀) (h₂ : Reduces ψ ψ₀) (h : φ₀ = ψ₀) :
    φ = ψ := by
  unfold Reduces at *
  subst h
  exact (cancel_mono (Red.iso (f := g)).hom).1 (h₁.trans h₂.symm)

end Reduces

end CategoryTheory.Bicategory

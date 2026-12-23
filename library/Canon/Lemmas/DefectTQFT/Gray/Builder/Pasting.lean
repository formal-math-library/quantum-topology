/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Bicategory/EqToHom.lean
  Copyright (c) 2025 Robin Carlier. Authors: Robin Carlier
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Equal cells over equal boundaries

Cells of a bicategory whose boundaries are equal without being the same expression are compared
with `HEq`. This file has the congruences for composition and whiskering, the equality of two
pseudofunctors from such comparisons, and the pasting of three interchange cells that compares
the two bracketings of a threefold product.

## Main results

* `DefectTQFT.Pasting.pseudofunctor_ext`: pseudofunctors with equal values and cells are equal.
* `DefectTQFT.Pasting.paste_eq_paste'`: the two orders of the three interchange cells agree.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

namespace DefectTQFT.Pasting

section Congr

variable {B : Type u} [Bicategory.{w, v} B]

/-- Composites of equal 1-morphisms are equal. -/
theorem comp_heq {x x' y y' z z' : B} (hx : x = x') (hy : y = y') (hz : z = z') {f : x ⟶ y}
    {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hx hy hz
  cases hf; cases hg
  rfl

/-- The identity 1-morphisms of equal objects are equal. -/
theorem id_heq {x x' : B} (hx : x = x') : HEq (𝟙 x) (𝟙 x') := by
  subst hx; rfl

/-- Identifications of equal 1-morphisms are equal 2-morphisms. -/
theorem eqToHom_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} (h : f = g)
    {f' g' : x' ⟶ y'} (h' : f' = g') (hf : HEq f f') : HEq (eqToHom h) (eqToHom h') := by
  subst hx hy h h'
  cases hf
  rfl

/-- Vertical composites of equal 2-morphisms are equal. -/
theorem vcomp_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {f g h : x ⟶ y}
    {f' g' h' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') {η : f ⟶ g}
    {η' : f' ⟶ g'} {θ : g ⟶ h} {θ' : g' ⟶ h'} (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (η ≫ θ) (η' ≫ θ') := by
  subst hx hy
  cases hf; cases hg; cases hh; cases hη; cases hθ
  rfl

/-- Left whiskerings of equal 2-morphisms are equal. -/
theorem whiskerLeft_heq {x x' y y' z z' : B} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {f' : x' ⟶ y'} (hf : HEq f f') {g h : y ⟶ z} {g' h' : y' ⟶ z'}
    (hg : HEq g g') (hh : HEq h h') {η : g ⟶ h} {η' : g' ⟶ h'} (hη : HEq η η') :
    HEq (f ◁ η) (f' ◁ η') := by
  subst hx hy hz
  cases hf; cases hg; cases hh; cases hη
  rfl

/-- Right whiskerings of equal 2-morphisms are equal. -/
theorem whiskerRight_heq {x x' y y' z z' : B} (hx : x = x') (hy : y = y') (hz : z = z')
    {f g : x ⟶ y} {f' g' : x' ⟶ y'} (hf : HEq f f') (hg : HEq g g') {η : f ⟶ g}
    {η' : f' ⟶ g'} (hη : HEq η η') {h : y ⟶ z} {h' : y' ⟶ z'} (hh : HEq h h') :
    HEq (η ▷ h) (η' ▷ h') := by
  subst hx hy hz
  cases hf; cases hg; cases hη; cases hh
  rfl

/-- A 2-morphism and its composites with identifications of 1-morphisms are equal. -/
theorem conj_eqToHom_heq {x y : B} {f f' g g' : x ⟶ y} (h : f' = f) (η : f ⟶ g) (h' : g = g') :
    HEq (eqToHom h ≫ η ≫ eqToHom h') η := by
  subst h h'
  simp

/-- A left whiskering by an equal 1-morphism, with identifications. -/
theorem whiskerLeft_congr {x y z : B} {f f' : x ⟶ y} (h : f = f') {g g' : y ⟶ z} (η : g ⟶ g') :
    f ◁ η = eqToHom (by rw [h]) ≫ f' ◁ η ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- A right whiskering by an equal 1-morphism, with identifications. -/
theorem whiskerRight_congr {x y z : B} {f f' : x ⟶ y} (η : f ⟶ f') {g g' : y ⟶ z}
    (h : g = g') : η ▷ g = eqToHom (by rw [h]) ≫ η ▷ g' ≫ eqToHom (by rw [h]) := by
  subst h; simp

end Congr

section Triple

variable {B : Type u} [Bicategory.{w, v} B]

/-- The product of three 2-morphisms in a row. -/
def triple {x y z t : B} {a a' : x ⟶ y} {b b' : y ⟶ z} {c c' : z ⟶ t} (η : a ⟶ a') (θ : b ⟶ b')
    (κ : c ⟶ c') : a ≫ b ≫ c ⟶ a' ≫ b' ≫ c' :=
  η ▷ (b ≫ c) ≫ a' ◁ θ ▷ c ≫ a' ◁ b' ◁ κ

/-- Equal factors have equal triple products. -/
theorem triple_heq {x y z t x₁ y₁ z₁ t₁ : B} (hx : x = x₁) (hy : y = y₁) (hz : z = z₁)
    (ht : t = t₁) {a a' : x ⟶ y} {b b' : y ⟶ z} {c c' : z ⟶ t} {η : a ⟶ a'} {θ : b ⟶ b'}
    {κ : c ⟶ c'} {A A' : x₁ ⟶ y₁} {D D' : y₁ ⟶ z₁} {E E' : z₁ ⟶ t₁} {η₁ : A ⟶ A'}
    {θ₁ : D ⟶ D'} {κ₁ : E ⟶ E'} (ha : HEq a A) (ha' : HEq a' A') (hb : HEq b D)
    (hb' : HEq b' D') (hc : HEq c E) (hc' : HEq c' E') (hη : HEq η η₁) (hθ : HEq θ θ₁)
    (hκ : HEq κ κ₁) : HEq (triple η θ κ) (triple η₁ θ₁ κ₁) := by
  subst hx hy hz ht
  cases ha; cases ha'; cases hb; cases hb'; cases hc; cases hc'; cases hη; cases hθ; cases hκ
  rfl

end Triple

section Ext

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- Two pseudofunctors with equal values on objects, 1-morphisms and 2-morphisms and equal
comparison cells are equal. -/
theorem pseudofunctor_ext {F G : B ⥤ᵖ C} (h₀ : ∀ x, F.obj x = G.obj x)
    (h₁ : ∀ {x y : B} (f : x ⟶ y), HEq (F.map f) (G.map f))
    (h₂ : ∀ {x y : B} {f g : x ⟶ y} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η))
    (hId : ∀ x, HEq (F.mapId x).hom (G.mapId x).hom)
    (hComp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z),
      HEq (F.mapComp f g).hom (G.mapComp f g).hom) : F = G := by
  rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, Fid, Fcomp, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, Gid, Gcomp, _, _, _, _, _⟩
  obtain rfl : Fo = Go := funext h₀
  obtain rfl : @Fm = @Gm := by funext x y f; exact eq_of_heq (h₁ f)
  obtain rfl : @Fm₂ = @Gm₂ := by funext x y f g η; exact eq_of_heq (h₂ η)
  obtain rfl : @Fid = @Gid := funext fun x => Iso.ext (eq_of_heq (hId x))
  obtain rfl : @Fcomp = @Gcomp := by
    funext x y z f g
    exact Iso.ext (eq_of_heq (hComp f g))
  rfl

end Ext

section Paste

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  {p₀ p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ : B} (a : p₀ ⟶ p₁) {a' : p₁ ⟶ p₂} {b : p₂ ⟶ p₃}
  {b' : p₃ ⟶ p₄} {c : p₄ ⟶ p₅} (c' : p₅ ⟶ p₆) {b₁ : p₁ ⟶ q₁} {a₁ : q₁ ⟶ p₃} {c₁ : p₃ ⟶ q₂}
  {b₂ : q₂ ⟶ p₅} {c₂ : q₁ ⟶ q₃} {a₂ : q₃ ⟶ q₂} (σ₁ : a' ≫ b ⟶ b₁ ≫ a₁)
  (σ₂ : b' ≫ c ⟶ c₁ ≫ b₂) (σ₃ : a₁ ≫ c₁ ⟶ c₂ ≫ a₂)

/-- Three interchanges in a row of six 1-morphisms, the first pair first. -/
def paste : a ≫ a' ≫ b ≫ b' ≫ c ≫ c' ⟶ a ≫ b₁ ≫ c₂ ≫ a₂ ≫ b₂ ≫ c' :=
  eqToHom (by simp) ≫ a ◁ σ₁ ▷ (b' ≫ c ≫ c') ≫ eqToHom (by simp) ≫
    (a ≫ b₁ ≫ a₁) ◁ σ₂ ▷ c' ≫ eqToHom (by simp) ≫ (a ≫ b₁) ◁ σ₃ ▷ (b₂ ≫ c') ≫
      eqToHom (by simp)

/-- Three interchanges in a row of six 1-morphisms, the second pair first. -/
def paste' : a ≫ a' ≫ b ≫ b' ≫ c ≫ c' ⟶ a ≫ b₁ ≫ c₂ ≫ a₂ ≫ b₂ ≫ c' :=
  eqToHom (by simp) ≫ (a ≫ a' ≫ b) ◁ σ₂ ▷ c' ≫ eqToHom (by simp) ≫
    a ◁ σ₁ ▷ (c₁ ≫ b₂ ≫ c') ≫ eqToHom (by simp) ≫ (a ≫ b₁) ◁ σ₃ ▷ (b₂ ≫ c') ≫
      eqToHom (by simp)

/-- The two orders of three interchanges agree, as the first two have disjoint supports. -/
theorem paste_eq_paste' : paste a c' σ₁ σ₂ σ₃ = paste' a c' σ₁ σ₂ σ₃ := by
  simp [paste, paste', Strict.associator_eqToIso]
  have h := congrArg (fun t => a ◁ (t ▷ c')) (whisker_exchange σ₁ σ₂)
  simp [Strict.associator_eqToIso] at h
  replace h := h.symm
  rw [eqToHom_comp_iff] at h
  simp only [← Category.assoc] at h
  rw [comp_eqToHom_iff] at h
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h
  simp [reassoc_of% h]

end Paste

section PasteCongr

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Equal data have equal pastings of three interchanges. -/
theorem paste_heq {p₀ p₁ p₂ p₃ p₄ p₅ p₆ q₁ q₂ q₃ r₀ r₁ r₂ r₃ r₄ r₅ r₆ s₁ s₂ s₃ : B}
    (h₀ : p₀ = r₀) (h₁ : p₁ = r₁) (h₂ : p₂ = r₂) (h₃ : p₃ = r₃) (h₄ : p₄ = r₄) (h₅ : p₅ = r₅)
    (h₆ : p₆ = r₆) (k₁ : q₁ = s₁) (k₂ : q₂ = s₂) (k₃ : q₃ = s₃)
    {a : p₀ ⟶ p₁} {a' : p₁ ⟶ p₂} {b : p₂ ⟶ p₃} {b' : p₃ ⟶ p₄} {c : p₄ ⟶ p₅} {c' : p₅ ⟶ p₆}
    {b₁ : p₁ ⟶ q₁} {a₁ : q₁ ⟶ p₃} {c₁ : p₃ ⟶ q₂} {b₂ : q₂ ⟶ p₅} {c₂ : q₁ ⟶ q₃}
    {a₂ : q₃ ⟶ q₂} {σ₁ : a' ≫ b ⟶ b₁ ≫ a₁} {σ₂ : b' ≫ c ⟶ c₁ ≫ b₂}
    {σ₃ : a₁ ≫ c₁ ⟶ c₂ ≫ a₂}
    {A : r₀ ⟶ r₁} {A' : r₁ ⟶ r₂} {D : r₂ ⟶ r₃} {D' : r₃ ⟶ r₄} {E : r₄ ⟶ r₅} {E' : r₅ ⟶ r₆}
    {D₁ : r₁ ⟶ s₁} {A₁ : s₁ ⟶ r₃} {E₁ : r₃ ⟶ s₂} {D₂ : s₂ ⟶ r₅} {E₂ : s₁ ⟶ s₃}
    {A₂ : s₃ ⟶ s₂} {τ₁ : A' ≫ D ⟶ D₁ ≫ A₁} {τ₂ : D' ≫ E ⟶ E₁ ≫ D₂}
    {τ₃ : A₁ ≫ E₁ ⟶ E₂ ≫ A₂}
    (ha : HEq a A) (ha' : HEq a' A') (hb : HEq b D) (hb' : HEq b' D') (hc : HEq c E)
    (hc' : HEq c' E') (hb₁ : HEq b₁ D₁) (ha₁ : HEq a₁ A₁) (hc₁ : HEq c₁ E₁) (hb₂ : HEq b₂ D₂)
    (hc₂ : HEq c₂ E₂) (ha₂ : HEq a₂ A₂) (hσ₁ : HEq σ₁ τ₁) (hσ₂ : HEq σ₂ τ₂) (hσ₃ : HEq σ₃ τ₃) :
    HEq (paste a c' σ₁ σ₂ σ₃) (paste A E' τ₁ τ₂ τ₃) := by
  subst h₀ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃
  cases ha; cases ha'; cases hb; cases hb'; cases hc; cases hc'; cases hb₁; cases ha₁
  cases hc₁; cases hb₂; cases hc₂; cases ha₂; cases hσ₁; cases hσ₂; cases hσ₃
  rfl

end PasteCongr

end DefectTQFT.Pasting

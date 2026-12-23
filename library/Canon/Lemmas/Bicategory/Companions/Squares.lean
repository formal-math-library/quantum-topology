/-
Squares over marked 1-morphisms: pasting, the law of modifications and globular squares.
-/
import Canon.Lemmas.Bicategory.Companions.Basic

/-!
# Squares over marked 1-morphisms

A 2-isomorphism `n : f ≫ x' ≅ x ≫ g` whose vertical sides `x` and `x'` are marked *is a square*
on a core `p` when, in the markings, it is the 2-morphism of the square `p`.  Squares paste, and
the 2-isomorphism is determined by its core.  So two composites of naturality 2-isomorphisms with
one core commute with any canonical 2-morphisms of their sides: this is the law of a
modification.

## Main definitions

* `CategoryTheory.Bicategory.Companions.IsSquare`, `Companions.IsTwoCell`.

## Main results

* `Companions.IsSquare.modification`, `Companions.IsSquare.comm`.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {a b a' b' a'' b'' : B}

/-- The 2-morphism of a square does not depend on how its tight morphisms are given. -/
theorem cell_congr {f : a ⟶ b} {g : a' ⟶ b'} {φ φ' : K.Tight a a'} {ψ ψ' : K.Tight b b'}
    {p : K.Core f g} (hφ : φ = φ') (hψ : ψ = ψ') (h : K.IsOver φ ψ p) (h' : K.IsOver φ' ψ' p) :
    f ◁ eqToHom (congrArg K.companion hψ) ≫ (K.cell φ' ψ' p h').hom =
      (K.cell φ ψ p h).hom ≫ eqToHom (congrArg K.companion hφ) ▷ g := by
  subst hφ hψ
  simp

/-- The 2-isomorphism `n : f ≫ x' ≅ x ≫ g` is the square on the core `p` in the markings of
`x` and `x'`. -/
def IsSquare {f : a ⟶ b} {g : a' ⟶ b'} {x : a ⟶ a'} {x' : b ⟶ b'} [mx : K.Marked x]
    [mx' : K.Marked x'] (n : f ≫ x' ≅ x ≫ g) (p : K.Core f g) : Prop :=
  ∃ h : K.IsOver mx.tight mx'.tight p,
    n.hom ≫ mx.iso.hom ▷ g = f ◁ mx'.iso.hom ≫ (K.cell mx.tight mx'.tight p h).hom

/-- The 2-morphism of a square is a square. -/
theorem isSquare_cell {f : a ⟶ b} {g : a' ⟶ b'} {φ : K.Tight a a'} {ψ : K.Tight b b'}
    {p : K.Core f g} (h : K.IsOver φ ψ p) : K.IsSquare (K.cell φ ψ p h) p := by
  refine ⟨h, ?_⟩
  rw [iso_companion, iso_companion]
  change (K.cell φ ψ p h).hom ≫ 𝟙 _ ▷ g = f ◁ 𝟙 _ ≫ _
  simp
  rfl

/-- The naturality square of an identity transformation is the square on the identity core. -/
theorem isSquare_idNat (f : a ⟶ b) : K.IsSquare (idNat f) (K.idCore f) :=
  ⟨K.isOver_idCore f, (K.cell_idCore f).symm⟩

variable {K}

/-- Pasted 2-isomorphisms which agree with squares agree after the pasting. -/
theorem paste_naturality {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''} {x₁ y₁ : a ⟶ a'}
    {x₁' y₁' : b ⟶ b'} {x₂ y₂ : a' ⟶ a''} {x₂' y₂' : b' ⟶ b''} (i₁ : x₁ ⟶ y₁)
    (i₁' : x₁' ⟶ y₁') (i₂ : x₂ ⟶ y₂) (i₂' : x₂' ⟶ y₂') (n₁ : f ≫ x₁' ≅ x₁ ≫ g)
    (n₂ : g ≫ x₂' ≅ x₂ ≫ h) (c₁ : f ≫ y₁' ≅ y₁ ≫ g) (c₂ : g ≫ y₂' ≅ y₂ ≫ h)
    (e₁ : n₁.hom ≫ i₁ ▷ g = f ◁ i₁' ≫ c₁.hom) (e₂ : n₂.hom ≫ i₂ ▷ h = g ◁ i₂' ≫ c₂.hom) :
    (pasteNat n₁ n₂).hom ≫ (i₁ ▷ x₂ ≫ y₁ ◁ i₂) ▷ h =
      f ◁ (i₁' ▷ x₂' ≫ y₁' ◁ i₂') ≫ (pasteNat c₁ c₂).hom := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ n₁.hom ▷ x₂' ⊗≫ (x₁ ◁ n₂.hom ≫ i₁ ▷ (x₂ ≫ h)) ⊗≫
      y₁ ◁ i₂ ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (n₁.hom ≫ i₁ ▷ g) ▷ x₂' ⊗≫ y₁ ◁ (n₂.hom ≫ i₂ ▷ h) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ i₁' ▷ x₂' ⊗≫ (c₁.hom ▷ x₂' ≫ (y₁ ≫ g) ◁ i₂') ⊗≫ y₁ ◁ c₂.hom ⊗≫
        𝟙 _ := by
      rw [e₁, e₂]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Squares paste to the square on the composite core. -/
theorem IsSquare.paste {f : a ⟶ b} {g : a' ⟶ b'} {h : a'' ⟶ b''} {x₁ : a ⟶ a'}
    {x₁' : b ⟶ b'} {x₂ : a' ⟶ a''} {x₂' : b' ⟶ b''} {m₁ : K.Marked x₁} {m₁' : K.Marked x₁'}
    {m₂ : K.Marked x₂} {m₂' : K.Marked x₂'} {n₁ : f ≫ x₁' ≅ x₁ ≫ g}
    {n₂ : g ≫ x₂' ≅ x₂ ≫ h} {p : K.Core f g} {q : K.Core g h} (h₁ : K.IsSquare n₁ p)
    (h₂ : K.IsSquare n₂ q) : K.IsSquare (pasteNat n₁ n₂) (K.transCore p q) := by
  obtain ⟨o₁, e₁⟩ := h₁
  obtain ⟨o₂, e₂⟩ := h₂
  refine ⟨K.isOver_transCore o₁ o₂, ?_⟩
  have e := paste_naturality _ _ _ _ n₁ n₂ _ _ e₁ e₂
  rw [iso_comp, iso_comp]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc _ = ((pasteNat n₁ n₂).hom ≫ (m₁.iso.hom ▷ x₂ ≫ K.companion m₁.tight ◁ m₂.iso.hom) ▷ h) ≫
      (K.compIso m₁.tight m₂.tight).hom ▷ h := by simp
    _ = f ◁ (m₁'.iso.hom ▷ x₂' ≫ K.companion m₁'.tight ◁ m₂'.iso.hom) ≫
        ((pasteNat (K.cell _ _ p o₁) (K.cell _ _ q o₂)).hom ≫
          (K.compIso m₁.tight m₂.tight).hom ▷ h) := by rw [e, Category.assoc]
    _ = _ := by rw [← K.cell_transCore o₁ o₂]; simp; rfl

/-- A square on a core is a square on an equal core. -/
theorem IsSquare.congr {f : a ⟶ b} {g : a' ⟶ b'} {x : a ⟶ a'} {x' : b ⟶ b'} {mx : K.Marked x}
    {mx' : K.Marked x'} {n : f ≫ x' ≅ x ≫ g} {p q : K.Core f g} (hn : K.IsSquare n p) (h : p = q) :
    K.IsSquare n q :=
  h ▸ hn

/-- **The law of a modification.**  Two squares on one core commute with canonical 2-morphisms
of their vertical sides. -/
theorem IsSquare.modification {f : a ⟶ b} {g : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'}
    {mx : K.Marked x} {mx' : K.Marked x'} {my : K.Marked y} {my' : K.Marked y'}
    {n : f ≫ x' ≅ x ≫ g} {n' : f ≫ y' ≅ y ≫ g} {p : K.Core f g} (hn : K.IsSquare n p)
    (hn' : K.IsSquare n' p) (μ : x ⟶ y) (μ' : x' ⟶ y') [hμ : K.IsCanonical μ]
    [hμ' : K.IsCanonical μ'] : f ◁ μ' ≫ n'.hom = n.hom ≫ μ ▷ g := by
  obtain ⟨o, e⟩ := hn
  obtain ⟨o', e'⟩ := hn'
  obtain ⟨u, hμ⟩ := hμ.out
  obtain ⟨u', hμ'⟩ := hμ'.out
  rw [← cancel_mono (my.iso.hom ▷ g)]
  simp only [Category.assoc]
  rw [e', ← Bicategory.whiskerLeft_comp_assoc, hμ', ← comp_whiskerRight, hμ,
    Bicategory.whiskerLeft_comp_assoc, comp_whiskerRight, reassoc_of% e,
    cell_congr K u u' o o']

/-- The 2-isomorphism `e` is the globular square on the core `p`. -/
def IsTwoCell (K : Companions.{t, s} B) {f g : a ⟶ b} (e : f ≅ g) (p : K.Core f g) : Prop :=
  K.IsSquare (ρ_ f ≪≫ e ≪≫ (λ_ g).symm) p

/-- The identity 2-isomorphism is the globular square on the identity core. -/
theorem isTwoCell_refl (f : a ⟶ b) : K.IsTwoCell (Iso.refl f) (K.idCore f) := by
  have h := K.isSquare_idNat f
  rwa [show idNat f = ρ_ f ≪≫ Iso.refl f ≪≫ (λ_ f).symm by ext; simp [idNat]] at h

/-- A square stays one when its sides are changed by canonical isomorphisms. -/
theorem IsSquare.transport {f : a ⟶ b} {g : a' ⟶ b'} {x y : a ⟶ a'} {x' y' : b ⟶ b'}
    [mx : K.Marked x] [mx' : K.Marked x'] [my : K.Marked y] [my' : K.Marked y']
    {n : f ≫ x' ≅ x ≫ g} {p : K.Core f g} (hn : K.IsSquare n p) (μ : x ≅ y) (μ' : x' ≅ y')
    [hμ : K.IsCanonical μ.hom] [hμ' : K.IsCanonical μ'.hom] {n' : f ≫ y' ≅ y ≫ g}
    (h : f ◁ μ'.hom ≫ n'.hom = n.hom ≫ μ.hom ▷ g) : K.IsSquare n' p := by
  obtain ⟨o, e⟩ := hn
  obtain ⟨u, hμ⟩ := hμ.out
  obtain ⟨u', hμ'⟩ := hμ'.out
  have o' : K.IsOver my.tight my'.tight p := u ▸ u' ▸ o
  refine ⟨o', ?_⟩
  rw [← cancel_epi (f ◁ μ'.hom), reassoc_of% h, ← comp_whiskerRight, hμ,
    ← Bicategory.whiskerLeft_comp_assoc, hμ', Bicategory.whiskerLeft_comp_assoc,
    comp_whiskerRight, reassoc_of% e, cell_congr K u u' o o']

/-- Globular squares compose. -/
theorem IsTwoCell.comp {f g h : a ⟶ b} {e : f ≅ g} {e' : g ≅ h} {p : K.Core f g}
    {q : K.Core g h} (hp : K.IsTwoCell e p) (hq : K.IsTwoCell e' q) :
    K.IsTwoCell (e ≪≫ e') (K.transCore p q) := by
  refine (IsSquare.paste hp hq).transport (λ_ (𝟙 a)) (λ_ (𝟙 b)) ?_
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- Globular squares compose horizontally. -/
theorem IsTwoCell.glue {c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {e : f ≅ f'} {e' : g ≅ g'}
    {p : K.Core f f'} {q : K.Core g g'} (hp : K.IsTwoCell e p) (hq : K.IsTwoCell e' q) :
    K.IsTwoCell (whiskerRightIso e g ≪≫ whiskerLeftIso f' e') (K.glueCore p q) := by
  obtain ⟨o₁, e₁⟩ := hp
  obtain ⟨o₂, e₂⟩ := hq
  refine ⟨K.isOver_glueCore o₁ o₂, ?_⟩
  rw [iso_id, iso_id] at e₁ e₂ ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at e₁ e₂ ⊢
  erw [K.cell_glueCore o₁ o₂]
  calc _ = 𝟙 _ ⊗≫ (e.hom ▷ g ≫ f' ◁ e'.hom) ⊗≫ (K.unitIso a).hom ▷ (f' ≫ g') := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ ((ρ_ g).hom ≫ e'.hom ≫ (λ_ g').inv) ⊗≫
        (((ρ_ f).hom ≫ e.hom ≫ (λ_ f').inv) ≫ (K.unitIso a).hom ▷ f') ▷ g' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (((ρ_ g).hom ≫ e'.hom ≫ (λ_ g').inv) ≫ (K.unitIso b).hom ▷ g') ⊗≫
        (K.cell _ _ p o₁).hom ▷ g' ⊗≫ 𝟙 _ := by
      rw [e₁]
      bicategory
    _ = _ := by
      rw [e₂]
      bicategory

/-- **Commuting squares.**  If the core of the square `p` followed by a globular square agrees
with the core of a globular square followed by the square `q`, then the 2-morphisms commute. -/
theorem IsTwoCell.comm {f f' : a ⟶ b} {g g' : a' ⟶ b'} {e : f ≅ f'} {e' : g ≅ g'}
    {φ : K.Tight a a'} {ψ : K.Tight b b'} {p : K.Core f g} {q : K.Core f' g'}
    {c : K.Core f f'} {c' : K.Core g g'} (hc : K.IsTwoCell e c) (hc' : K.IsTwoCell e' c')
    (hp : K.IsOver φ ψ p) (hq : K.IsOver φ ψ q) (h : K.transCore p c' = K.transCore c q) :
    (K.cell φ ψ p hp).hom ≫ K.companion φ ◁ e'.hom =
      e.hom ▷ K.companion ψ ≫ (K.cell φ ψ q hq).hom := by
  have h₁ := (K.isSquare_cell hp).paste hc'
  have h₂ := IsSquare.paste hc (K.isSquare_cell hq)
  rw [← h] at h₂
  have := h₁.modification h₂ ((ρ_ _).hom ≫ (λ_ _).inv) ((ρ_ _).hom ≫ (λ_ _).inv)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    at this
  calc _ = (f ◁ (ρ_ (K.companion ψ)).inv) ≫
      (((α_ f (K.companion ψ) (𝟙 b')).inv ≫ (K.cell φ ψ p hp).hom ▷ 𝟙 b' ≫
        (α_ (K.companion φ) g (𝟙 b')).hom ≫
          K.companion φ ◁ ((ρ_ g).hom ≫ e'.hom ≫ (λ_ g').inv) ≫
            (α_ (K.companion φ) (𝟙 a') g').inv) ≫
        ((ρ_ (K.companion φ)).hom ≫ (λ_ (K.companion φ)).inv) ▷ g') ≫
          (λ_ (K.companion φ)).hom ▷ g' := by bicategory
    _ = _ := by
      rw [← this]
      bicategory

end CategoryTheory.Bicategory.Companions

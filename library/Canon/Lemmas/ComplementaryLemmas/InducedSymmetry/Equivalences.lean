/-
Adjoint equivalences of pseudofunctors are determined by their two transformations and the counit.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.QuasiInverse

/-!
# Adjoint equivalences with the same counit
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.InducedSymmetry

variable {M : Type u} [Bicategory.{w, v} M] {a b c : M}

/-- Whiskering by an equivalence is faithful. -/
theorem whiskerRight_injective {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) {g h : c ⟶ a}
    {η θ : g ⟶ h} (e : η ▷ f = θ ▷ f) : η = θ := by
  obtain ⟨s, ⟨i⟩, ⟨j⟩⟩ := hf
  exact ((Bicategory.Equivalence.mkOfAdjointifyCounit i j).postcompEquivalence
    c).functor.map_injective e

/-- Adjoint equivalences with the same 1-cells and the same counit are equal. -/
theorem equivalence_ext {e e' : Bicategory.Equivalence a b} (h : e.hom = e'.hom)
    (h' : e.inv = e'.inv) (hc : e.counit.hom ≍ e'.counit.hom) : e = e' := by
  obtain ⟨f, g, η, ε, t⟩ := e
  obtain ⟨f', g', η', ε', t'⟩ := e'
  dsimp only at h h' hc
  subst h h'
  obtain rfl : ε = ε' := Iso.ext (eq_of_heq hc)
  have hη : η = η' := by
    have h : η.hom ▷ f ≫ (⊗𝟙.hom ≫ f ◁ ε.hom) = η'.hom ▷ f ≫ (⊗𝟙.hom ≫ f ◁ ε.hom) :=
      congrArg Iso.hom (t.trans t'.symm)
    exact Iso.ext (whiskerRight_injective ⟨g, ⟨η⟩, ⟨ε⟩⟩ ((cancel_mono _).1 h))
  subst hη
  rfl

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ M}

/-- The components of an adjoint equivalence of pseudofunctors are equivalences. -/
theorem isEquivalence_app (e : Bicategory.Equivalence F G) (x : B) :
    Bicategory.IsEquivalence (e.hom.app x) :=
  ⟨e.inv.app x,
    ⟨⟨e.unit.hom.as.app x, e.unit.inv.as.app x, congrArg (·.as.app x) e.unit.hom_inv_id,
      congrArg (·.as.app x) e.unit.inv_hom_id⟩⟩,
    ⟨⟨e.counit.hom.as.app x, e.counit.inv.as.app x, congrArg (·.as.app x) e.counit.hom_inv_id,
      congrArg (·.as.app x) e.counit.inv_hom_id⟩⟩⟩

/-- Transformations with the same components and naturality cells are equal. -/
theorem strongTrans_ext {f f' : F ⟶ G} (h : ∀ x, f.app x = f'.app x)
    (hn : ∀ {x y : B} (k : x ⟶ y), (f.naturality k).hom ≍ (f'.naturality k).hom) : f = f' := by
  obtain ⟨app, nat, _, _, _⟩ := f
  obtain ⟨app', nat', _, _, _⟩ := f'
  obtain rfl : app = app' := funext h
  obtain rfl : @nat = @nat' := by
    funext x y k
    exact Iso.ext (eq_of_heq (hn k))
  rfl

/-- A transformation with a counit into the identity is determined by its components and those of
the counit. -/
theorem eq_of_counit {f : F ⟶ G} (hf : ∀ x, Bicategory.IsEquivalence (f.app x)) {g g' : G ⟶ F}
    (h : ∀ x, g.app x = g'.app x) (ε : g ≫ f ≅ 𝟙 G) (ε' : g' ≫ f ≅ 𝟙 G)
    (hε : ∀ x, ε.hom.as.app x ≍ ε'.hom.as.app x) : g = g' := by
  obtain ⟨app, nat, n₁, n₂, n₃⟩ := g
  obtain ⟨app', nat', n₁', n₂', n₃'⟩ := g'
  obtain rfl : app = app' := funext h
  refine strongTrans_ext h fun {x y} k => heq_of_eq (whiskerRight_injective (hf y) ?_)
  have e := ε.hom.as.naturality k
  rw [eq_of_heq (hε x), eq_of_heq (hε y)] at e
  let E : app x ≫ f.app x ≅ 𝟙 (G.obj x) := ⟨ε'.hom.as.app x, ε'.inv.as.app x,
    congrArg (·.as.app x) ε'.hom_inv_id, congrArg (·.as.app x) ε'.inv_hom_id⟩
  have e₂ : ((α_ _ _ _).inv ≫ (nat k).hom ▷ f.app y ≫ (α_ _ _ _).hom ≫
        app x ◁ (f.naturality k).hom ≫ (α_ _ _ _).inv) ≫ (whiskerRightIso E (G.map k)).hom =
      ((α_ _ _ _).inv ≫ (nat' k).hom ▷ f.app y ≫ (α_ _ _ _).hom ≫
        app x ◁ (f.naturality k).hom ≫ (α_ _ _ _).inv) ≫ (whiskerRightIso E (G.map k)).hom :=
    e.symm.trans (ε'.hom.as.naturality k)
  exact (cancel_mono _).1 ((cancel_epi _).1 ((Iso.cancel_iso_hom_right _ _ _).1 e₂))

/-- Adjoint equivalences of pseudofunctors with the same transformation are equal if their inverses
and counits have the same components. -/
theorem equivalence_ext_app {e e' : Bicategory.Equivalence F G} (h : e.hom = e'.hom)
    (h' : ∀ x, e.inv.app x = e'.inv.app x)
    (hc : ∀ x, e.counit.hom.as.app x ≍ e'.counit.hom.as.app x) : e = e' := by
  have hf := isEquivalence_app e
  obtain ⟨f, g, η, ε, t⟩ := e
  obtain ⟨f', g', η', ε', t'⟩ := e'
  obtain rfl : f = f' := h
  obtain rfl : g = g' := eq_of_counit hf h' ε ε' hc
  exact equivalence_ext rfl rfl (heq_of_eq (by ext x; exact eq_of_heq (hc x)))

end ComplementaryLemmas.InducedSymmetry

import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre

/-!
# Counits along pseudofunctors

For `ε : g ≫ f ⟶ q` composing with `ε` sends `φ : g' ⟶ g` to `φ ▷ f ≫ ε`.  A 2-morphism into an
identity is a counit exactly when this is bijective for all `g'` and `f` has a right adjoint.
Bijectivity goes both ways along a pseudofunctor which is full and faithful on the hom categories
in question, so a pseudofunctor which reflects isomorphisms of 1-morphisms detects counits.

## Main results

* `CobordismGeneral.Values.bijective_whiskerRight_comp_map_iff`: along a pseudofunctor.
* `CobordismGeneral.Values.exists_adjunction_of_map_bijective`: counits are detected.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CobordismGeneral.Values

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a c d x : B}

/-- Composing with a 2-morphism is bijective at isomorphic 1-morphisms when it is at given
ones. -/
theorem bijective_whiskerRight_comp_congr {f f₁ : x ⟶ d} {g g₁ g' g'' : c ⟶ x} {q q₁ : c ⟶ d}
    (e : g' ≅ g'') (i : g ≅ g₁) (j : f ≅ f₁) (k : q ≅ q₁) {ε : g ≫ f ⟶ q} {ε₁ : g₁ ≫ f₁ ⟶ q₁}
    (hε : ε ≫ k.hom = i.hom ▷ f ≫ g₁ ◁ j.hom ≫ ε₁)
    (H : Function.Bijective fun φ : g' ⟶ g => φ ▷ f ≫ ε) :
    Function.Bijective fun φ : g'' ⟶ g₁ => φ ▷ f₁ ≫ ε₁ := by
  have h₁ : ε₁ = g₁ ◁ j.inv ≫ i.inv ▷ f ≫ ε ≫ k.hom := by
    rw [hε, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  have key : (fun φ : g'' ⟶ g₁ => φ ▷ f₁ ≫ ε₁) =
      (((whiskerRightIso e f ≪≫ whiskerLeftIso g'' j).homCongr k) ∘
        (fun φ : g' ⟶ g => φ ▷ f ≫ ε)) ∘ (e.homCongr i).symm := by
    funext φ
    simp [h₁, Iso.homCongr, whisker_exchange_assoc]
  rw [key]
  exact ((Equiv.bijective _).comp H).comp (Equiv.bijective _)

/-- Composing with a 2-morphism is bijective at isomorphic 1-morphisms into its first factor. -/
theorem bijective_whiskerRight_comp_of_iso {f : x ⟶ d} {g g' g'' : c ⟶ x} {q : c ⟶ d}
    (e : g' ≅ g'') {ε : g ≫ f ⟶ q} (H : Function.Bijective fun φ : g' ⟶ g => φ ▷ f ≫ ε) :
    Function.Bijective fun φ : g'' ⟶ g => φ ▷ f ≫ ε :=
  bijective_whiskerRight_comp_congr e (Iso.refl g) (Iso.refl f) (Iso.refl q) (by simp) H

variable {f : x ⟶ d} {g r : d ⟶ x}

/-- Composing with a counit is bijective. -/
theorem bijective_whiskerRight_comp_counit (adj : f ⊣ r) (g' : d ⟶ x) :
    Function.Bijective fun φ : g' ⟶ r => φ ▷ f ≫ adj.counit := by
  let e : (g' ⟶ r) ≃ (g' ⟶ 𝟙 d ≫ r) := (Iso.refl g').homCongr (λ_ r).symm
  have key : (fun φ : g' ⟶ r => φ ▷ f ≫ adj.counit) = adj.homEquiv₂.symm ∘ e := by
    funext φ
    simp [e, Adjunction.homEquiv₂_symm_apply, Iso.homCongr]
  rw [key]
  exact adj.homEquiv₂.symm.bijective.comp e.bijective

end

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {c d x : B} {f : x ⟶ d} {g : c ⟶ x} {q : c ⟶ d}

/-- **Bijective composites along a pseudofunctor.** -/
theorem bijective_whiskerRight_comp_map_iff [(F.mapFunctor c x).Full] [(F.mapFunctor c x).Faithful]
    [(F.mapFunctor c d).Full] [(F.mapFunctor c d).Faithful] (ε : g ≫ f ⟶ q) (g' : c ⟶ x) :
    (Function.Bijective fun φ : F.map g' ⟶ F.map g =>
        φ ▷ F.map f ≫ (F.mapComp g f).inv ≫ F.map₂ ε) ↔
      Function.Bijective fun φ : g' ⟶ g => φ ▷ f ≫ ε := by
  let e₁ : (g' ⟶ g) ≃ (F.map g' ⟶ F.map g) :=
    (Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor c x)).homEquiv (X := g') (Y := g)
  let e₂ : (g' ≫ f ⟶ q) ≃ (F.map g' ≫ F.map f ⟶ F.map q) :=
    ((Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor c d)).homEquiv
    (X := g' ≫ f) (Y := q)).trans ((F.mapComp g' f).homCongr (Iso.refl _))
  have key : (fun φ : F.map g' ⟶ F.map g => φ ▷ F.map f ≫ (F.mapComp g f).inv ≫ F.map₂ ε) ∘ e₁ =
      e₂ ∘ fun φ : g' ⟶ g => φ ▷ f ≫ ε := by
    funext φ
    change F.map₂ φ ▷ F.map f ≫ (F.mapComp g f).inv ≫ F.map₂ ε =
      (F.mapComp g' f).inv ≫ F.map₂ (φ ▷ f ≫ ε) ≫ 𝟙 _
    simp
  exact (Function.Bijective.of_comp_iff _ e₁.bijective).symm.trans
    ((iff_of_eq (congrArg Function.Bijective key)).trans
      (Function.Bijective.of_comp_iff' e₂.bijective _))

variable {g₀ r : d ⟶ x}

/-- **Counits are detected.** When a pseudofunctor reflects isomorphisms of 1-morphisms and
composing with the image of `ε` is bijective, `ε` is a counit, as soon as the 1-morphism it is
composed with has a right adjoint. -/
theorem exists_adjunction_of_map_bijective [(F.mapFunctor d x).ReflectsIsomorphisms]
    {ε : g₀ ≫ f ⟶ 𝟙 d} (adj : f ⊣ r)
    (H : ∀ g' : F.obj d ⟶ F.obj x, Function.Bijective fun φ : g' ⟶ F.map g₀ =>
      φ ▷ F.map f ≫ (F.mapComp g₀ f).inv ≫ F.map₂ ε ≫ (F.mapId d).hom) :
    ∃ adj' : f ⊣ g₀, adj'.counit = ε := by
  obtain ⟨θ, hθ : θ ▷ f ≫ adj.counit = ε⟩ := (bijective_whiskerRight_comp_counit adj g₀).2 ε
  let A := F.mapAdjunction adj
  have hA := bijective_whiskerRight_comp_counit A
  have e : F.map₂ θ ▷ F.map f ≫ A.counit =
      (F.mapComp g₀ f).inv ≫ F.map₂ ε ≫ (F.mapId d).hom := by
    simp [A, ← hθ]
  have h : IsIso (F.map₂ θ) := by
    obtain ⟨χ, hχ⟩ := (H (F.map r)).2 A.counit
    replace hχ : χ ▷ F.map f ≫ (F.mapComp g₀ f).inv ≫ F.map₂ ε ≫ (F.mapId d).hom = A.counit := hχ
    refine ⟨χ, (H (F.map g₀)).1 ?_, (hA (F.map r)).1 ?_⟩
    · simp only [comp_whiskerRight, Category.assoc, id_whiskerRight, Category.id_comp, hχ, e]
    · simp only [comp_whiskerRight, Category.assoc, id_whiskerRight, Category.id_comp, hχ, e]
  have : IsIso ((F.mapFunctor d x).map θ) := h
  have : IsIso θ := isIso_of_reflects_iso θ (F.mapFunctor d x)
  exact ⟨adj.ofIsoRight (asIso θ).symm, hθ⟩

end CobordismGeneral.Values

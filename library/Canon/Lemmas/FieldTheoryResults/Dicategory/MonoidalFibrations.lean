/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MonoidalLift
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# Fibrations of symmetric monoidal categories in a dicategory

Source and target of the cells of a dicategory are fibrations on the underlying categories.  For
symmetric monoidal categories they are then fibrations in the 2-category: for a symmetric monoidal
functor into the cells, monoidal isomorphisms of its source and of its target lift to a monoidal
isomorphism of the functor.

## Main results

* `FieldTheoryResults.Dicategory.Cells.exists_lift₁`: the lift for 1-cells over pairs of 0-cells.
* `FieldTheoryResults.Dicategory.Cells.exists_lift₂`: the lift for 2-cells over pairs of parallel 1-cells.
-/

universe u v

open CategoryTheory

namespace FieldTheoryResults

open ConcreteTwoCategory

/-- Lifts at each object of the values of two symmetric monoidal functors give a lift of invertible
2-morphisms. -/
theorem ConcreteTwoCategory.exists_isTwoIso_lift {E B X : smc.{u, v}.Obj} {s t : E ⟶ B}
    (f : X ⟶ E) {a b : X ⟶ B} {φ : ∀ x, Hom.obj (f ≫ s) x ≅ Hom.obj a x}
    {ψ : ∀ x, Hom.obj (f ≫ t) x ≅ Hom.obj b x} (hφ : IsTwoIso (f ≫ s) a φ)
    (hψ : IsTwoIso (f ≫ t) b ψ)
    (h : ∀ x, ∃ (y : E.carrier) (e : Hom.obj f x ≅ y) (ha : Hom.obj s y = Hom.obj a x)
      (hb : Hom.obj t y = Hom.obj b x), Hom.map s e.hom ≫ eqToHom ha = (φ x).hom ∧
        Hom.map t e.hom ≫ eqToHom hb = (ψ x).hom) :
    ∃ (f' : X ⟶ E) (e : ∀ x, Hom.obj f x ≅ Hom.obj f' x) (ha : f' ≫ s = a) (hb : f' ≫ t = b),
      IsTwoIso f f' e ∧ ∀ x, Hom.map s (e x).hom ≫ eqToHom (Hom.congr_obj ha x) = (φ x).hom ∧
        Hom.map t (e x).hom ≫ eqToHom (Hom.congr_obj hb x) = (ψ x).hom := by
  let := E.str.monoidal; let := E.str.symmetric; let := B.str.monoidal; let := B.str.symmetric
  let := X.str.monoidal; let := X.str.symmetric
  let : s.toFunctor.Braided := s.str
  let : t.toFunctor.Braided := t.str
  let : f.toFunctor.Braided := f.str
  let : a.toFunctor.Braided := a.str
  let : b.toFunctor.Braided := b.str
  obtain ⟨φ', hφ', hφ⟩ := hφ
  obtain ⟨ψ', hψ', hψ⟩ := hψ
  let φ'' : f.toFunctor ⋙ s.toFunctor ≅ a.toFunctor := φ'
  let ψ'' : f.toFunctor ⋙ t.toFunctor ≅ b.toFunctor := ψ'
  have : NatTrans.IsMonoidal φ''.hom := hφ'
  have : NatTrans.IsMonoidal ψ''.hom := hψ'
  obtain ⟨f', i, e, hs, ht, he, hs', ht', ws, wt⟩ :=
    FurtherNotions.exists_braided_lift f.toFunctor φ'' ψ'' fun x => by
      obtain ⟨y, e, ha, hb, h₁, h₂⟩ := h x
      exact ⟨y, e, ha, hb, h₁.trans (congrArg Iso.hom (hφ x)).symm,
        h₂.trans (congrArg Iso.hom (hψ x)).symm⟩
  have hs₀ : (⟨f' ⋙ s.toFunctor, inferInstance⟩ : Σ J : X.carrier ⥤ B.carrier, J.Braided) =
      ⟨a.toFunctor, a.str⟩ := braided_sigma_eq hs hs'
  have ht₀ : (⟨f' ⋙ t.toFunctor, inferInstance⟩ : Σ J : X.carrier ⥤ B.carrier, J.Braided) =
      ⟨b.toFunctor, b.str⟩ := braided_sigma_eq ht ht'
  refine ⟨⟨f', i⟩, e.app, hom_eq_of_sigma hs₀, hom_eq_of_sigma ht₀, ⟨e, he, fun _ => rfl⟩,
    fun x => ⟨?_, ?_⟩⟩
  · rw [← hφ x]
    have := NatTrans.congr_app ws x
    rw [NatTrans.comp_app, eqToHom_app] at this
    exact this
  · rw [← hψ x]
    have := NatTrans.congr_app wt x
    rw [NatTrans.comp_app, eqToHom_app] at this
    exact this

namespace Dicategory.Cells

variable (C : Cells smc.{u, v}) {X : smc.{u, v}.Obj}

/-- **Source and target of the 1-cells are a fibration of symmetric monoidal categories.** -/
theorem exists_lift₁ (f : X ⟶ C.C₁) {a b : X ⟶ C.C₀}
    {φ : ∀ x, Hom.obj (f ≫ C.s₀) x ≅ Hom.obj a x} {ψ : ∀ x, Hom.obj (f ≫ C.t₀) x ≅ Hom.obj b x}
    (hφ : IsTwoIso (f ≫ C.s₀) a φ) (hψ : IsTwoIso (f ≫ C.t₀) b ψ) :
    ∃ (f' : X ⟶ C.C₁) (e : ∀ x, Hom.obj f x ≅ Hom.obj f' x) (ha : f' ≫ C.s₀ = a)
      (hb : f' ≫ C.t₀ = b), IsTwoIso f f' e ∧
        ∀ x, Hom.map C.s₀ (e x).hom ≫ eqToHom (Hom.congr_obj ha x) = (φ x).hom ∧
          Hom.map C.t₀ (e x).hom ≫ eqToHom (Hom.congr_obj hb x) = (ψ x).hom :=
  exists_isTwoIso_lift f hφ hψ fun x => C.fibration₁ _ (φ x) (ψ x)

/-- **Source and target of the 2-cells are a fibration of symmetric monoidal categories** over the
pairs of parallel 1-cells. -/
theorem exists_lift₂ (f : X ⟶ C.C₂) {a b : X ⟶ C.C₁}
    {φ : ∀ x, Hom.obj (f ≫ C.s₁) x ≅ Hom.obj a x} {ψ : ∀ x, Hom.obj (f ≫ C.t₁) x ≅ Hom.obj b x}
    (hφ : IsTwoIso (f ≫ C.s₁) a φ) (hψ : IsTwoIso (f ≫ C.t₁) b ψ)
    (hs : ∀ x, IsEqUpTo (Hom.map C.s₀ (φ x).hom) (Hom.map C.s₀ (ψ x).hom))
    (ht : ∀ x, IsEqUpTo (Hom.map C.t₀ (φ x).hom) (Hom.map C.t₀ (ψ x).hom)) :
    ∃ (f' : X ⟶ C.C₂) (e : ∀ x, Hom.obj f x ≅ Hom.obj f' x) (ha : f' ≫ C.s₁ = a)
      (hb : f' ≫ C.t₁ = b), IsTwoIso f f' e ∧
        ∀ x, Hom.map C.s₁ (e x).hom ≫ eqToHom (Hom.congr_obj ha x) = (φ x).hom ∧
          Hom.map C.t₁ (e x).hom ≫ eqToHom (Hom.congr_obj hb x) = (ψ x).hom :=
  exists_isTwoIso_lift f hφ hψ fun x => C.fibration₂ _ (φ x) (ψ x) (hs x) (ht x)

end Dicategory.Cells

end FieldTheoryResults

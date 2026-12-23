/-
Invertible 2-cells that are identities, in strict bicategories and Gray monoids.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.Bicategory.StrictHomomorphismMaps

/-!
# Identity 2-cells

In a strict bicategory the invertible 2-cells that are identities, up to an equality of their
ends, are closed under pasting. A transport square whose two other sides are identifications of
objects is such a 2-cell.

* `ComplementaryLemmas.IdentityCells.IsId`: the invertible 2-cells that are identities.
* `ComplementaryLemmas.IdentityCells.isTransportSquare_iff`: transport squares in a strict bicategory.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.IdentityCells

variable {M : Type u} [Bicategory.{w, v} M] {a b c d : M} {f g h : a ⟶ b}

/-- The invertible 2-cell is an identity, up to an equality of its ends. -/
def IsId (e : f ≅ g) : Prop := ∃ p, e = eqToIso p

theorem isId_refl (f : a ⟶ b) : IsId (Iso.refl f) := ⟨rfl, rfl⟩

theorem isId_eqToIso (p : f = g) : IsId (eqToIso p) := ⟨p, rfl⟩

theorem IsId.symm {e : f ≅ g} (he : IsId e) : IsId e.symm := by
  obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, rfl⟩

theorem IsId.trans {e : f ≅ g} {e' : g ≅ h} (he : IsId e) (he' : IsId e') : IsId (e ≪≫ e') := by
  obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := he'; exact ⟨rfl, Iso.ext (Category.id_comp _)⟩

/-- If a composite and its second part are identities, so is the first. -/
theorem IsId.of_trans_left {e : f ≅ g} {e' : g ≅ h} (he' : IsId e') (he : IsId (e ≪≫ e')) :
    IsId e := by
  obtain ⟨rfl, rfl⟩ := he'
  have : e ≪≫ eqToIso rfl = e := Iso.ext (Category.comp_id _)
  rwa [this] at he

/-- If a composite and its first part are identities, so is the second. -/
theorem IsId.of_trans_right {e : f ≅ g} {e' : g ≅ h} (he : IsId e) (he' : IsId (e ≪≫ e')) :
    IsId e' := by
  obtain ⟨rfl, rfl⟩ := he
  have : eqToIso rfl ≪≫ e' = e' := Iso.ext (Category.id_comp _)
  rwa [this] at he'

theorem IsId.whiskerLeft (k : c ⟶ a) {e : f ≅ g} (he : IsId e) : IsId (whiskerLeftIso k e) := by
  obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, Iso.ext (Bicategory.whiskerLeft_id _ _)⟩

theorem IsId.whiskerRight {e : f ≅ g} (he : IsId e) (k : b ⟶ c) : IsId (whiskerRightIso e k) := by
  obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, Iso.ext (Bicategory.id_whiskerRight _ _)⟩

theorem IsId.map₂Iso {N : Type u₁} [Bicategory.{w₁, v₁} N] (F : M ⥤ᵖ N) {e : f ≅ g} (he : IsId e) :
    IsId (F.map₂Iso e) := by
  obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, Iso.ext (F.map₂_id _)⟩

theorem IsId.tensorHomIso (S : TensorAssociator M) {e : f ≅ g} {p q : c ⟶ d} {e' : p ≅ q}
    (he : IsId e) (he' : IsId e') : IsId (S.tensorHomIso e e') := by
  obtain ⟨rfl, rfl⟩ := he; obtain ⟨rfl, rfl⟩ := he'
  exact ⟨rfl, Iso.ext (S.tensor.map₂_id _)⟩

variable [Bicategory.Strict M]

theorem isId_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : IsId (α_ f g h) :=
  ⟨_, Bicategory.Strict.associator_eqToIso f g h⟩

theorem isId_leftUnitor (f : a ⟶ b) : IsId (λ_ f) := ⟨_, Bicategory.Strict.leftUnitor_eqToIso f⟩

theorem isId_rightUnitor (f : a ⟶ b) : IsId (ρ_ f) := ⟨_, Bicategory.Strict.rightUnitor_eqToIso f⟩

theorem isId_idNat (f : a ⟶ b) : IsId (idNat f) :=
  (isId_rightUnitor f).trans (isId_leftUnitor f).symm

theorem isId_transportSquare {X X' Y Y' : M} (e : X = X') (e' : Y = Y') (x : X ⟶ Y) :
    IsId (transportSquare e e' x) := by
  subst e e'; exact isId_idNat x

/-- A square on two identifications of objects is a transport square exactly when its 2-cell is an
identity. -/
theorem isTransportSquare_iff {X X' Y Y' : M} {x : X ⟶ Y} {y : X' ⟶ Y'} {c : X ⟶ X'} {c' : Y ⟶ Y'}
    {e : X = X'} {e' : Y = Y'} {ec : c ≅ eqToHom e} {ec' : c' ≅ eqToHom e'}
    {n : x ≫ c' ≅ c ≫ y} (hc : IsId ec) (hc' : IsId ec') :
    IsTransportSquare e e' ec ec' n ↔ IsId n := by
  have key (h : y = transportHom e e' x) : IsId (whiskerLeftIso x ec' ≪≫ transportSquare e e' x ≪≫
      whiskerRightIso ec.symm _ ≪≫ whiskerLeftIso c (eqToIso h.symm)) :=
    (hc'.whiskerLeft x).trans ((isId_transportSquare e e' x).trans
      ((hc.symm.whiskerRight _).trans ((isId_eqToIso h.symm).whiskerLeft c)))
  constructor
  · rintro ⟨h, hn⟩
    exact hn ▸ key h
  · intro hn
    have h : y = transportHom e e' x := by
      obtain ⟨p, -⟩ := hn
      obtain ⟨q, -⟩ := hc
      obtain ⟨q', -⟩ := hc'
      subst q q' e e'
      exact (Bicategory.Strict.id_comp y).symm.trans (p.symm.trans (Bicategory.Strict.comp_id x))
    obtain ⟨_, hn⟩ := hn
    obtain ⟨_, hk⟩ := key h
    exact ⟨h, hn.trans hk.symm⟩

end ComplementaryLemmas.IdentityCells

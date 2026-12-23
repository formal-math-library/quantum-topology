/-
Identifications of equal shifted 1-morphisms.
-/
import Canon.Lemmas.Bicategory.ShiftedTranslated
import Mathlib.CategoryTheory.EqToHom

/-!
# Identifications of equal shifted 1-morphisms

In the bicategory `Shifted B` of shifted 1-morphisms of a graded bicategory `B`, the 2-morphism
that identifies two equal shifted 1-morphisms has, as its underlying 2-morphism of `B`, the
identification of the underlying 1-morphisms.  The 2-morphisms with this property are closed
under composition and translation, and two of them with the same source and target are equal:
this gives the coherence of the translations `x ↦ x{s}`, which compose strictly.
-/

namespace CategoryTheory.Bicategory.Shifted

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : Shifted B}

/-- The underlying 2-morphism of `B` of the identification of two equal shifted 1-morphisms is
the identification of their underlying 1-morphisms. -/
theorem val_eqToHom {x y : a ⟶ b} (h : x = y) :
    (eqToHom h : x ⟶ y).1 = eqToHom (congrArg Hom.hom h) := by
  subst h
  rfl

/-- A 2-morphism between shifted 1-morphisms is an identification when its underlying
2-morphism of `B` is the identification of two equal 1-morphisms of `B`. -/
def IsIdentification {x y : a ⟶ b} (φ : x ⟶ y) : Prop :=
  ∃ h : x.hom = y.hom, φ.1 = eqToHom h

/-- The 2-morphism that identifies two equal shifted 1-morphisms is an identification. -/
theorem isIdentification_eqToHom {x y : a ⟶ b} (h : x = y) : IsIdentification (eqToHom h) :=
  ⟨congrArg Hom.hom h, val_eqToHom h⟩

/-- Identifications are closed under composition. -/
theorem IsIdentification.comp {x y z : a ⟶ b} {φ : x ⟶ y} {ψ : y ⟶ z}
    (hφ : IsIdentification φ) (hψ : IsIdentification ψ) : IsIdentification (φ ≫ ψ) := by
  obtain ⟨h, e⟩ := hφ
  obtain ⟨h', e'⟩ := hψ
  exact ⟨h.trans h', (congrArg₂ (fun (η : x.hom ⟶ y.hom) (θ : y.hom ⟶ z.hom) => η ≫ θ)
    e e').trans (eqToHom_trans h h')⟩

/-- The translate of an identification is an identification. -/
theorem IsIdentification.translate {x y : a ⟶ b} {φ : x ⟶ y} (hφ : IsIdentification φ)
    (s : ℤ) : IsIdentification ((translation a b s).map φ) :=
  hφ

/-- Two identifications with the same source and target are equal. -/
theorem IsIdentification.ext {x y : a ⟶ b} {φ ψ : x ⟶ y} (hφ : IsIdentification φ)
    (hψ : IsIdentification ψ) : φ = ψ := by
  obtain ⟨h, e⟩ := hφ
  obtain ⟨h', e'⟩ := hψ
  exact Subtype.ext (e.trans e'.symm)

/-- A square of 2-morphisms between shifted 1-morphisms whose vertical sides are
identifications commutes when the square of the underlying 2-morphisms of `B` commutes. -/
theorem IsIdentification.comp_eq_comp {x y x' y' : a ⟶ b} {η : x ⟶ y} {η' : x' ⟶ y'}
    {φ : y ⟶ y'} {ψ : x ⟶ x'} (hφ : IsIdentification φ) (hψ : IsIdentification ψ)
    (h : η.1 ≫ eqToHom hφ.1 = eqToHom hψ.1 ≫ η'.1) : η ≫ φ = ψ ≫ η' := by
  obtain ⟨h1, e⟩ := hφ
  obtain ⟨h2, e'⟩ := hψ
  exact Subtype.ext (((congrArg (fun θ : y.hom ⟶ y'.hom => η.1 ≫ θ) e).trans h).trans
    (congrArg (fun θ : x.hom ⟶ x'.hom => θ ≫ η'.1) e').symm)

end CategoryTheory.Bicategory.Shifted

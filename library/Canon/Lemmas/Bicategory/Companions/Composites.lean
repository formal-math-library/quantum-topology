/-
Composites of squares over marked 1-morphisms.
-/
import Canon.Lemmas.Bicategory.Companions.Squares

/-!
# Composites of squares

Squares with a common side compose along it, and a globular square composes with a square on either
side.  A square is determined by its core.

## Main results

* `CategoryTheory.Bicategory.Companions.IsSquare.eq`: uniqueness.
* `CategoryTheory.Bicategory.Companions.IsSquare.glue`, `IsSquare.comp_isTwoCell`,
  `IsTwoCell.comp_isSquare`: the composites.
-/

universe t s w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] {K : Companions.{t, s} B} {a b c a' b' c' : B}

/-- A square is determined by its core. -/
theorem IsSquare.eq {f : a ⟶ b} {g : a' ⟶ b'} {x : a ⟶ a'} {x' : b ⟶ b'} {mx : K.Marked x}
    {mx' : K.Marked x'} {n n' : f ≫ x' ≅ x ≫ g} {p : K.Core f g} (h : K.IsSquare n p)
    (h' : K.IsSquare n' p) : n = n' := by
  obtain ⟨o, e⟩ := h
  obtain ⟨o', e'⟩ := h'
  exact Iso.ext ((cancel_mono (mx.iso.hom ▷ g)).1 (e.trans e'.symm))

/-- Squares with a common side compose along it. -/
theorem IsSquare.glue {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} {x : a ⟶ a'}
    {y : b ⟶ b'} {z : c ⟶ c'} {mx : K.Marked x} {my : K.Marked y} {mz : K.Marked z}
    {n : f ≫ y ≅ x ≫ f'} {n' : g ≫ z ≅ y ≫ g'} {p : K.Core f f'} {q : K.Core g g'}
    (h : K.IsSquare n p) (h' : K.IsSquare n' q) :
    K.IsSquare (α_ f g z ≪≫ whiskerLeftIso f n' ≪≫ (α_ f y g').symm ≪≫ whiskerRightIso n g' ≪≫
      α_ x f' g') (K.glueCore p q) := by
  obtain ⟨o, e⟩ := h
  obtain ⟨o', e'⟩ := h'
  refine ⟨K.isOver_glueCore o o', ?_⟩
  rw [K.cell_glueCore o o']
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ f ◁ n'.hom ⊗≫ (n.hom ≫ mx.iso.hom ▷ f') ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (n'.hom ≫ my.iso.hom ▷ g') ⊗≫
        (K.cell mx.tight my.tight p o).hom ▷ g' ⊗≫ 𝟙 _ := by
      rw [e]
      bicategory
    _ = _ := by
      rw [e']
      bicategory

/-- A square followed by a globular square. -/
theorem IsSquare.comp_isTwoCell {f : a ⟶ b} {g g' : a' ⟶ b'} {x : a ⟶ a'} {x' : b ⟶ b'}
    {mx : K.Marked x} {mx' : K.Marked x'} {n : f ≫ x' ≅ x ≫ g} {e : g ≅ g'} {p : K.Core f g}
    {q : K.Core g g'} (h : K.IsSquare n p) (he : K.IsTwoCell e q) :
    K.IsSquare (n ≪≫ whiskerLeftIso x e) (K.transCore p q) := by
  refine (IsSquare.paste h he).transport (ρ_ x) (ρ_ x') ?_
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- A globular square followed by a square. -/
theorem IsTwoCell.comp_isSquare {f f' : a ⟶ b} {g : a' ⟶ b'} {x : a ⟶ a'} {x' : b ⟶ b'}
    {mx : K.Marked x} {mx' : K.Marked x'} {e : f ≅ f'} {n : f' ≫ x' ≅ x ≫ g} {p : K.Core f f'}
    {q : K.Core f' g} (he : K.IsTwoCell e p) (h : K.IsSquare n q) :
    K.IsSquare (whiskerRightIso e x' ≪≫ n) (K.transCore p q) := by
  refine (IsSquare.paste he h).transport (λ_ x) (λ_ x') ?_
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end CategoryTheory.Bicategory.Companions

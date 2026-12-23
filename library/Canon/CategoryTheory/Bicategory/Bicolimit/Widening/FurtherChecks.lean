import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.Bicategory.Bicolimit.FurtherChecks

open CategoryTheory Bicategory

/-- The source's invertible 2-morphism `σ_f : G f ∘ σ_a → σ_b ∘ F f` of the identity
transformation of a homomorphism `F` (Def. A.6) is the inverse of Mathlib's
`(Pseudofunctor.StrongTrans.id F).naturality f`: from `𝟙 ≫ F f` to `F f ≫ 𝟙` it is the left
unitor of `F f` followed by the inverse right unitor. No strictness is assumed.
See more: Schommer-Pries, thesis, Definition A.6, p. 250 (pdf p. 276).
Catalogue: qt-def-pseudonatural-transformation. -/
theorem strongTrans_id_inv_eq_unitors {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : Pseudofunctor B C) {a b : B} (f : a ⟶ b) :
    ((Pseudofunctor.StrongTrans.id F).naturality f).inv =
      (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv :=
  rfl

/-- Agreement with the source's definition (the identity transformation, with `σ_f` the
identity 2-morphism): for a pseudofunctor `F` into a strict bicategory, Mathlib's identity
strong transformation `Pseudofunctor.StrongTrans.id F` has identity components
`𝟙 (F.obj a)`, and its naturality 2-cell at `f` is the identity 2-morphism `eqToHom` of the
equation `F f ≫ 𝟙 = 𝟙 ≫ F f`. Regime: the source's bicategories are arbitrary; the second
clause needs `[Bicategory.Strict C]`, where the unitors are `eqToIso`; off a strict target the
naturality is the unitor composite of `strongTrans_id_inv_eq_unitors`.
See more: Schommer-Pries, thesis, Definition A.6, p. 250 (pdf p. 276).
Catalogue: qt-def-pseudonatural-transformation. -/
theorem strongTrans_id_eqToHom_of_strict {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] (F : Pseudofunctor B C) {a b : B}
    (f : a ⟶ b) :
    (Pseudofunctor.StrongTrans.id F).app a = 𝟙 (F.obj a) ∧
      ((Pseudofunctor.StrongTrans.id F).naturality f).hom =
        eqToHom ((Bicategory.Strict.comp_id (F.map f)).trans
          (Bicategory.Strict.id_comp (F.map f)).symm) := by
  refine ⟨rfl, ?_⟩
  change (ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm).hom = _
  rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans]

end CategoryTheory.Bicategory.Bicolimit.FurtherChecks

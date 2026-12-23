import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

namespace FurtherChecksAdjointSubcategory

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A family `Γ_a : σ_a ⟶ θ_a` is the family of components of a modification `σ → θ` (Mathlib's
`Pseudofunctor.StrongTrans.Modification`) if and only if, for every 1-morphism `f : a ⟶ b`, the
source's square commutes: `(Γ_b ∗ id_{Ff}) ∘ σ_f = θ_f ∘ (id_{Gf} ∗ Γ_a)`, written here in
diagrammatic order as `σ_f ≫ (F f ◁ Γ_b) = (Γ_a ▷ G f) ≫ θ_f`.
The source's homomorphisms `(F, φ), (G, ψ)` are Mathlib's `Pseudofunctor`;
its transformations (Definition A.6, invertible `σ_f`: strong transformations, Remark A.7) are
Mathlib's `StrongTrans`; the source's `σ_f : Gf ∘ σ_a ⇒ σ_b ∘ Ff` is read as
`(σ.naturality f).inv`, since Mathlib's `σ.naturality f : F f ≫ σ_b ≅ σ_a ≫ G f` points the
other way; Mathlib's field states the square with the `hom` sides. Any universes. Not claimed:
the source's pointed modifications (`Γ_{p_A}` the identity), which Mathlib does not single out.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, Definition A.8, pp. 251–252.
Catalogue: qt-def-modification-between-pseudonatural-transformations. -/
theorem modification_iff_source {F G : Pseudofunctor B C} {σ θ : F ⟶ G}
    (Γ : ∀ a, σ.app a ⟶ θ.app a) :
    (∃ M : Pseudofunctor.StrongTrans.Modification σ θ, M.app = Γ) ↔
      ∀ {a b} (f : a ⟶ b),
        (σ.naturality f).inv ≫ F.map f ◁ Γ b = Γ a ▷ G.map f ≫ (θ.naturality f).inv := by
  constructor
  · rintro ⟨M, rfl⟩ a b f
    exact (Iso.inv_comp_eq _).2
      (((Iso.eq_comp_inv _).2 (M.naturality f)).trans (Category.assoc _ _ _))
  · intro h
    exact ⟨{ app := Γ
             naturality := fun f => (Iso.eq_comp_inv _).1
               (((Iso.inv_comp_eq _).1 (h f)).trans (Category.assoc _ _ _).symm) }, rfl⟩

/-- The identity family `a ↦ 𝟙 (σ_a)` of a strong transformation `σ : F → G` is the family of
components of a modification `σ → σ`: the source's square holds for it, and
`modification_iff_source` turns the square into Mathlib's structure.
See more: Schommer-Pries, The classification of two-dimensional extended topological field
theories, Definition A.8, pp. 251–252.
Catalogue: qt-def-modification-between-pseudonatural-transformations. -/
theorem id_family_is_modification {F G : Pseudofunctor B C} (σ : F ⟶ G) :
    ∃ M : Pseudofunctor.StrongTrans.Modification σ σ, M.app = fun a => 𝟙 (σ.app a) :=
  (modification_iff_source (fun a => 𝟙 (σ.app a))).2 fun f => by
    rw [Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.comp_id,
      Category.id_comp]

end FurtherChecksAdjointSubcategory

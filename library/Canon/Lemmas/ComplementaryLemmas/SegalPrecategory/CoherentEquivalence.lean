import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Canon.Lemmas.HigherFusion.Pants.HomotopyFunctors

/-!
# Coherent equivalences and homotopy categories

* `isEquivalence_hoFunctor_map`: a map of simplicial sets that is an equivalence up to homotopies
  along the coherent isomorphism induces an equivalence of homotopy categories.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet

namespace ComplementaryLemmas.SegalPrecategory

/-- The ends of a homotopy along the coherent isomorphism are isomorphic functors of homotopy
categories. -/
theorem nonempty_iso_of_coherentHomotopy {E F : SSet.{u}} (α : E ⟶ (ihom coherentIso.{u}).obj F)
    {k₀ k₁ : E ⟶ F} (h₀ : α ≫ evalAt F coherentIso.x₀ = k₀)
    (h₁ : α ≫ evalAt F coherentIso.x₁ = k₁) :
    Nonempty ((hoFunctor.map k₀).toFunctor ≅ (hoFunctor.map k₁).toFunctor) := by
  have key : ∀ v : coherentIso.{u} _⦋0⦌, lift (SSet.const v) (𝟙 E) ≫
      (coherentIso.{u} ◁ α ≫ (ihom.ev coherentIso.{u}).app F) = α ≫ evalAt F v := by
    intro v
    rw [evalAt, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
  exact HigherFusion.Pants.nonempty_iso_of_edge _ ((key _).trans h₀) ((key _).trans h₁)
    coherentIso.hom
    (coherentIso.invStructOfEqMapHom (g := 𝟙 coherentIso.{u}) (f := coherentIso.hom) rfl)

/-- A coherent equivalence of simplicial sets induces an equivalence of homotopy categories. -/
theorem isEquivalence_hoFunctor_map {E F : SSet.{u}} {f : E ⟶ F} (hf : IsCoherentEquivalence f) :
    (hoFunctor.map f).toFunctor.IsEquivalence := by
  obtain ⟨g, α, β, h₀, h₁, h₂, h₃⟩ := hf
  obtain ⟨η⟩ := nonempty_iso_of_coherentHomotopy α h₀ h₁
  obtain ⟨ε⟩ := nonempty_iso_of_coherentHomotopy β h₂ h₃
  rw [hoFunctor.map_id, hoFunctor.map_comp] at η
  rw [hoFunctor.map_id, hoFunctor.map_comp] at ε
  exact CategoryTheory.Functor.IsEquivalence.mk' (hoFunctor.map g).toFunctor η ε

end ComplementaryLemmas.SegalPrecategory

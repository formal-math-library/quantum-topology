/-
The saturated cluster modular groupoid is a groupoid that maps onto the cluster modular groupoid.
-/
import Canon.Lemmas.Checks.FockGoncharov.ModularSurjection

/-!
# The saturated cluster modular groupoid

Mutations and feed isomorphisms are invertible modulo the relations of the saturated cluster modular
groupoid, so it is a groupoid; and as its relations hold between the maps of the feed tori, it maps
onto the cluster modular groupoid.

## Main results

* `Checks.FeedTori.isIso_hom`: every morphism is invertible.
* `Checks.FeedTori.existsUnique_functor_modular`: the saturated groupoid maps onto the feed cluster
  transformations modulo the trivial ones.
-/

open CategoryTheory Cluster ClusterAlgebra

namespace Checks.FeedTori

universe u v

/-- **The saturated cluster modular groupoid is a groupoid**: every feed cluster transformation is
invertible modulo the relations. -/
theorem isIso_hom {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) : IsIso φ := by
  have h {x y : SaturatedModularGroupoid.{u}} (φ : x ⟶ y) : ∃ ψ : y ⟶ x, φ ≫ ψ = 𝟙 x := by
    obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor SaturatedRel.{u}).map_surjective φ
    obtain ⟨v, hv⟩ := exists_map_comp_eq_id c
    exact ⟨_, hv⟩
  obtain ⟨ψ, hψ⟩ := h φ
  obtain ⟨χ, hχ⟩ := h ψ
  have e : χ = φ := by
    rw [← Category.id_comp χ, ← hψ, Category.assoc, hχ, Category.comp_id]
  exact ⟨ψ, hψ, e ▸ hχ⟩

/-- **The saturated cluster modular groupoid maps onto the cluster modular groupoid**, whose
morphisms are the feed cluster transformations up to those that give the identity of the feed
`X`-torus and of the feed `A`-torus: exactly one functor carries the class of every transformation
to its class, and this functor is full. -/
theorem existsUnique_functor_modular (P : Type v) [CoefficientSemifield P] :
    ∃ F : SaturatedModularGroupoid.{u} ⥤ CategoryTheory.Quotient (trivialRel.{u} P), F.Full ∧
      ∀ G : SaturatedModularGroupoid.{u} ⥤ CategoryTheory.Quotient (trivialRel.{u} P),
        CategoryTheory.Quotient.functor SaturatedRel.{u} ⋙ G =
          CategoryTheory.Quotient.functor (trivialRel.{u} P) ↔ G = F := by
  have h := CategoryTheory.Quotient.lift_spec SaturatedRel.{u}
    (CategoryTheory.Quotient.functor (trivialRel.{u} P)) fun _ _ _ _ h =>
      CategoryTheory.Quotient.sound _ ⟨ConcreteCategory.hom_ext _ _ (map_eq_of_saturatedRel h).1,
        ConcreteCategory.hom_ext _ _ (map_eq_of_saturatedRel h).2⟩
  refine ⟨toModular P, ⟨fun φ => ?_⟩, fun G => ⟨fun hG => ?_, fun hG => hG ▸ h⟩⟩
  · obtain ⟨c, hc⟩ := (CategoryTheory.Quotient.functor (trivialRel.{u} P)).map_surjective φ
    exact ⟨(CategoryTheory.Quotient.functor SaturatedRel.{u}).map c, hc⟩
  · exact CategoryTheory.Quotient.lift_unique' _ _ _ (hG.trans h.symm)

end Checks.FeedTori

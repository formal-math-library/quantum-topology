import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer

/-!
# All adjoints along a local equivalence

A pseudofunctor that is surjective on objects and an equivalence on every category of morphisms
transports the condition that every 1-morphism has both adjoints, in both directions.

## Main results

* `CobordismLurie.RecursiveAdjoints.forall_adjoints_iff_of_localEquivalence`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CobordismLurie.RecursiveAdjoints

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : Pseudofunctor B C)

/-- Every 1-morphism has both adjoints on one side of a surjective local equivalence exactly
when this holds on the other. -/
theorem forall_adjoints_iff_of_localEquivalence (hF : ∀ a b : B, (F.mapFunctor a b).IsEquivalence)
    (hobj : Function.Surjective F.obj) :
    (∀ (a b : B) (f : a ⟶ b),
        (∃ g : b ⟶ a, Nonempty (g ⊣ f)) ∧ ∃ g : b ⟶ a, Nonempty (f ⊣ g)) ↔
      ∀ (a b : C) (f : a ⟶ b),
        (∃ g : b ⟶ a, Nonempty (g ⊣ f)) ∧ ∃ g : b ⟶ a, Nonempty (f ⊣ g) := by
  have : ∀ a b : B, (F.mapFunctor a b).Full := fun a b => (hF a b).full
  have : ∀ a b : B, (F.mapFunctor a b).Faithful := fun a b => (hF a b).faithful
  have : ∀ a b : B, (F.mapFunctor a b).EssSurj := fun a b => (hF a b).essSurj
  refine ⟨fun h a b f => ?_, fun h a b f =>
    ⟨(HomotopyBicategory.exists_leftAdjoint_map_iff F).1 (h _ _ (F.map f)).1,
      (HomotopyBicategory.exists_rightAdjoint_map_iff F).1 (h _ _ (F.map f)).2⟩⟩
  obtain ⟨a, rfl⟩ := hobj a
  obtain ⟨b, rfl⟩ := hobj b
  let f₀ : a ⟶ b := (F.mapFunctor a b).objPreimage f
  let e : F.map f₀ ≅ f := (F.mapFunctor a b).objObjPreimageIso f
  obtain ⟨g, ⟨hg⟩⟩ := (HomotopyBicategory.exists_leftAdjoint_map_iff F).2 (h a b f₀).1
  obtain ⟨g', ⟨hg'⟩⟩ := (HomotopyBicategory.exists_rightAdjoint_map_iff F).2 (h a b f₀).2
  exact ⟨⟨g, HomotopyBicategory.nonempty_adjunction_congr (Iso.refl _) e ⟨hg⟩⟩,
    ⟨g', HomotopyBicategory.nonempty_adjunction_congr e (Iso.refl _) ⟨hg'⟩⟩⟩

end CobordismLurie.RecursiveAdjoints

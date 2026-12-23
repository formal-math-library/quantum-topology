/-
Parts that hold every connected set meeting them.
-/
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Parts that hold every connected set meeting them

Such a part of a set is injective in it on fundamental groups, and in the space if the set is.

## Main results

* `Manifold3.isPi1Injective_of_saturated`
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace Manifold3

variable {X : Type} [TopologicalSpace X]

/-- The path in a part that holds every connected set of the larger set meeting it. -/
theorem exists_path_of_saturated {A B : Set X} (hAB : A ⊆ B)
    (hsat : ∀ S, IsPreconnected S → S ⊆ B → (S ∩ A).Nonempty → S ⊆ A) {a b : ↥A}
    (γ : Path (Set.inclusion hAB a) (Set.inclusion hAB b)) :
    ∃ δ : Path a b, δ.map (continuous_inclusion hAB) = γ := by
  have hmem : ∀ t, (γ t : X) ∈ A := fun t =>
    hsat _ (isPreconnected_range (continuous_subtype_val.comp γ.continuous))
      (range_subset_iff.2 fun s => (γ s).2) ⟨a, ⟨0, by simp⟩, a.2⟩ ⟨t, rfl⟩
  exact ⟨{ toFun := fun t => ⟨γ t, hmem t⟩
           continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
           source' := Subtype.ext (congrArg Subtype.val γ.source :)
           target' := Subtype.ext (congrArg Subtype.val γ.target :) }, rfl⟩

/-- A part that holds every connected set of the larger set meeting it is injective in it. -/
theorem injective_inclusion_of_saturated {A B : Set X} (hAB : A ⊆ B)
    (hsat : ∀ S, IsPreconnected S → S ⊆ B → (S ∩ A).Nonempty → S ⊆ A) (a : ↥A) :
    Function.Injective
      (FundamentalGroup.map ⟨Set.inclusion hAB, continuous_inclusion hAB⟩ a) := by
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq] at hq
  obtain ⟨G⟩ := hq
  have hmem : ∀ p, (G p : X) ∈ A := fun p =>
    hsat _ (isPreconnected_range (continuous_subtype_val.comp G.continuous))
      (range_subset_iff.2 fun s => (G s).2) ⟨a, ⟨(0, 0), by simp⟩, a.2⟩ ⟨p, rfl⟩
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  exact ⟨{ toFun := fun p => ⟨G p, hmem p⟩
           continuous_toFun := (continuous_subtype_val.comp G.continuous).subtype_mk _
           map_zero_left := fun t => Subtype.ext (congrArg Subtype.val (G.map_zero_left t) :)
           map_one_left := fun t => Subtype.ext (congrArg Subtype.val (G.map_one_left t) :)
           prop' := fun s t ht => Subtype.ext (congrArg Subtype.val (G.prop' s t ht) :) }⟩

/-- Such a part of an injective set is injective. -/
theorem isPi1Injective_of_saturated {A B : Set X} (hB : IsPi1Injective B) (hAB : A ⊆ B)
    (hsat : ∀ S, IsPreconnected S → S ⊆ B → (S ∩ A).Nonempty → S ⊆ A) : IsPi1Injective A :=
  fun a => by
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro q hq
  refine (Canon.fundamentalGroup_map_injective_iff _ _).1
    (injective_inclusion_of_saturated hAB hsat a) q ?_
  refine (Canon.fundamentalGroup_map_injective_iff _ _).1 (hB _) _ ?_
  rw [← Path.Homotopic.Quotient.map_comp]
  exact hq

end Manifold3

end

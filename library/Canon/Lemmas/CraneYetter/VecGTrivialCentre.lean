/-
Trivially braided graded vector spaces are pre-modular and not modular.
-/
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.TensorCat.Centralizer

/-!
# Degeneracy of trivially braided graded vector spaces

For a finite abelian group with more than one element the graded vector spaces with the trivial
braiding and twist form a pre-modular category in which every object is transparent, so the
category is not modular and has a transparent simple object that is not the unit.

* `TensorCat.VecG.not_isModular_twist_one`, `TensorCat.VecG.exists_simple_mugerCenter_one`: the
  two forms of degeneracy.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

namespace TensorCat.VecG

variable (k : Type u) [Field k] (G : Type v) [CommGroup G] [Finite G] [Nontrivial G]

/-- The category is not modular. -/
theorem not_isModular_twist_one :
    ¬ IsModular k (twist (1 : mulAbelianCocycles₃ G kˣ)) := by
  rw [isModular_twist_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g fun _ => one_mul 1)

omit [Finite G] in
/-- It has a transparent simple object that is not isomorphic to the unit. -/
theorem exists_simple_mugerCenter_one :
    ∃ X : VecG k (toCocycle (1 : mulAbelianCocycles₃ G kˣ)), Simple X ∧
      mugerCenter _ X ∧ IsEmpty (X ≅ 𝟙_ _) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨single k _ g, inferInstance, (mugerCenter_iff _).2 fun _ _ => one_mul 1,
    ⟨fun e => hg (single_iso_iff.1 ⟨e⟩)⟩⟩

end TensorCat.VecG

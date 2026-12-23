import Canon.Lemmas.EtaleDuality.Engine.Embedding
import Canon.Lemmas.EtaleDuality.Engine.SeparablyClosed

/-!
# Étale sheaves of vector spaces and geometric points

Let `κ` be a finite field. A property of étale sheaves of `κ`-modules that is stable under retracts
and coproducts holds for all injective sheaves if it holds for the direct image of one nonzero sheaf
from each geometric point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace EtaleDuality

variable {κ : Type u} [Field κ] [Finite κ] {X : Scheme.{u}} [IsNoetherian X]

/-- A property of étale sheaves of vector spaces that is stable under retracts and coproducts holds
for all injective sheaves, if it holds for the direct image of one nonzero sheaf from each geometric
point. -/
theorem prop_of_injective_of_exists {P : ObjectProperty (EtaleSheaf κ X)}
    [P.IsStableUnderRetracts]
    (hP : ∀ {α : Type u} (I : α → EtaleSheaf κ X), (∀ a, Injective (I a)) → (∀ a, P (I a)) →
      P (∐ I))
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
      ∃ M : EtaleSheaf κ (Spec (.of Ω)), ¬ IsZero M ∧ P ((EtaleSheaf.push κ x).obj M))
    (J : EtaleSheaf κ X) [Injective J] : P J := by
  refine prop_of_injective hP (fun x G _ ↦ ?_) J
  obtain ⟨M, hM, hMP⟩ := h x
  obtain ⟨J, ⟨r⟩⟩ := exists_retract_sigma_of_isSepClosed hM G
  exact P.prop_of_retract ((r.map (EtaleSheaf.push κ x)).trans
    (.ofIso (PreservesCoproduct.iso (EtaleSheaf.push κ x) _)))
      (hP _ (fun _ ↦ inferInstance) fun _ ↦ hMP)

end EtaleDuality

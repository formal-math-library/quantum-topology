/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.MonoidalEquivalence.Intertwiners

/-!
# Monoidal equivalence of compact quantum groups in terms of irreducible corepresentations

Bichon, De Rijdt and Vaes define monoidal equivalence by a bijection of the classes of irreducible
corepresentations with linear isomorphisms of the spaces of intertwiners. Representatives of the
classes exist, and the notion does not depend on them.

## Main results

* `Checks.MonoidalEquivalence.isMonoidallyEquivalent_iff_exists`
-/

universe u

namespace Checks.MonoidalEquivalence

open CompactMatrixQuantumGroup

/-- **Monoidal equivalence by irreducible corepresentations.** Two compact matrix quantum groups are
monoidally equivalent if and only if, for some representatives of the classes of their irreducible
corepresentations, a bijection of the classes and isomorphisms of the spaces of intertwiners respect
the trivial class, identities, tensor products, adjoints and composites. -/
theorem isMonoidallyEquivalent_iff_exists {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n}
    {H : CompactMatrixQuantumGroup.{u} m} :
    IsMonoidallyEquivalent G H ↔ ∃ (I J : Type u) (X : I → UnitaryCorep G) (Y : J → UnitaryCorep H)
      (ε : I) (ε' : J), IsRepresentatives X ε ∧ IsRepresentatives Y ε' ∧
        Nonempty (IntertwinerEquiv X Y ε ε') := by
  constructor
  · intro h
    obtain ⟨I, X, ε, hX⟩ := exists_isRepresentatives G
    obtain ⟨J, Y, ε', hY⟩ := exists_isRepresentatives H
    exact ⟨I, J, X, Y, ε, ε', hX, hY, (isMonoidallyEquivalent_iff hX hY).1 h⟩
  · rintro ⟨I, J, X, Y, ε, ε', hX, hY, h⟩
    exact (isMonoidallyEquivalent_iff hX hY).2 h

end Checks.MonoidalEquivalence

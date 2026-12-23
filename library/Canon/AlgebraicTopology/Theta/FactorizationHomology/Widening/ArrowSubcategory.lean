import Canon.AlgebraicTopology.Theta.FactorizationHomology

namespace ArrowSubcategoryWidening

open CategoryTheory

/-- The class of morphisms of the poset `Bool` holding the one arrow `false ⟶ true` and no other
(in particular no identity).

Catalogue: qt-def-closed-creation-arrows-and-embedding-arrows. -/
def falseToTrue : MorphismProperty Bool := fun X Y _ => X = false ∧ Y = true

/-- `Ar^W(Bool)` at `W = falseToTrue` holds the arrow `false ⟶ true`.
See more: Ayala–Francis, The cobordism hypothesis, §3.1, p. 17, prose (before Definition 3.1).
Catalogue: qt-def-closed-creation-arrows-and-embedding-arrows. -/
theorem arrowSubcategory_falseToTrue_mem :
    ∃ A : falseToTrue.ArrowSubcategory, A.obj = Arrow.mk (homOfLE (show false ≤ true by decide)) :=
  ⟨⟨Arrow.mk (homOfLE (show false ≤ true by decide)), rfl, rfl⟩, rfl⟩

/-- `Ar^W(Bool)` at `W = falseToTrue` does not hold the identity of `true`: it is a proper full
subcategory of `Ar(Bool)` that misses the identity arrow of `true`.
See more: Ayala–Francis, The cobordism hypothesis, §3.1, p. 17, prose (before Definition 3.1).
Catalogue: qt-def-closed-creation-arrows-and-embedding-arrows. -/
theorem arrowSubcategory_falseToTrue_not_mem_id :
    ¬ ∃ A : falseToTrue.ArrowSubcategory, A.obj = Arrow.mk (𝟙 true) := by
  rintro ⟨⟨A, hA⟩, rfl⟩
  exact Bool.noConfusion hA.1

/-- The assumption that the declaration drops, negated at the same instance: `falseToTrue` does not
contain the identities, while the closed-creation and the open-embedding morphisms, forming
∞-subcategories (Definition 2.7), do.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.7, p. 9.
Catalogue: qt-def-closed-creation-arrows-and-embedding-arrows. -/
theorem falseToTrue_not_containsIdentities : ¬ falseToTrue.ContainsIdentities :=
  fun h => Bool.noConfusion (h.id_mem true).1

/-- For contrast, an instance inside the assumption named above, not the printed case: the
isomorphisms of `Bool` contain the identities, and their arrow subcategory holds `𝟙 true`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.7, p. 9.
Catalogue: qt-def-closed-creation-arrows-and-embedding-arrows. -/
theorem isomorphisms_containsIdentities_mem_id :
    (MorphismProperty.isomorphisms Bool).ContainsIdentities ∧
      ∃ A : (MorphismProperty.isomorphisms Bool).ArrowSubcategory, A.obj = Arrow.mk (𝟙 true) :=
  ⟨inferInstance, ⟨Arrow.mk (𝟙 true), inferInstanceAs (IsIso (𝟙 true))⟩, rfl⟩

end ArrowSubcategoryWidening

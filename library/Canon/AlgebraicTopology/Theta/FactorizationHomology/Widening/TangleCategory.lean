import Canon.AlgebraicTopology.Theta.FactorizationHomology

namespace TangleCategoryWidening

open CategoryTheory

/-- The class of morphisms of the poset `Bool` holding the one arrow `false ⟶ true` and no other
(in particular no identity).

Catalogue: qt-def-tangle-category. -/
def falseToTrue : MorphismProperty Bool := fun X Y _ => X = false ∧ Y = true

/-- The object `false ⟶ true = true` of the tangle category at `W₁ = falseToTrue`, `W₂ = ⊤`,
`R = false`: first leg `false ⟶ true`, second leg `𝟙 true`.

Catalogue: qt-def-tangle-category. -/
def leThenId : FramedTangleCategory falseToTrue ⊤ false :=
  ⟨Arrow.mk (Under.homMk (𝟙 true) (Subsingleton.elim _ _) :
      Under.mk (homOfLE (show false ≤ true by decide)) ⟶
        Under.mk (homOfLE (show false ≤ true by decide))),
    ⟨rfl, rfl⟩, MorphismProperty.top_apply _⟩

/-- The tangle category at `W₁ = falseToTrue`, `W₂ = ⊤`, `R = false` holds an object with middle
term `W = true`, and every object has middle term `true`: the first leg must be `false ⟶ true`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.1, p. 17.
Catalogue: qt-def-tangle-category. -/
theorem tangleCategory_falseToTrue :
    (∃ T : FramedTangleCategory falseToTrue ⊤ false,
      T.obj.left.right = true ∧ T.obj.right.right = true) ∧
    ∀ T : FramedTangleCategory falseToTrue ⊤ false, T.obj.left.right = true :=
  ⟨⟨leThenId, rfl, rfl⟩, fun T => T.property.1.2⟩

/-- The assumption that the declaration drops, negated at the same instance: `W₁ = falseToTrue` does
not contain the identities, while the closed-creation morphisms, an ∞-subcategory of `Bun`
(Definition 2.7), do.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.7, p. 9.
Catalogue: qt-def-tangle-category. -/
theorem falseToTrue_not_containsIdentities : ¬ falseToTrue.ContainsIdentities :=
  fun h => Bool.noConfusion (h.id_mem true).1

/-- A case in the printed assumption (not proved here), not the printed case: with `W₁` the isomorphisms
of `Bool` (which contain the identities) the tangle category at `W₂ = ⊤`, `R = false` holds
`false = false ≤ true`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.1, p. 17.
Catalogue: qt-def-tangle-category. -/
theorem isomorphisms_tangleCategory :
    (MorphismProperty.isomorphisms Bool).ContainsIdentities ∧
      ∃ T : FramedTangleCategory (MorphismProperty.isomorphisms Bool) ⊤ false,
        T.obj.left.right = false ∧ T.obj.right.right = true :=
  ⟨inferInstance, ⟨Arrow.mk (Under.homMk (homOfLE (show false ≤ true by decide))
      (Subsingleton.elim _ _) :
        Under.mk (𝟙 false) ⟶ Under.mk (homOfLE (show false ≤ true by decide))),
    show IsIso (𝟙 false) from inferInstance, MorphismProperty.top_apply _⟩, rfl, rfl⟩

end TangleCategoryWidening

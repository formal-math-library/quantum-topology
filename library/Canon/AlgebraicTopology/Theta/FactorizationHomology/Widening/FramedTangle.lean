import Canon.AlgebraicTopology.Theta.FactorizationHomology

namespace FramedTangleWidening

open CategoryTheory

/-- The class of morphisms of the poset `Bool` holding the one arrow `false ⟶ true` and no other
(in particular no identity).

Catalogue: qt-def-framed-tangle. -/
def falseToTrue : MorphismProperty Bool := fun X Y _ => X = false ∧ Y = true

/-- The framed tangle `false = false ⟶ true` in `D = true`: first leg `𝟙 false` (an
isomorphism), second leg `false ⟶ true` (in `falseToTrue`).

Catalogue: qt-def-framed-tangle. -/
def idThenLe : FramedTangle (MorphismProperty.isomorphisms Bool) falseToTrue false true :=
  ⟨⟨Arrow.mk (Under.homMk (homOfLE (show false ≤ true by decide)) (Subsingleton.elim _ _) :
      Under.mk (𝟙 false) ⟶ Under.mk (homOfLE (show false ≤ true by decide))),
    show IsIso (𝟙 false) from inferInstance, ⟨rfl, rfl⟩⟩, rfl⟩

/-- There is a framed tangle in `D = true` at `W₁` = isomorphisms, `W₂ = falseToTrue`,
`R = false`, and none in `D = false`: its second leg would be an arrow `N ⟶ false` of
`falseToTrue`, whose target is `true`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 3.2, p. 18.
Catalogue: qt-def-framed-tangle. -/
theorem framedTangle_falseToTrue :
    Nonempty (FramedTangle (MorphismProperty.isomorphisms Bool) falseToTrue false true) ∧
      IsEmpty (FramedTangle (MorphismProperty.isomorphisms Bool) falseToTrue false false) :=
  ⟨⟨idThenLe⟩, ⟨fun T => by
    have h : T.1.obj.right.right = true := T.1.property.2.2
    rw [show T.1.obj.right.right = false from T.2] at h
    exact Bool.noConfusion h⟩⟩

/-- The assumption that the declaration drops, negated at the same instance: `W₂ = falseToTrue` does
not contain the identities, while the open embeddings, an ∞-subcategory of `Bun`
(Definition 2.7), do.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.7, p. 9.
Catalogue: qt-def-framed-tangle. -/
theorem falseToTrue_not_containsIdentities : ¬ falseToTrue.ContainsIdentities :=
  fun h => Bool.noConfusion (h.id_mem true).1

/-- For contrast, inside the assumption but not the printed case: with `W₂ = ⊤` (which contains
the identities) there is a framed tangle in `D = false`, the identity tangle
`false = false = false`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 3.2, p. 18.
Catalogue: qt-def-framed-tangle. -/
theorem top_framedTangle_false :
    (⊤ : MorphismProperty Bool).ContainsIdentities ∧
      Nonempty (FramedTangle (MorphismProperty.isomorphisms Bool) ⊤ false false) :=
  ⟨inferInstance, ⟨⟨⟨Arrow.mk (𝟙 (Under.mk (𝟙 false))),
    show IsIso (𝟙 false) from inferInstance, MorphismProperty.top_apply _⟩, rfl⟩⟩⟩

end FramedTangleWidening

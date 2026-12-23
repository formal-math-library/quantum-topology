import Mathlib.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.SuccPred

universe u

open CategoryTheory

namespace HomotopicalAlgebra

namespace ReedyStructure

variable {P : Type u} [PartialOrder P] {W₁ W₂ : MorphismProperty P}
  [MorphismProperty.IsMultiplicative W₁] [MorphismProperty.IsMultiplicative W₂]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- A Reedy structure on a partial order regarded as a (thin) category: a degree function such
that `W₁`-maps between distinct objects lower and `W₂`-maps between distinct objects raise the
degree, every map `x ⟶ y` passing through some `z` by a `W₁`-map followed by a `W₂`-map, and
that `z` being unique (in a thin category the maps are then unique too).
See more: Dugger, A primer on homotopy colimits, §14.15, unnumbered.
Catalogue: ht-con-upward-directed-reedy-structure-on-ipn-by-cardinality-and-it. -/
def ofPartialOrder (deg : P → α)
    (lt₁ : ∀ {x y : P} (f : x ⟶ y), W₁ f → x ≠ y → deg y < deg x)
    (lt₂ : ∀ {x y : P} (f : x ⟶ y), W₂ f → x ≠ y → deg x < deg y)
    (fac : ∀ {x y : P} (_ : x ⟶ y), ∃ (z : P) (i : x ⟶ z) (p : z ⟶ y), W₁ i ∧ W₂ p)
    (uniq : ∀ {x y z z' : P} (i : x ⟶ z) (p : z ⟶ y) (i' : x ⟶ z') (p' : z' ⟶ y),
      W₁ i → W₂ p → W₁ i' → W₂ p' → z = z') :
    ReedyStructure W₁ W₂ α where
  deg := deg
  lt₁ {x y} f hf hf' := lt₁ f hf fun h ↦ hf' (by subst h; rw [Subsingleton.elim f (𝟙 x)]; exact ⟨x⟩)
  lt₂ {x y} f hf hf' := lt₂ f hf fun h ↦ hf' (by subst h; rw [Subsingleton.elim f (𝟙 x)]; exact ⟨x⟩)
  nonempty_unique f := by
    obtain ⟨z, i, p, hi, hp⟩ := fac f
    refine ⟨{ default := ⟨z, i, p, Subsingleton.elim _ _, hi, hp⟩, uniq := ?_ }⟩
    rintro ⟨z', i', p', _, hi', hp'⟩
    obtain rfl := uniq i' p' i p hi' hp' hi hp
    obtain rfl := Subsingleton.elim i i'
    obtain rfl := Subsingleton.elim p p'
    rfl

end ReedyStructure

end HomotopicalAlgebra

namespace CategoryTheory

open HomotopicalAlgebra

/-- The *punctured cube* `iP(S)` of a finite set `S`: the full subcategory of the poset `P(S)` of
finite subsets of `S` on the proper subsets, i.e. `P(S)` with its terminal object `S` removed. The
category structure is the inclusion order (`Preorder.smallCategory`). `iPn` is
`PuncturedCube (Fin n)`; `iP0` is empty, `iP2` is the pushout shape.
See more: Dugger, A primer on homotopy colimits, §14.15, unnumbered.
Catalogue: ht-def-punctured-n-cube-category. -/
abbrev PuncturedCube (S : Type u) [Fintype S] : Type u :=
  {T : Finset S // T ≠ Finset.univ}

namespace PuncturedCube

/-- The upward-directed Reedy structure on `iP(S)`: the degree of a subset is its number of
elements, the degree-lowering maps are the identities and every map is degree-raising.
See more: Dugger, A primer on homotopy colimits, §14.15, unnumbered.
Catalogue: ht-con-upward-directed-reedy-structure-on-ipn-by-cardinality-and-it. -/
def cardReedyStructure (S : Type u) [Fintype S] :
    ReedyStructure (MorphismProperty.identities (PuncturedCube S)) ⊤ ℕ :=
  ReedyStructure.ofPartialOrder (fun T ↦ T.1.card)
    (fun _ hf hne ↦ absurd (by cases hf; rfl) hne)
    (fun f _ hne ↦ Finset.card_strictMono (Subtype.coe_lt_coe.2 (lt_of_le_of_ne (leOfHom f) hne)))
    (fun {x _} f ↦ ⟨x, 𝟙 x, f, ⟨x⟩, MorphismProperty.top_apply _⟩)
    (fun _ _ _ _ hi _ hi' _ ↦ by cases hi; cases hi'; rfl)

/-- The degree-lowering relation of Dugger's alternative Reedy structure on `iP3`, on the labels
`{0, 1, 2}` for Dugger's `{1, 2, 3}`: equality, or one of the drawn down-maps `{1} → {1,3}`,
`∅ → {3}`, `{3} → {2,3}`, `{2} → {2,3}` and the composite `∅ → {2,3}`.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
abbrev AltDown (A B : Finset (Fin 3)) : Prop :=
  A = B ∨ (A, B) ∈ ({({0}, {0, 2}), (∅, {2}), ({2}, {1, 2}), ({1}, {1, 2}), (∅, {1, 2})} :
    Finset (Finset (Fin 3) × Finset (Fin 3)))

/-- The degree-raising relation of Dugger's alternative Reedy structure on `iP3` (labels as in
`AltDown`): equality, or one of the drawn up-maps `∅ → {1}`, `∅ → {2}`, `{1} → {1,2}`,
`{2} → {1,2}`, `{3} → {1,3}` and the composite `∅ → {1,2}`.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
abbrev AltUp (A B : Finset (Fin 3)) : Prop :=
  A = B ∨ (A, B) ∈ ({(∅, {0}), (∅, {1}), ({0}, {0, 1}), ({1}, {0, 1}), ({2}, {0, 2}),
    (∅, {0, 1})} : Finset (Finset (Fin 3) × Finset (Fin 3)))

/-- The degree of Dugger's alternative Reedy structure on `iP3`, read off the vertical positions
of his picture: `{2,3} ↦ 0`, `{3} ↦ 1`, `∅, {1,3} ↦ 2`, `{1}, {2} ↦ 3`, `{1,2} ↦ 4` (labels as in
`AltDown`).
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
def altDeg (A : Finset (Fin 3)) : ℕ :=
  if A = {0, 1} then 4 else if A = {0} ∨ A = {1} then 3 else if A = ∅ ∨ A = {0, 2} then 2
  else if A = {2} then 1 else 0

/-- The wide subcategory `iP3^dn` of degree-lowering maps of the alternative Reedy structure.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
def altDown : MorphismProperty (PuncturedCube (Fin 3)) := fun X Y _ ↦ AltDown X.1 Y.1

/-- The wide subcategory `iP3^up` of degree-raising maps of the alternative Reedy structure.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
def altUp : MorphismProperty (PuncturedCube (Fin 3)) := fun X Y _ ↦ AltUp X.1 Y.1

/-- `iP3^dn` is a wide subcategory: it contains all identities and is closed under composition.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
instance : altDown.IsMultiplicative where
  id_mem _ := Or.inl rfl
  comp_mem {X Y Z} _ _ := (by decide : ∀ A B C : Finset (Fin 3),
    AltDown A B → AltDown B C → AltDown A C) X.1 Y.1 Z.1

/-- `iP3^up` is a wide subcategory: it contains all identities and is closed under composition.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
instance : altUp.IsMultiplicative where
  id_mem _ := Or.inl rfl
  comp_mem {X Y Z} _ _ := (by decide : ∀ A B C : Finset (Fin 3),
    AltUp A B → AltUp B C → AltUp A C) X.1 Y.1 Z.1

/-- Dugger's alternative Reedy structure on `iP3`, different from the cardinality one: degrees
`altDeg` by vertical position in his picture, `iP3^dn = altDown` and `iP3^up = altUp` generated
by the drawn maps that lower, respectively raise, the degree. Its Reedy cofibrant diagrams are
those of Proposition 14.18.
See more: Dugger, A primer on homotopy colimits, p. 64, prose (preceding Proposition 14.18).
Catalogue: ht-con-an-alternative-reedy-structure-on-ip3. -/
def altReedyStructure : ReedyStructure altDown altUp ℕ :=
  ReedyStructure.ofPartialOrder (fun T ↦ altDeg T.1)
    (fun {X Y} _ hf hne ↦ (by decide : ∀ A B : Finset (Fin 3),
      AltDown A B → A ≠ B → altDeg B < altDeg A) X.1 Y.1 hf (hne ∘ Subtype.ext))
    (fun {X Y} _ hf hne ↦ (by decide : ∀ A B : Finset (Fin 3),
      AltUp A B → A ≠ B → altDeg A < altDeg B) X.1 Y.1 hf (hne ∘ Subtype.ext))
    (fun {X Y} f ↦ by
      obtain ⟨C, hC, h₁, h₂, hd, hu⟩ := (by decide : ∀ A B : Finset (Fin 3), A ⊆ B →
        B ≠ Finset.univ → ∃ C : Finset (Fin 3), C ≠ Finset.univ ∧ A ⊆ C ∧ C ⊆ B ∧ AltDown A C ∧
          AltUp C B) X.1 Y.1 (leOfHom f) Y.2
      exact ⟨⟨C, hC⟩, homOfLE h₁, homOfLE h₂, hd, hu⟩)
    (fun {X Y Z Z'} _ _ _ _ hi hp hi' hp' ↦ Subtype.ext (Finset.card_le_one.1
      ((by decide : ∀ A B : Finset (Fin 3),
        (Finset.univ.filter fun C ↦ AltDown A C ∧ AltUp C B).card ≤ 1) X.1 Y.1)
      _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hp⟩)
      _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi', hp'⟩)))

end PuncturedCube

end CategoryTheory

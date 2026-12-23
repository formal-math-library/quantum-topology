import Canon.Lemmas.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.VertexInsertion

/-!
# Combinatorial maps joined by moves

Two combinatorial maps are joined when a finite sequence of the moves M1 and M2 and their
inverses leads from one to the other.

## Main results

* `CombinatorialMapB.Joined`: the relation.
* `CombinatorialMapB.Joined.rel`: a relation that is reflexive, symmetric and transitive on maps
  and holds along each move holds between joined maps.
* `CombinatorialMapB.joined_of_equiv`: maps that differ by names of darts and cells are joined.
* `CombinatorialMapB.Joined.card_sub_card_add_card`: joined maps have one Euler characteristic.
-/

universe u

namespace CombinatorialMapB

/-- A combinatorial map together with its types of darts and cells. -/
structure Bundle : Type (u + 1) where
  /-- The darts. -/
  Dart : Type u
  /-- The vertices. -/
  Vert : Type u
  /-- The edges. -/
  Edge : Type u
  /-- The faces. -/
  Face : Type u
  [finite : Finite Dart]
  /-- The map. -/
  map : CombinatorialMapB Dart Vert Edge Face

instance (M : Bundle.{u}) : Finite M.Dart := M.finite

/-- The second of two bundled maps is the first with a regular edge or a vertex of valency two
erased. -/
def IsMove (M M' : Bundle.{u}) : Prop :=
  (∃ ι d, M.map.IsEdgeErasure M'.map ι d) ∨ ∃ ι d, M.map.IsVertexErasure M'.map ι d

variable {D V E F D' V' E' F' D'' V'' E'' F'' : Type u} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {ι : D' → D} {d : D}

/-- Two maps are joined when moves M1, M2 and their inverses lead from one to the other. -/
def Joined (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') : Prop :=
  Relation.EqvGen IsMove.{u} ⟨D, V, E, F, M⟩ ⟨D', V', E', F', M'⟩

namespace Joined

/-- A map is joined to itself. -/
theorem refl (M : CombinatorialMapB D V E F) : M.Joined M :=
  Relation.EqvGen.refl _

/-- Being joined is symmetric. -/
theorem symm (h : M.Joined M') : M'.Joined M :=
  Relation.EqvGen.symm _ _ h

/-- Being joined is transitive. -/
theorem trans (h : M.Joined M') (h' : M'.Joined M'') : M.Joined M'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Induction over a sequence of moves. -/
theorem rel {P : Bundle.{u} → Bundle.{u} → Prop} (hrefl : ∀ A, P A A)
    (hsymm : ∀ A B, P A B → P B A) (htrans : ∀ A B C, P A B → P B C → P A C)
    (hedge : ∀ (A B : Bundle.{u}) ι d, A.map.IsEdgeErasure B.map ι d → P A B)
    (hvert : ∀ (A B : Bundle.{u}) ι d, A.map.IsVertexErasure B.map ι d → P A B)
    (h : M.Joined M') : P ⟨D, V, E, F, M⟩ ⟨D', V', E', F', M'⟩ := by
  have key : ∀ A B, Relation.EqvGen IsMove.{u} A B → P A B := by
    intro A B h
    induction h with
    | rel A B h =>
      rcases h with ⟨ι, d, h⟩ | ⟨ι, d, h⟩
      · exact hedge A B ι d h
      · exact hvert A B ι d h
    | refl A => exact hrefl A
    | symm A B _ ih => exact hsymm A B ih
    | trans A B C _ _ ih ih' => exact htrans A B C ih ih'
  exact key _ _ h

end Joined

/-- A map is joined to the map with an edge erased. -/
theorem IsEdgeErasure.joined (h : M.IsEdgeErasure M' ι d) : M.Joined M' :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨ι, d, h⟩)

/-- A map is joined to the map with a vertex erased. -/
theorem IsVertexErasure.joined (h : M.IsVertexErasure M' ι d) : M.Joined M' :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨ι, d, h⟩)

/-- Other names for the darts of a map with a vertex erased. -/
theorem IsVertexErasure.comp_equiv (h : M.IsVertexErasure M' ι d) (e : D'' ≃ D')
    (hrot : ∀ x, e (M''.rot x) = M'.rot (e x)) (hflip : ∀ x, e (M''.flip x) = M'.flip (e x)) :
    M.IsVertexErasure M'' (ι ∘ e) d where
  rot_rot := h.rot_rot
  rot_ne := h.rot_ne
  rot_ne_flip := h.rot_ne_flip
  injective := h.injective.comp e.injective
  range_eq := by rw [e.surjective.range_comp, h.range_eq]
  rot_apply x := by simp only [Function.comp_apply, hrot, h.rot_apply]
  flip_apply x h1 h2 := by
    simp only [Function.comp_apply, hflip] at h1 h2 ⊢
    exact h.flip_apply _ h1 h2
  flip_apply_flip x h1 := by
    simp only [Function.comp_apply, hflip] at h1 ⊢
    exact h.flip_apply_flip _ h1

/-- Two maps with the same permutations up to the names of the darts are joined: a vertex is put
on an edge and erased. -/
theorem joined_of_equiv (b : D) (e : D' ≃ D) (hrot : ∀ x, e (M'.rot x) = M.rot (e x))
    (hflip : ∀ x, e (M'.flip x) = M.flip (e x)) : M.Joined M' := by
  obtain ⟨V₂, E₂, F₂, M₂, h, -⟩ := M.exists_isVertexErasure_inl b
  exact h.joined.symm.trans (h.comp_equiv e hrot hflip).joined

/-- Joined maps have one Euler characteristic. -/
theorem Joined.card_sub_card_add_card (h : M.Joined M') :
    (Nat.card V : ℤ) - Nat.card E + Nat.card F =
      (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' :=
  h.rel (P := fun A B => (Nat.card A.Vert : ℤ) - Nat.card A.Edge + Nat.card A.Face =
      (Nat.card B.Vert : ℤ) - Nat.card B.Edge + Nat.card B.Face)
    (fun _ => rfl) (fun _ _ => Eq.symm) (fun _ _ _ => Eq.trans)
    (fun _ _ _ _ h => h.card_sub_card_add_card.symm)
    (fun _ _ _ _ h => h.card_sub_card_add_card.symm)

end CombinatorialMapB

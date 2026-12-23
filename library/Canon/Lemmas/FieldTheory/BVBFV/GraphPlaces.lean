/-
The factors of the form of a Feynman graph by their places.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.FieldTheoryResults.BVBFV.GraphSum

/-!
# The factors of the form of a Feynman graph by their places

The form of a Feynman graph has a factor for every vertex, edge and leaf.  An edge stands for two
factors of the action, its two halves.  So the order of the factors of the form gives one of the
factors of the action.

## Main definitions

* `BVBFV.FeynmanGraph.places`: the factors of the form, an edge being given by its outgoing half.
* `BVBFV.FeynmanGraph.parts`: the factors of the action in a factor of the form.

## Main results

* `BVBFV.FeynmanGraph.flatMap_parts`: the order of the factors of the action.
* `BVBFV.exists_reorderingSign_eq`: the sign of a new order is that of sorting by a key.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The sign of a new order is that of sorting by the places in it. -/
theorem exists_reorderingSign_eq {α : Type} (degree : α → ℤ) (l : List α) {l' : List α}
    (h : l'.Nodup) : ∃ key : α → ℕ, (l'.Pairwise fun a b => key a < key b) ∧
      reorderingSign degree l l' = sortingSign (keyed degree key l) := by
  classical
  refine ⟨_, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_, rfl⟩
  rwa [h.idxOf_getElem, h.idxOf_getElem]

section Slots

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  (x : Fin k → M) (y : Fin (boundaryCount G l) → N)

/-- The factor of an edge. -/
theorem slotFactor_of_eq_inl {h h' : HalfEdge V G τ l} (e : P h = Sum.inl h') :
    slotFactor P x y (Sum.inr h) = (h.edgeForm x y h', none) := by
  refine Prod.ext ?_ (by simp [slotFactor, slotPosition, e])
  show (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _) = _
  rw [e]
  rfl

/-- The factor of a leaf. -/
theorem slotFactor_of_eq_inr {h : HalfEdge V G τ l} {a : Fin l.length} (e : P h = Sum.inr a)
    (ha : CompositeIndex.block? (l.get a).1 = none) : slotFactor P x y (Sum.inr h) =
      (⟨(residualForm a (h.point x y)).1,
        (residualForm a (h.point x y)).2.compContinuousLinearMap (h.pointDeriv y)⟩, some a) := by
  refine Prod.ext ?_ (by simp [slotFactor, slotPosition, e])
  show (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _) = _
  rw [e]
  refine Eq.trans ?_ (mk_castDegree_comp _ (residualForm_degree (G := G) ha (h.point x y))
    (h.pointDeriv y))
  simp only [insertionFormAt, residualFieldForm, dif_pos ha]
  rfl

end Slots

namespace FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {V : BFLikeTheory n M (1 : ι → ℤ)} {k m : ℕ}
  {J : Fin m → Bool × List ι} (Γ : FeynmanGraph V k J)

/-- The edges are the pairs of joined half-edges. -/
theorem mem_edges {e : HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J} :
    e ∈ Γ.edges ↔ e.1.field.isLeft ∧ Γ.partner e.1 = some e.2 := by
  have h : e.1 ∈ Γ.halfEdges := by
    rcases e with ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> simp [halfEdges, halfEdgesAt]
  rw [edges, List.mem_filterMap]
  refine ⟨fun ⟨g, _, hg⟩ => ?_, fun he => ⟨e.1, h, ?_⟩⟩
  · split at hg <;> rename_i hf
    · obtain ⟨g', hp, rfl⟩ := Option.map_eq_some_iff.1 hg
      exact ⟨hf, hp⟩
    · cases hg
  · rw [if_pos he.1, he.2]
    rfl

/-- The half-edges that are joined to another one are the halves of the edges. -/
theorem isSome_partner_iff {h : HalfEdge V Γ.monomial J} :
    (Γ.partner h).isSome ↔ h ∈ Γ.edges.flatMap fun e => [e.1, e.2] := by
  simp only [Option.isSome_iff_exists, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun ⟨h', hh⟩ => ?_, ?_⟩
  · by_cases hf : h.field.isLeft
    · exact ⟨(h, h'), Γ.mem_edges.2 ⟨hf, hh⟩, Or.inl rfl⟩
    · refine ⟨(h', h), Γ.mem_edges.2 ⟨?_, Γ.partner_partner hh⟩, Or.inr rfl⟩
      rw [Γ.field_partner hh]
      simpa using hf
  · rintro ⟨e, he, rfl | rfl⟩
    · exact ⟨_, (Γ.mem_edges.1 he).2⟩
    · exact ⟨_, Γ.partner_partner (Γ.mem_edges.1 he).2⟩

/-- The half-edges that stand for a factor of the form are the outgoing halves of the edges and the
leaves. -/
theorem edges_append_leaves_perm : (Γ.edges.map Prod.fst ++ Γ.leaves).Perm
    (Γ.halfEdges.filter fun h => h.field.isLeft || (Γ.partner h).isNone) := by
  have he : Γ.edges.map Prod.fst =
      Γ.halfEdges.filter fun h => h.field.isLeft && (Γ.partner h).isSome := by
    rw [edges, List.map_filterMap, ← List.filterMap_eq_filter]
    refine List.filterMap_congr fun h _ => ?_
    rcases hp : Γ.partner h with _ | h' <;> rcases hf : h.field.isLeft <;>
      simp [Option.guard, hp, hf]
  rw [he, leaves]
  refine List.Perm.trans (List.Perm.of_eq ?_)
    (List.filter_append_perm (fun h => (Γ.partner h).isSome) _)
  rw [List.filter_filter, List.filter_filter]
  congr 1 <;> refine List.filter_congr fun h _ => ?_ <;>
    cases h.field.isLeft <;> cases Γ.partner h <;> rfl

/-- The places of the factors of the form: the vertices, the outgoing halves of the edges and the
leaves. -/
def places : List Γ.ActionFactor :=
  ((List.finRange k).map fun v => Sum.inl (Sum.inl v)) ++
    ((List.finRange m).map fun b => Sum.inl (Sum.inr b)) ++
      (Γ.edges.map Prod.fst ++ Γ.leaves).map Sum.inr

/-- A list with an entry for every factor of the form. -/
theorem map_places {α : Type} (F : Γ.ActionFactor → α) : Γ.places.map F =
    ((List.finRange k).map fun v => F (Sum.inl (Sum.inl v))) ++
      ((List.finRange m).map fun b => F (Sum.inl (Sum.inr b))) ++
        (Γ.edges.map fun e => F (Sum.inr e.1)) ++ Γ.leaves.map fun h => F (Sum.inr h) := by
  simp [places, Function.comp_def]

/-- The factors of the action in a factor of the form: an edge has two halves. -/
def parts : Γ.ActionFactor → List Γ.ActionFactor
  | Sum.inl a => [Sum.inl a]
  | Sum.inr h => Sum.inr h :: ((Γ.partner h).map Sum.inr).toList

/-- **The factors of the action in the order of the form.** -/
theorem flatMap_parts : Γ.places.flatMap Γ.parts =
    ((List.finRange k).map Sum.inl ++ (List.finRange m).map Sum.inr).map Sum.inl ++
      (Γ.edges.flatMap fun e => [Sum.inr e.1, Sum.inr e.2]) ++ Γ.leaves.map Sum.inr := by
  simp only [places, List.flatMap_append, List.map_append, List.flatMap_map, List.map_map,
    List.append_assoc]
  refine congrArg₂ _ List.map_eq_flatMap.symm (congrArg₂ _ List.map_eq_flatMap.symm
    (congrArg₂ _ (List.flatMap_congr fun e he => ?_)
      (Eq.trans (List.flatMap_congr fun h hh => ?_) List.map_eq_flatMap.symm)))
  · simp [parts, (Γ.mem_edges.1 he).2]
  · simp [parts, Option.isNone_iff_eq_none.1 (List.mem_filter.1 hh).2]

end FeynmanGraph

end BVBFV

end

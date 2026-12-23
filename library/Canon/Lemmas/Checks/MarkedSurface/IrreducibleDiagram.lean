/-
Irreducible diagrams on a marked surface are the diagrams of complexity zero.
-/
import Canon.Lemmas.MarkedSurface.Basis.SubIrreducible
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Mathlib.Data.Set.Card

/-!
# Irreducible diagrams and the complexity of a diagram

Thurston (*A positive basis for surface skein algebras*, Definition 3.5) counts the crossings of
a diagram and the places where one of the moves (U), (P), (M) applies, and calls a diagram
irreducible when both numbers are zero.  He adds that these are the simple diagrams without loops
around punctures; there a component may bound a disc that contains other components.  Both
descriptions agree with `MarkedSurface.IsIrreducible`.

## Main results

* `Checks.MarkedSurface.isIrreducible_iff_complexity_eq`: a set is an irreducible diagram exactly
  when it is a diagram of complexity `(0, 0)`.
* `Checks.MarkedSurface.isIrreducible_iff_forall_isDisk`: on a marked surface the irreducible
  diagrams are the diagrams without crossings in which no closed curve bounds a disc with at most
  one marked point, whatever else of the diagram lies in that disc.
-/

open MarkedSurface
open scoped Manifold ContDiff

namespace Checks.MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M K : Set S}

/-- The reducible places of the subset `K` of the marked surface `(S, M)`: the closed curves of
`K` to which one of the moves (U), (P), (M) applies.  Such a curve bounds a closed disc that meets
the rest `K'` of `K` nowhere and has no marked point (U) or one marked point off the curve (P), or
that meets `K'` at most in the only marked point of the disc, which lies on the curve (M). -/
def reduciblePlaces (M K : Set S) : Set (Set S) :=
  {C | ∃ B K' : Set S, IsDisk B C ∧ K = K' ∪ C ∧
    ((B ∩ K' = ∅ ∧ B ∩ M = ∅) ∨ (∃ p ∉ C, B ∩ K' = ∅ ∧ B ∩ M = {p}) ∨
      ∃ p ∈ C, IsClosed K' ∧ B ∩ K' ⊆ {p} ∧ B ∩ M = {p})}

/-- The complexity of a diagram: the number of its crossings and the number of its reducible
places. -/
noncomputable def complexity (M K : Set S) : ℕ∞ × ℕ∞ :=
  ({p | IsCrossing M K p}.encard, (reduciblePlaces M K).encard)

/-- A set is an irreducible diagram exactly when it is a diagram of complexity `(0, 0)`. -/
theorem isIrreducible_iff_complexity_eq :
    IsIrreducible M K ↔ IsCurveDiagram M K ∧ complexity M K = (0, 0) := by
  unfold complexity
  rw [Prod.mk.injEq, Set.encard_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨hK, hline, hU, hP, hM⟩
    refine ⟨hK, fun p hp => (hline p hp.1 hp.2.1).not_cross hp.2.2, ?_⟩
    rintro C ⟨B, K', hD, hKC, ⟨h1, h2⟩ | ⟨p, hp, h1, h2⟩ | ⟨p, hp, hcl, h1, h2⟩⟩
    · exact hU K' ⟨B, C, hD, hKC, h1, h2, Set.empty_inter _⟩
    · exact hP K' p ⟨B, C, hD, hKC, h1, h2, Set.singleton_inter_eq_empty.2 hp⟩
    · exact hM ⟨B, C, K', p, hD, hcl, hKC, h1, h2, hp⟩
  · rintro ⟨hK, hc, hr⟩
    refine ⟨hK, fun p hp hpM => (hK.unmarked p hp hpM).resolve_right fun h => hc p ⟨hp, hpM, h⟩,
      ?_, ?_, ?_⟩
    · rintro K' ⟨B, C, hD, hKC, h1, h2, -⟩
      exact hr C ⟨B, K', hD, hKC, Or.inl ⟨h1, h2⟩⟩
    · rintro K' p ⟨B, C, hD, hKC, h1, h2, h3⟩
      exact hr C ⟨B, K', hD, hKC, Or.inr (Or.inl ⟨p, Set.singleton_inter_eq_empty.1 h3, h1, h2⟩)⟩
    · rintro ⟨B, C, K', p, hD, hcl, hKC, h1, h2, hp⟩
      exact hr C ⟨B, K', hD, hKC, Or.inr (Or.inr ⟨p, hp, hcl, h1, h2⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M K : Set S}

/-- On a marked surface the irreducible diagrams are the simple diagrams without loops around
punctures: no crossing, and no closed curve of the diagram, off the marked points or through one
of them, bounds a disc with at most one marked point.  The disc may contain further curves of the
diagram; one of them then bounds a smaller disc that contains none. -/
theorem isIrreducible_iff_forall_isDisk (hSM : IsMarkedSurface I S M) :
    IsIrreducible M K ↔ IsCurveDiagram M K ∧ (∀ p, ¬ IsCrossing M K p) ∧
      ∀ B C : Set S, IsDisk B C → C ⊆ K → ¬ (B ∩ M).Subsingleton := by
  constructor
  · rintro ⟨hK, hline, hU, hP, hM⟩
    refine ⟨hK, fun p hp => (hline p hp.1 hp.2.1).not_cross hp.2.2, fun B C hD hC hB => ?_⟩
    rcases hK.exists_reduction_of_isDisk hline hD (hD.isOpen_diff_of_isMarkedSurface hSM) hC hB
      with ⟨K', h⟩ | ⟨K', q, h⟩ | h
    · exact hU K' h
    · exact hP K' q h
    · exact hM h
  · rintro ⟨hK, hc, hd⟩
    refine hK.isIrreducible_of_not_isCrossing hc ?_ ?_
    · rintro K' Q hQ ⟨B, C, hD, hKC, -, hBM, -⟩
      exact hd B C hD (hKC ▸ Set.subset_union_right) (hBM ▸ hQ)
    · rintro ⟨B, C, K', p, hD, -, hKC, -, hBM, -⟩
      exact hd B C hD (hKC ▸ Set.subset_union_right) (hBM ▸ Set.subsingleton_singleton)

end Checks.MarkedSurface

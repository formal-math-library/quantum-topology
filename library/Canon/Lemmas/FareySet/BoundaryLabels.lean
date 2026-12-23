import Canon.Lemmas.FareySet.FlipInnerEdge
import Mathlib.Logic.Relation

/-!
# Boundary edges along diagonal exchanges

Diagonal exchanges take place at inner edges of an ideal triangulation on a Farey set, so along a
chain of them every index keeps being inner, or keeps being a boundary edge, one whose lifts have
no cusp on one of their sides.

## Main results

* `FareySet.IdealTriangulation.isInnerEdge_iff_of_isFlip`,
  `FareySet.IdealTriangulation.isInnerEdge_iff_of_reflTransGen_isFlip`.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {ι : Type*} {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  {T T' U : IdealTriangulation G p cusp ι}

/-- A diagonal exchange keeps every index inner or not inner. -/
theorem isInnerEdge_iff_of_isFlip {i : ι} (hf : T.IsFlip T' i) (j : ι) :
    T'.IsInnerEdge j ↔ T.IsInnerEdge j := by
  have := T.isFareyAction
  by_cases hj : j = i
  · subst hj
    exact iff_of_true (isInnerEdge_of_isFlip hf.symm) (isInnerEdge_of_isFlip hf)
  · exact forall₂_congr fun a b => imp_congr_left (hf.2 s(a, b) j hj).symm

/-- A chain of diagonal exchanges keeps every index inner or not inner. -/
theorem isInnerEdge_iff_of_reflTransGen_isFlip
    (h : Relation.ReflTransGen (fun A B : IdealTriangulation G p cusp ι => ∃ i, A.IsFlip B i) T U)
    (j : ι) : U.IsInnerEdge j ↔ T.IsInnerEdge j := by
  induction h with
  | refl => rfl
  | tail _ hAB ih =>
    obtain ⟨i, hi⟩ := hAB
    rw [isInnerEdge_iff_of_isFlip hi, ih]

end IdealTriangulation

end FareySet

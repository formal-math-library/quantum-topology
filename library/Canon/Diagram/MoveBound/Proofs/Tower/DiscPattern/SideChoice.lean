/-
The two closed sides of a surface in the cut space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Sides

/-!
# The two closed sides

The new lakes on the two sides of a surface are disjoint and lie in the boundary of the cut
space.

## Main results

* `LowDimensionalTopology.Tower.disjoint_closedSide`.
* `LowDimensionalTopology.Tower.closedSide_subset_plBoundary`.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ}
  {s : PatternedComplex.Point P.count → Bool}
  (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : PatternedComplex.Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
  (hman : IsPLManifoldSet 3 (cutComplement V x))
  (hlabel : ∀ p q : PatternedComplex.Point P.count,
    V (dartEquiv h p.1).1 (dartEquiv h p.1).2.1 = V (dartEquiv h q.1).1 (dartEquiv h q.1).2.1 →
    V (dartEquiv h p.1).1 (far (dartEquiv h p.1).2) =
      V (dartEquiv h q.1).1 (far (dartEquiv h q.1).2) →
    p.2.1 = q.2.1 → s p = s q)

include hx hcount harc hlabel in
/-- The closed sides are disjoint. -/
theorem disjoint_closedSide (hs : P.IsCoorientation s) {b c : Bool} (hbc : b ≠ c) :
    Disjoint (closedSide x s b) (closedSide x s c) := by
  rw [Set.disjoint_left]
  intro y hyb hyc
  obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 hyb
  obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hyc
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  obtain ⟨v, rfl⟩ := (cutEquiv P).surjective e
  simp only [mem_ofPred_eq, Equiv.symm_apply_apply] at hd he
  rcases u with u | u | p <;> simp only [Pattern.OnSide] at hd
  rcases v with v | v | q <;> simp only [Pattern.OnSide] at he
  have := eq_side_of_facet_inter hx hcount harc hlabel hs ⟨y, hyd, hye⟩
  exact hbc (by rw [← hd, ← he, this])

include hx hcount harc hman in
/-- A closed side is in the boundary. -/
theorem closedSide_subset_plBoundary (b : Bool) :
    closedSide (P := P) x s b ⊆ plBoundary 3 (cutComplement V x) := by
  rw [← placedSpace_cutPos hx hcount harc] at hman ⊢
  refine iUnion₂_subset fun d hd =>
    (isPlaced_cutPos hx hcount harc).facet_subset_plBoundary hman ?_
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  simp only [mem_ofPred_eq, Equiv.symm_apply_apply] at hd
  rcases u with u | u | p <;> simp only [Pattern.OnSide] at hd
  rw [cut_kind]
  exact nofun

end LowDimensionalTopology.Tower

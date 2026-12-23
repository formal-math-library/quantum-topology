/-
The parts of a cut boundary on the two sides of a surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutSide
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.PlacedBoundary
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Push

/-!
# The closed side of a cut boundary

The boundary of the cut space without the closed lakes off one side of a surface is open in the
boundary, lies in the closed lakes on that side and meets each of them in a convex set.

## Main definitions

* `LowDimensionalTopology.Tower.sideRegion`, `LowDimensionalTopology.Tower.closedSide`.
-/

open Set Canon NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Knottedness.PatternedComplex
open Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} (x : Fin n × Fin 10 → ℕ) (s : Point P.count → Bool) (b : Bool)

/-- The closed new lakes on the side `b`. -/
def closedSide : Set (Fin N → ℝ) :=
  ⋃ d ∈ {d | Pattern.OnSide s b ((cutEquiv P).symm d)},
    facet (h.simplicialComplex.cut P) (cutPos x P) d

/-- The boundary of the cut space without the closed lakes that are not on the side `b`. -/
def sideRegion : Set (Fin N → ℝ) :=
  plBoundary 3 (cutComplement V x) \
    ⋃ d ∈ {d | (h.simplicialComplex.cut P).kind d = .lake ∧
      ¬ Pattern.OnSide s b ((cutEquiv P).symm d)},
      facet (h.simplicialComplex.cut P) (cutPos x P) d

omit b in
/-- The cut complex has lakes and glued regions only. -/
theorem cut_kind_eq_lake {d : Fin (h.simplicialComplex.cut P).size}
    (hd : (h.simplicialComplex.cut P).kind d ≠ .glued) :
    (h.simplicialComplex.cut P).kind d = .lake := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_kind] at hd ⊢
  have hkind : ∀ e, h.simplicialComplex.kind e = .glued ∨ h.simplicialComplex.kind e = .lake :=
    fun e => by
      show Simplicial.kindOf V _ = _ ∨ Simplicial.kindOf V _ = _
      unfold Simplicial.kindOf
      split_ifs <;> simp
  rcases u with y | p | p
  exacts [(hkind y.1).resolve_left hd, (hkind p.1).resolve_left hd, rfl]

variable {x s b} (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
  (hman : IsPLManifoldSet 3 (cutComplement V x))

include hx hcount harc in
/-- The side region is open in the boundary. -/
theorem exists_isOpen_sideRegion :
    ∃ U, IsOpen U ∧ sideRegion (P := P) x s b =
      plBoundary 3 (placedSpace (h.simplicialComplex.cut P) (cutPos x P)) ∩ U := by
  rw [placedSpace_cutPos hx hcount harc]
  exact ⟨_, ((Set.toFinite _).isClosed_biUnion fun d _ =>
    isCompact_facet.isClosed).isOpen_compl, rfl⟩

include hx hcount harc hman in
/-- The side region lies in the closed side. -/
theorem sideRegion_subset_closedSide : sideRegion (P := P) x s b ⊆ closedSide x s b := by
  rintro y ⟨hy, hout⟩
  rw [← placedSpace_cutPos hx hcount harc] at hy hman
  obtain ⟨d, hd, hyd⟩ :=
    (isPlaced_cutPos hx hcount harc).exists_facet_of_mem_plBoundary hman hy
  refine mem_biUnion (x := d) ?_ hyd
  by_contra hside
  exact hout (mem_biUnion (x := d) ⟨cut_kind_eq_lake hd, hside⟩ hyd)

include hx hcount harc hman in
/-- A lake meets the side region in a convex set. -/
theorem convex_facet_inter_sideRegion {d : Fin (h.simplicialComplex.cut P).size}
    (hd : (h.simplicialComplex.cut P).kind d = .lake) :
    Convex ℝ (facet (h.simplicialComplex.cut P) (cutPos x P) d ∩ sideRegion x s b) := by
  have hb : facet (h.simplicialComplex.cut P) (cutPos x P) d ⊆
      plBoundary 3 (cutComplement V x) := by
    rw [← placedSpace_cutPos hx hcount harc] at hman ⊢
    exact (isPlaced_cutPos hx hcount harc).facet_subset_plBoundary hman (by rw [hd]; decide)
  rw [sideRegion, ← inter_sdiff_assoc, inter_eq_left.2 hb]
  exact convex_facet_diff hx hcount harc d _

end LowDimensionalTopology.Tower

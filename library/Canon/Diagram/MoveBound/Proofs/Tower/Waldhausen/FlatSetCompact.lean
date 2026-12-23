/-
The flat discs of a list are a compact set.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.ParallelFibres
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex

/-!
# The flat discs are compact

In each tetrahedron a flat disc is the level set of an affine function, so the discs of finitely
many tetrahedra are a compact set of the space of the list.

## Main results

* `LowDimensionalTopology.Tower.isCompact_flatSet`: the discs are a compact set.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The flat discs of finitely many tetrahedra are a compact set. -/
theorem isCompact_flatSet {d : ℕ × List (List ℕ)} {m : ℕ}
    (V : Fin m → Fin 4 → Fin (d.1 + 1)) (x : Fin m × Fin 10 → ℕ) :
    IsCompact (flatSet V x) := by
  have : CompactSpace (Manifold3.tetrahedraSpace d) :=
    compactSpace_tetrahedraSpace
  have hband : ∀ t, IsCompact (flatBand x t {0}) := fun t => by
    refine IsClosed.isCompact ?_
    rw [flatBand_singleton]
    refine isClosed_iUnion_of_finite fun k => ?_
    refine Set.Finite.isClosed_biUnion (s := {j | j < x (t, k.castLE _)}) (finite_lt_nat _)
      fun j _ => ?_
    rw [show flatPiece x t k j = {y : stdSimplex ℝ (Fin 4) | discLevel x t k y = j + 1} from
      Set.ext fun _ => mem_flatPiece_iff]
    refine isClosed_eq ?_ continuous_const
    simp only [discLevel_eq_sum]
    exact continuous_finsetSum _ fun b _ =>
      ((continuous_apply b).comp continuous_subtype_val).mul continuous_const
  refine IsClosed.isCompact ?_
  rw [show flatSet V x = Subtype.val ⁻¹' (⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
      flatBand x t {0}) by ext p; simp [flatSet]]
  exact (isClosed_iUnion_of_finite fun t => ((hband t).image
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)).isClosed).preimage
    continuous_subtype_val

end LowDimensionalTopology.Tower

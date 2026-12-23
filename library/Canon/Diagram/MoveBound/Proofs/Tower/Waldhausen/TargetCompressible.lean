/-
The cut of a target with compressible boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscIteration
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscTarget
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# The compressible half of the cut of a target

A target with compressible boundary has a bounded system of discs that leaves an incompressible
boundary, hence a cut along one level of their bands, within forty storeys of the size of the
target.

## Main results

* `LowDimensionalTopology.Tower.exists_target_of_compressible`: the cut along discs.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Diagram NormalSurfaces Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The cut of a target with compressible boundary.** -/
theorem exists_target_of_compressible
    {s j : ℕ} {dY : ℕ × List (List ℕ)}
    (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hj : HasStagesLE (tetrahedraSpace dY) j)
    (hcomp : ¬ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY)))) :
    ∃ d R V y, IsSubdividedTarget (iteratedExp 40 s) dY d R ∧
      IsTargetCut (iteratedExp 40 s) (2 * j) d V y := by
  obtain ⟨T, K, d, G, E, S, c, hsys, hK, hne, hinc⟩ :=
    exists_discSystem_of_compressible s dY hdY hs hl hman hirr hemb hcomp
  obtain ⟨d₁, R, V, y, hR, hy⟩ := hsys.exists_target hdY hs hl hman hirr hemb hne hj hinc
  have hsize : iteratedExp 4 (s + K + 10) ≤ iteratedExp 40 s := by
    set x := iteratedExp 5 s with hx
    have h10 : s + 10 ≤ x := by
      have h₀ : (65536 : ℕ) ≤ x :=
        (show (65536 : ℕ) = iteratedExp 5 0 from rfl).trans_le (iteratedExp_mono_right 5 s.zero_le)
      rcases le_or_gt s 10 with hs' | hs'
      · omega
      · have h₁ := self_le_iteratedExp 4 s
        have h₂ : 2 * iteratedExp 4 s ≤ x := two_mul_iteratedExp_le 4 (by omega)
        omega
    have h₁ : K ≤ iteratedExp 30 x := hK.trans (iteratedExp_mono_right 30 h10)
    have h₂ := self_le_iteratedExp 30 x
    have h₃ : 2 * iteratedExp 30 x ≤ iteratedExp 31 x := two_mul_iteratedExp_le 30 (by omega)
    calc iteratedExp 4 (s + K + 10) ≤ iteratedExp 4 (iteratedExp 31 x) :=
          iteratedExp_mono_right 4 (by omega)
      _ = iteratedExp 40 s := by rw [hx, ← iteratedExp_add, ← iteratedExp_add]
  exact ⟨d₁, R, V, y, hR.mono hsize, hy.mono hsize⟩

end LowDimensionalTopology.Tower

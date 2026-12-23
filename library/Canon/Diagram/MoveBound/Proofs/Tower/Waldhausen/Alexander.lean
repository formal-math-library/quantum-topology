/-
Straightened polyhedral balls from standard triangulated spheres.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CellSurfaces
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Straightening a polyhedral ball

The frontier of a polyhedral ball is a triangulated sphere with a bounded number of triangles.  If
such spheres are standard, the ball is straightened by a bounded homeomorphism of space, which is
the input of effective rigidity.

## Main results

* `LowDimensionalTopology.Tower.exists_straightened_ball`.
-/

open Set Diagram Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Balls are straightened when spheres are standard.** -/
theorem exists_straightened_ball
    (hsphere : ∀ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ s ∈ T, AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3))) →
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
        convexHull ℝ (u : Set _) ⊆
          convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) →
      IsSurface T → boundary T = ∅ → Canon.TriangleSurface.IsConnected T → eulerChar T = 2 →
      IsStandardSphere (iteratedExp 24 (T.card + 30))
        (⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))))
    (t : ℕ) (C : Set (EuclideanSpace ℝ (Fin 3))) (hC : IsPolyhedronWith t C)
    (_hconn : _root_.IsConnected C) (_hint : (interior C).Nonempty)
    (hS : Nonempty (frontier C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (c : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
      HasPieces (iteratedExp 30 (t + 30)) h ∧
        h '' frontier C = frontier (convexHull ℝ (range c)) := by
  obtain ⟨T, hcard, hind, hint, hsurf, hb, hc, hchi, hU⟩ := hC.exists_frontierTriangles hS.some
  obtain ⟨h, c, hh, -, himg⟩ := hsphere T hind hint hsurf hb hc hchi
  refine ⟨h, c, hh.mono ?_, by rw [← hU]; exact himg⟩
  have hx : 0 < t + 30 := by omega
  have h1 : 128 * t + 4 ≤ iteratedExp 1 (t + 30) := by
    rw [iteratedExp_succ, iteratedExp_zero, pow_add]
    have := (Nat.lt_two_pow_self : t < 2 ^ t)
    have := Nat.one_le_two_pow (n := t)
    omega
  have h4 : (128 * t + 4) ^ 12 ≤ iteratedExp 4 (t + 30) :=
    iteratedExp_pow_le hx h1 (le_trans (by omega) (self_le_iteratedExp 1 _))
  have h5 : T.card + 30 ≤ iteratedExp 5 (t + 30) := by
    refine le_trans ?_ (two_mul_iteratedExp_le 4 hx)
    have := self_le_iteratedExp 4 (t + 30)
    omega
  calc iteratedExp 24 (T.card + 30) ≤ iteratedExp 24 (iteratedExp 5 (t + 30)) :=
        iteratedExp_mono_right 24 h5
    _ = iteratedExp 29 (t + 30) := (iteratedExp_add 24 5 _).symm
    _ ≤ iteratedExp 30 (t + 30) := iteratedExp_le_iteratedExp (by omega) le_rfl

end LowDimensionalTopology.Tower

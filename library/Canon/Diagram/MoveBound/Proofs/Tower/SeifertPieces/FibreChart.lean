/-
A bounded chart with the fibre as its first circle.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FibreVector
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.FirstVector

/-!
# The fibre chart of a toral level with one torus

The bounded chart of the torus of a toral level with one torus is composed with a bounded linear
map that keeps the lattice and carries the first unit vector to the vector of the fibre.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_fibreChart_one`: **the fibre chart.**

This file contains auxiliary lemmas only.
-/

open Set Complex Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The fibre chart.**  The torus of a toral level with one torus has a bounded chart whose
first circle is the fibre. -/
theorem IsSeifertLevel.exists_fibreChart_one {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hT : IsToralPiece X)
    (hS : Nonempty (Manifold3.SeifertFibration X)) :
    ∃ χ d, IsTorusChart (iteratedExp 65 (t + 10)) (frontier X) χ d ∧
      ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = χ 0 → ∃ l : Path x x,
        (∀ s : unitInterval, (l s : EuclideanSpace ℝ (Fin 3)) = χ ((s : ℝ) : ℂ)) ∧
          fromPath (qmk l) = h x := by
  obtain ⟨S⟩ := hS
  obtain ⟨c, d, a, b, hc, hab, ha, hb, hloop⟩ := hX.exists_fibreVector hconn hT S
  obtain ⟨L, δ, hχ, hL⟩ := hc.exists_firstVector hab ha hb
  refine ⟨_, δ, hχ.mono ((firstVectorSize_le (k := 40) (by omega)
    (iteratedExp_le_iteratedExp (by norm_num) le_rfl) le_rfl).trans
    (iteratedExp_le_iteratedExp (by norm_num) le_rfl)), fun x hx => ?_⟩
  obtain ⟨l, hl, hlh⟩ := hloop 0 x (by simpa using hx)
  refine ⟨l, fun s => ?_, hlh⟩
  rw [hl, zero_add, Function.comp_apply, show ((s : ℝ) : ℂ) = (s : ℝ) • (1 : ℂ) by simp,
    map_smul, hL]

end LowDimensionalTopology.Tower

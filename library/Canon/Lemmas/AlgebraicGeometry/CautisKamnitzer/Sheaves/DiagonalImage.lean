/-
The sheaf of the diagonal of the chains as a direct image.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.BubblePushforward
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DiagonalUnit

/-!
# The sheaf of the diagonal of the chains

On every pair of intersections of charts the ideal of equal chains is the kernel of the map to the
functions of the union of the two sets of charts, so the sheaf of the diagonal is the direct image
of the structure sheaf.

## Main results

* `CautisKamnitzer.surjective_diagonalComorphism`
* `CautisKamnitzer.diagonalSheafImageIso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- The map to the union restricts both factors and multiplies. -/
theorem diagonalComorphism_chartDiagram (U : ChartSet n × ChartSet n) :
    (diagonalComorphism (chartDiagram hn d w)).app U =
      Algebra.TensorProduct.productMap
        (chartRes hn (le_chartUnion_left U)) (chartRes hn (le_chartUnion_right U)) :=
  Algebra.TensorProduct.ext' fun a b =>
    (diagonalComorphism_tmul (chartDiagram hn d w) U a b).trans
      (Algebra.TensorProduct.productMap_apply_tmul _ _ a b).symm

/-- The chains over two sets of charts and over their union. -/
theorem equalPairs_chartUnion (U : ChartSet n × ChartSet n) :
    EqualPairs (chartChain hn U.1) (chartChain hn U.2) (chartChain hn (chartUnion U))
      (chartFrames hn U.1) (chartFrames hn U.2)
      (chartRes hn (le_chartUnion_left U)) (chartRes hn (le_chartUnion_right U)) :=
  equalPairs_chartChain hn U

/-- The functions of equal chains come from the product. -/
theorem surjective_diagonalComorphism (U : ChartSet n × ChartSet n) :
    Function.Surjective ((diagonalComorphism (chartDiagram hn d w)).app U) := by
  rw [diagonalComorphism_chartDiagram]
  exact (equalPairs_chartUnion hn U).diag_surjective

/-- **The sheaf of the diagonal is the direct image of the structure sheaf.** -/
def diagonalSheafImageIso : diagonalSheaf hn d w ≅
    (diagonalComorphism (chartDiagram hn d w)).directImage.obj (unitSheaf (chartDiagram hn d w)) :=
  (diagonalComorphism (chartDiagram hn d w)).structureSheafImageIso
    (locusIdeal hn hn fun _ _ M M' => M = M')
    (fun h x hx => res_mem_locusIdeal hn hn (fun _ _ M M' => M = M') h x hx)
    (fun U x => ((equalPairs_chartUnion hn U).diag_eq_zero_iff x).symm.trans
      (by rw [diagonalComorphism_chartDiagram]; rfl))
    (surjective_diagonalComorphism hn d w)

end CautisKamnitzer

end

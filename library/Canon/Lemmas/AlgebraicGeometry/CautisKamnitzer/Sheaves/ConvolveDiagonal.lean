/-
Convolution with the diagonal on bounded derived categories of coherent sheaves.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.CoherentOperations
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules

/-!
# Convolution with the diagonal on bounded derived categories

The structure sheaf of the diagonal is a unit on the right for the convolution of kernels in the
bounded derived categories of coherent sheaves.

## Main results

* `FurtherTheory.EquivariantSheaf.nonempty_convolve_diagonalSheaf_iso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {N a b : ℕ} {d : ℤ} {w : Fin 2 → ℤ}

/-- The structure sheaf of the diagonal is a unit on the right. -/
theorem nonempty_convolve_diagonalSheaf_iso {ha : a ≤ N} {hb : b ≤ N}
    (K : BoundedDerived ((chartDiagram ha d w).prod (chartDiagram hb d w))) :
    Nonempty ((convolve K).obj (ofSheaf (diagonalSheaf ha d w) (isCoherent_diagonalSheaf ha d w)
      0 0) ≅ K) := by
  let _ := wordOrder a
  obtain ⟨e⟩ := nonempty_kernelComp_diagonalSheaf_right ha d w _ (isBoundedCoherent_toModules K)
  exact ⟨(toModules _).preimageIso ((convolveToModules K).app _ ≪≫
    ((convolution _ _ _).obj _).mapIso (FurtherNotions.CautisKamnitzer.ofSheafZeroIso _ _ 0) ≪≫ e)⟩

end FurtherTheory.EquivariantSheaf

end

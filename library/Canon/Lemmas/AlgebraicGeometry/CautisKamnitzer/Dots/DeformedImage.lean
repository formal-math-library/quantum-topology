/-
The special fibre of a deformed diagram of chains, as an affine morphism.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Comorphism

/-!
# The special fibre of a deformed diagram

Setting `ε` to zero is an affine morphism of `Y_n` into its deformation, the opens being the same.
Its direct image makes a module on `Y_n` one on the deformation, with `ε` acting as zero.

## Main definitions

* `CautisKamnitzer.chartDeformationImage`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (c : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- Setting `ε` to zero, as an affine morphism into the deformation. -/
def chartDeformationImage :
    Comorphism (chartDeformation hn c d w) (chartDiagram hn.le d w) where
  base U := U
  base_monotone := monotone_id
  app U := fstHom ℂ (chartOverlap hn.le U) (chartOverlap hn.le U)
  natural h f := (fst_deformedRes hn c h f).symm
  app_mem_piece {U _ _} hf := (chartDeformationIncl hn c d w).app_mem_piece (U := U) hf

end CautisKamnitzer

end

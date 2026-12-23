/-
Modules on the deformed diagrams as a thickening of those on the chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedImage
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.FlatCover

/-!
# The thickening of the modules on `Y_n` in a direction

For a direction `c` the modules on the deformed diagram are a square-zero thickening of those on
`Y_n`, twisted by the weight `-d` of `ε`, and the free cover is a natural flat cover.

## Main definitions

* `CautisKamnitzer.deformedThickening`, `CautisKamnitzer.deformedFreeCover`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram CategoryTheory

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (c : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- The parameter, as a function on every open of the deformation. -/
abbrev deformationEps (U : ChartSet n) : (chartDeformation hn c d w).ring U :=
  (ε : (chartOverlap hn.le U)[ε])

/-- Setting `ε` to zero has as kernel the multiples of `ε`. -/
theorem isPrincipalThickening_chartDeformation :
    IsPrincipalThickening (W := chartDeformation hn c d w) (A := chartDiagram hn.le d w)
      (fun U => (chartDeformationImage hn c d w).app U) (deformationEps hn c d w) (-d) where
  natural h f := (chartDeformationImage hn c d w).natural h f
  app_mem_piece hf := (chartDeformationImage hn c d w).app_mem_piece hf
  mem_piece U := eps_mem_piece hn c d w U
  res_eta h := deformedRes_eps hn c h
  surjective U := surjective_app_chartDeformationIncl hn c d w U
  app_eq_zero_iff U f := fstHom_eq_zero_iff hn U f

/-- `ε` kills only its multiples. -/
theorem exists_mul_eps_eq (U : ChartSet n) (f : (chartOverlap hn.le U)[ε]) (hf : f * ε = 0) :
    ∃ g, g * ε = f :=
  (fstHom_eq_zero_iff hn U f).1 (show f.fst = 0 by
    simpa using congrArg TrivSqZeroExt.snd hf)

/-- **The modules on the deformation**, as a thickening of those on `Y_n`. -/
def deformedThickening :
    SquareZeroThickening (chartDiagram hn.le d w).Modules (chartDeformation hn c d w).Modules :=
  (isPrincipalThickening_chartDeformation hn c d w).moduleThickening

/-- **The free cover is a natural flat cover.** -/
def deformedFreeCover : (deformedThickening hn c d w).Cover :=
  (isPrincipalThickening_chartDeformation hn c d w).freeCoverFlat fun U f hf =>
    exists_mul_eps_eq hn U f hf

end CautisKamnitzer

end

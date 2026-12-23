/-
The figure-eight knot with other quad types, along a curve through eight triangles.
-/
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.VolumeData

/-!
# The figure-eight knot with turned quad types

Turning the quad types of the two tetrahedra of the figure-eight knot changes its matrices.  Along
the curve through eight triangles `det B = -8`, and the right-hand sides are no integral combination
of the columns of `B`, so that a point with stationary logarithms has none for the opposite
right-hand sides.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.FigureEightQuads

namespace ComplementaryLemmas.KnotResurgence

/-- The turned quad types. -/
@[reducible] def turnedQuads (t : Bool) : Fin 3 := if t then 0 else 1

/-- The first edge and the loop through eight triangles, for the turned quad types. -/
theorem attached_turnedQuads : IsAttachedToTriangulation
    (!![1, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) !![2, 2; 2, -2] ![2, 0] := by
  refine ⟨_, inferInstance, quad turnedQuads, finTwoEquiv,
    eightLoop.relabel 1 fun t => shift (turnedQuads t), isOneCusped_quad _,
    isPeripheralCurve_relabel turnedQuads loops_spec.2.1 loops_spec.2.2,
    hasNeumannZagierRows_quad turnedQuads eightLoop finTwoEquiv finTwoEquiv 1 _ _ _ ?_ ?_⟩
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [CuspLoop.cornerCount, Fin.forall_fin_two, Fin.sum_univ_succ]

open NeumannZagierDatum

/-- The datum of the two regular tetrahedra for the turned quad types. -/
def turnedEight : NeumannZagierDatum (Fin 2) where
  A := !![1, 1; 0, 0]
  B := !![2, 2; 2, -2]
  ν := ![2, 0]
  z _ := regularShape
  f := ![1, 1]
  f'' := ![0, 0]
  attached := attached_turnedQuads
  z_ne _ := ⟨Complex.exp_ne_zero _, regularShape_ne_one⟩
  equation i := by
    have h3 := regularShape_pow_three
    have hne : regularShape ≠ 0 := Complex.exp_ne_zero _
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_regularShape] <;>
      simp [zpow_ofNat, hne]
    linear_combination (regularShape ^ 3 - 1) * h3
  flattening := by decide

end ComplementaryLemmas.KnotResurgence

end

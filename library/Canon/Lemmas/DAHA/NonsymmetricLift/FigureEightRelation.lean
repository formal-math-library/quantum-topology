/-
A combination of threaded curves of the boundary torus that kills the coloured Jones function of
the figure-eight knot.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.CrossedModule
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightModel
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightSpan

/-!
# A relation among the peripheral translates of the figure-eight sequence

The symmetrised monomials of longitude degree at most two applied to the coloured Jones function
of the figure-eight knot satisfy a relation whose Newton polygon has the vertices `±(3, 2)`,
`±(-3, 2)`, `±(7, 1)`, `±(-7, 1)`, with signed powers of the parameter as corner coefficients.

## Main results

* `DAHA.RankOne.FigureEight.relationElement`: the element of the symmetric part of the torus.
* `DAHA.RankOne.FigureEight.crossedHom_relationElement`: it kills the sequence.
-/

open Skein
open scoped LaurentPolynomial

noncomputable section

namespace DAHA.RankOne.FigureEight

section Element

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The terms of the relation without `±(7, 1)`. -/
def relationTail : List (R × (ℤ × ℤ)) :=
  let p : ℤ → R := fun e => ((A ^ e : Rˣ) : R)
  [(-p (-12) - p (-8) + p (-4) - p 4 + p 8 + p 12, (1, 0)),
    (-p (-12) + p (-8) - p 8 + p 12, (3, 0)),
    (p (-12) - p (-4) + p 4 - p 12, (5, 0)),
    (-p (-5), (-7, 1)), (p (-7) - p 9, (-5, 1)), (p (-9) - p 7, (5, 1)),
    (p (-13) + p (-9) + p 3 + p 7, (-3, 1)), (-p (-7) - p (-3) - p 9 - p 13, (3, 1)),
    (p (-15) + p 1 + p 5 - p 9 + p 17, (-1, 1)),
    (-p (-17) + p (-9) - p (-5) - p (-1) - p 15, (1, 1)),
    (-p (-14), (-3, 2)), (-p 2, (-1, 2)), (p (-2), (1, 2)), (p 14, (3, 2))]

/-- All terms of the relation. -/
def relationTerms : List (R × (ℤ × ℤ)) :=
  (((A ^ (5 : ℤ) : Rˣ) : R), (7, 1)) :: relationTail A

/-- The element of the symmetric part of the quantum torus. -/
def relationElement : QuantumTorus.symmetricSubalgebra A detForm :=
  ((relationTerms A).map fun cv => cv.1 • QuantumTorus.threaded A detForm cv.2).sum

end Element

variable {R : Type*} [CommRing R] {F : Type*} [Field F] [Algebra R F] {q : Rˣ}
  (hQ : ∀ m : ℤ, m ≠ 0 → param F q ^ m ≠ 1)

include hQ

/-- **The relation kills the coloured Jones function of the figure-eight knot.** -/
theorem crossedHom_relationElement :
    (seqRep F q).crossedHom
      (ofTorus q (relationElement q : QuantumTorus R q detForm)) (empty (param F q)) = 0 := by
  funext n
  have hu : ∀ m, empty (param F q) (-m) = -empty (param F q) m :=
    QHolonomic.figureEightSeq_neg _
  have hv : ∀ m, extra (param F q) (-m) = -extra (param F q) m := extra_neg hQ
  have hp : ∀ m k, unknot (param F q) m = unknot (param F q) k := fun _ _ => rfl
  have a1 := Y_empty hQ n
  have a2 := Y_extra hQ n
  have a3 := Y_empty hQ (n - 1)
  have b1 := Y_empty hQ (-n)
  have b2 := Y_extra hQ (-n)
  have b3 := Y_empty hQ (-n - 1)
  simp only [show -n - 1 = -(n + 1) by ring, show -(n + 1) - 1 = -(n + 2) by ring,
    show n - 1 - 1 = n - 2 by ring, hu, hv, hp (-n) n, hp (n - 1) n, hp (-(n + 1)) n,
    eval_coeffA, eval_coeffA', eval_coeffB, neg_neg] at a1 a2 a3 b1 b2 b3
  have y1 : (seqPoint F (param F q) (n - 1) : F) =
      (seqPoint F (param F q) n : F) / (param F q : F) ^ 2 := by
    rw [seqPoint_val, seqPoint_val, show 2 * (n - 1) = 2 * n + -2 by ring, zpow_add]
    simp [div_eq_mul_inv, zpow_neg]
  have y2 : (seqPoint F (param F q) (n + 1) : F) =
      (seqPoint F (param F q) n : F) * (param F q : F) ^ 2 := by
    rw [seqPoint_val, seqPoint_val, show 2 * (n + 1) = 2 * n + 2 by ring, zpow_add]
    simp
  simp only [seqPoint_neg, Units.val_inv_eq_inv_val, y1, y2] at a1 a2 a3 b1 b2 b3
  simp only [relationElement, relationTerms, relationTail, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, map_add, map_smul, add_zero, AddMemClass.coe_add,
    SetLike.val_smul, TorusRep.crossedHom_threaded, LinearMap.add_apply, LinearMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, seqRep_symm_apply, Pi.zero_apply]
  simp only [Algebra.smul_def, map_add, map_sub, map_neg, ← seqPoint_param q n,
    Units.val_zpow_eq_zpow_val]
  have hpow : ∀ e : ℤ, algebraMap R F ((q ^ e : Rˣ) : R) = (param F q : F) ^ e := fun e => by
    rw [← Units.val_zpow_eq_zpow_val, param, ← map_zpow]
    rfl
  simp only [hpow]
  have hX : (seqPoint F (param F q) n : F) ≠ 0 := Units.ne_zero _
  have hP : (param F q : F) ≠ 0 := Units.ne_zero _
  generalize (seqPoint F (param F q) n : F) = x at *
  generalize (param F q : F) = t at *
  rw [neg_eq_iff_eq_neg] at a1 a2 a3
  rw [b3, b1, b2, a3, a1, a2]
  norm_num [zpow_neg, zpow_natCast, zpow_ofNat]
  field_simp
  ring

end DAHA.RankOne.FigureEight

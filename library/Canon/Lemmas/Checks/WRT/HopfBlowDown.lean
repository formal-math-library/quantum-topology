/-
The Hopf link with a framing `±1` on one component.
-/
import Canon.Lemmas.Checks.WRT.Encircling
import Canon.Lemmas.Kirby.HopfDiagram
import Canon.Lemmas.FurtherNotions.PlumbingWRT.SurgerySum
import Canon.Lemmas.WRT.WittenValue

/-!
# Blowing down one component of the Hopf link

The coloured sum of the Hopf link with the framings `p` and `ε = ±1` is, by formula (11.3) of
Habiro (habiro-unified-wrt p. 37), the product of the sums of the unknots with the framings `ε` and
`p - ε`.  The linking matrix is congruent to the diagonal matrix with the entries `p - ε` and `ε`,
so the surgery formula gives the number of the unknot with framing `p - ε`.

## Main results

* `Checks.WRT.colouredSum_hopf`: the coloured sum.
* `Checks.WRT.diagramInvariant_hopf`: the number given by the surgery formula.
-/

open Polynomial Finset WRT
open scoped Manifold Matrix

namespace Checks.WRT

variable {K : Type*} [Field K] {r : ℕ}

/-- **The sum of the Hopf link with a framing `±1` on one component.**  On the standard code of the
Hopf link with the framings `w`, where `w 1 = -ε = ±1`, the coloured sum is the product of the sums
of the unknots with the framings `-ε` and `w 0 + ε`. -/
theorem colouredSum_hopf (A : Kˣ) (hA : IsPrimitiveRoot (A : K) (4 * r)) (hr : 2 ≤ r)
    (hL : Plumbing.IsChainedLink (SimpleGraph.starGraph (0 : Fin 2)) Kirby.complexHopf)
    {w : Fin 2 → ℤ} {ε : ℤˣ} (hw : w 1 = -ε) :
    colouredSum A (range (r - 1)) LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
        (fun c => w (Kirby.hopfLabel c)) =
      colouredStabilizer A (range (r - 1)) (-ε) *
        colouredStabilizer A (range (r - 1)) (w 0 + ε) := by
  classical
  let e : LinkPoly.HomflyExample.hopf.Component ≃ Fin 2 :=
    Equiv.ofBijective Kirby.hopfLabel Kirby.hopfLabel_bijective
  have hn : ∀ v : Fin 2, ((SimpleGraph.starGraph (0 : Fin 2)).neighborSet v).ncard = 1 := by
    intro v
    rw [Set.ncard_eq_one]
    refine ⟨1 - v, ?_⟩
    ext u
    fin_cases v <;> fin_cases u <;> simp [SimpleGraph.starGraph]
  rw [FurtherNotions.PlumbingWRT.colouredSum_eq_sum A _ (w := w)
      (f := fun c => w (Kirby.hopfLabel c)) e fun c => rfl,
    ← Finset.sum_equiv (finTwoArrowEquiv ℕ).symm (s := range (r - 1) ×ˢ range (r - 1))
      (f := fun x => FurtherNotions.PlumbingWRT.unknotValue A x.1 *
        FurtherNotions.PlumbingWRT.unknotValue A x.2 * (((twistFactor A x.1 ^ w 0 : Kˣ) : K) *
          ((twistFactor A x.2 ^ w 1 : Kˣ) : K) * (FurtherNotions.PlumbingWRT.unknotValue A x.1 *
            FurtherNotions.PlumbingWRT.ringValue A x.1 x.2)))
      (fun x => by
        rw [Fintype.mem_piFinset, Fin.forall_fin_two, mem_product]
        rfl) fun x _ => ?_, sum_product,
    colouredStabilizer_eq_sum A _ (w 0 + ε), mul_sum]
  · refine sum_congr rfl fun i hi => ?_
    have h := eval_twistedColor_mul A hA hr ε i
    have hδ : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = -((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ) := by
      rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    simp only [twistedColor, eval_finsetSum, eval_mul, eval_C, hδ] at h
    rw [zpow_add, Units.val_mul, hw]
    refine Eq.trans ?_ ((congrArg (FurtherNotions.PlumbingWRT.unknotValue A i *
      ((twistFactor A i ^ w 0 : Kˣ) : K) * ·) h).trans ?_)
    · rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [FurtherNotions.PlumbingWRT.ringValue, neg_add']
      simp only [FurtherNotions.PlumbingWRT.unknotValue, mul_add, mul_one]
      ring
    · rw [FurtherNotions.PlumbingWRT.unknotValue]
      ring
  · have h := FurtherNotions.PlumbingWRT.multiBracketAt_mul_prod_of_isChainedLink A hL
      Kirby.isotopic_complexHopf_flatHopf Kirby.flatHopfDiagram_isProjectionOf Kirby.isMarking_hopf
      (e := e) Kirby.hopfLabel_componentOf w ((finTwoArrowEquiv ℕ).symm x)
    simp only [hn, pow_one] at h
    refine Eq.trans ?_ (h.symm.trans (mul_comm _ _))
    simp only [Fin.prod_univ_two, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, lt_self_iff_false, false_and, if_false,
      zero_lt_one, SimpleGraph.starGraph_adj, ne_eq, zero_ne_one, not_false_eq_true, true_or,
      and_self, if_true, not_lt_zero, mul_one, one_mul]
    ring

/-- The linking matrix of the Hopf link with the framings `w`, where `w 1 = -ε = ±1`, has the
indices of inertia of the diagonal matrix with the entries `w 0 + ε` and `-ε`. -/
theorem inertia_hopf {w : Fin 2 → ℤ} {ε : ℤˣ} (hw : w 1 = -ε) :
    ((framedLinkingMatrix LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
        fun c => w (Kirby.hopfLabel c)).map (Int.cast : ℤ → ℝ)).posInertia =
        (if 0 < w 0 + ε then 1 else 0) + (if 0 < -(ε : ℤ) then 1 else 0) ∧
      ((framedLinkingMatrix LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
        fun c => w (Kirby.hopfLabel c)).map (Int.cast : ℤ → ℝ)).negInertia =
        (if w 0 + ε < 0 then 1 else 0) + (if -(ε : ℤ) < 0 then 1 else 0) := by
  let e : LinkPoly.HomflyExample.hopf.Component ≃ Fin 2 :=
    Equiv.ofBijective Kirby.hopfLabel Kirby.hopfLabel_bijective
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -((ε : ℤ) : ℝ), 1]
  let d : Fin 2 → ℝ := ![((w 0 + ε : ℤ) : ℝ), ((-ε : ℤ) : ℝ)]
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
  have hM : (framedLinkingMatrix LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
      fun c => w (Kirby.hopfLabel c)).map (Int.cast : ℤ → ℝ) =
        (Pᵀ * Matrix.diagonal d * P).submatrix e e := by
    ext a b
    obtain ⟨i, rfl⟩ := e.symm.surjective a
    obtain ⟨j, rfl⟩ := e.symm.surjective b
    have h1 : Kirby.hopfLabel (e.symm i) = i := e.apply_symm_apply i
    have h2 : framedLinkingMatrix LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
        (fun c => w (Kirby.hopfLabel c)) (e.symm i) (e.symm j) = if i = j then w i else 1 := by
      simp only [framedLinkingMatrix, Matrix.of_apply, Kirby.linking_flatHopfOrientation,
        e.symm.injective.eq_iff, h1]
      split_ifs <;> rfl
    rw [Matrix.submatrix_apply, e.apply_symm_apply, e.apply_symm_apply, Matrix.map_apply, h2]
    fin_cases i <;> fin_cases j <;>
      simp [P, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, hw]
    exacts [by linear_combination ((ε : ℤ) : ℝ) * hε, hε.symm, hε.symm]
  have hdet : IsUnit P.det := by simp [P]
  have hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  rw [hM, Matrix.posInertia_submatrix_equiv, Matrix.negInertia_submatrix_equiv,
    hD.posInertia_congr P hdet, hD.negInertia_congr P hdet, Matrix.posInertia_diagonal,
    Matrix.negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype, card_filter,
    card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pos, Int.cast_lt_zero, and_self]

/-- **Blowing down one component of the Hopf link.**  At a primitive `4r`-th root of unity, `r ≥ 2`,
the surgery formula gives on the Hopf link with the framings `w`, where `w 1 = -ε = ±1`, the number
of the unknot with framing `w 0 + ε`. -/
theorem diagramInvariant_hopf (A : Kˣ) (hA : IsPrimitiveRoot (A : K) (4 * r)) (hr : 2 ≤ r)
    (hL : Plumbing.IsChainedLink (SimpleGraph.starGraph (0 : Fin 2)) Kirby.complexHopf)
    {w : Fin 2 → ℤ} {ε : ℤˣ} (hw : w 1 = -ε) {D : Diagram.PD} (o : D.Orientation)
    {f : D.Component → ℤ} (h0 : D.numCrossings = 0) (h1 : D.loops = 1) (hf : ∀ c, f c = w 0 + ε) :
    diagramInvariant A r LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation
        (fun c => w (Kirby.hopfLabel c)) = diagramInvariant A r D o f := by
  have hp := colouredStabilizer_one_ne_zero A hr hA
  have hn := colouredStabilizer_neg_one_ne_zero A hr hA
  rw [diagramInvariant_of_ne_one A (by omega), colouredSum_hopf A hA hr hL hw, (inertia_hopf hw).1,
    (inertia_hopf hw).2, diagramInvariant_of_loops_eq_one A r D o f h0 h1 _ hf (by omega), pow_add,
    pow_add]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, Left.neg_pos_iff, Left.neg_neg_iff, zero_lt_one, if_true, pow_one,
      show ¬ (1 : ℤ) < 0 by decide, if_false, pow_zero, mul_one]
    field_simp
  · simp only [Units.val_neg, Units.val_one, neg_neg, zero_lt_one, if_true, pow_one,
      show ¬ (1 : ℤ) < 0 by decide, if_false, pow_zero, mul_one]
    field_simp

end Checks.WRT

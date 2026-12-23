import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.BarNatan.JonesTriangle
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance

/-!
# The Jones polynomial of a tangle diagram without ends

A tangle diagram without ends is a link diagram, and its Jones polynomial in the skein module is
that of the link diagram.

## Main results

* `BarNatan.OrientedTangleDiagram.jones_eq_unnormalizedJones_smul`: the Jones polynomial of a
  diagram without ends is the unnormalized Jones polynomial of its code.
* `BarNatan.OrientedTangleDiagram.jones_eq_eval₂_jones_smul`: it is the Jones polynomial `V`, with
  `-q` in the place of `t ^ (1 / 2)`, times the value `q + q⁻¹` of a circle.
-/

open LaurentPolynomial

namespace BarNatan

/-- A smoothing with `n` loops more than `O` and the same arcs is `(q + q⁻¹) ^ n` times `O`. -/
theorem SkeinModule.mk_eq_pow_smul_mk {k : ℕ} {O O' : Smoothing k} (hp : O'.pair = O.pair) {n : ℕ}
    (hc : Fintype.card O'.Loop = Fintype.card O.Loop + n) :
    mk O' = (T 1 + T (-1) : ℤ[T;T⁻¹]) ^ n • mk O := by
  induction n generalizing O' with
  | zero => rw [pow_zero, one_smul, mk_eq_mk_of_pair_eq hp hc]
  | succ n ih =>
    let P : Smoothing k := ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing,
      Fin (Fintype.card O.Loop + n)⟩
    have hP : Fintype.card P.Loop = Fintype.card O.Loop + n := Fintype.card_fin _
    rw [mk_eq_smul_mk_of_card_eq_succ (O := P) hp (by rw [hc, hP, add_assoc]),
      ih (O' := P) rfl hP, smul_smul, pow_succ']

namespace OrientedTangleDiagram

variable (D : OrientedTangleDiagram []) {O : Smoothing 0}

/-- **The Jones polynomial of a diagram without ends** is the unnormalized Jones polynomial of its
link diagram, times the class of the empty smoothing. -/
theorem jones_eq_unnormalizedJones_smul (hO : IsEmpty O.Loop) :
    D.jones = LinkPoly.unnormalizedJones (toCode D).1 (toCode D).2 • SkeinModule.mk O := by
  obtain ⟨L, -⟩ := D.exists_labelEquiv
  have hL (t : (toPD D).State) : Fintype.card (D.smoothing t).Loop = (toPD D).numCircles t := by
    have h := Fintype.card_congr (L t)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_finset] at h
    exact (Nat.pow_right_injective le_rfl h).symm.trans ((toPD D).card_circle t)
  have hO' : Fintype.card O.Loop = 0 := Fintype.card_eq_zero
  have hs (c : D.Crossing) : D.sign c ≠ 1 ↔ D.sign c = -1 := by
    unfold OrientedTangleDiagram.sign
    split_ifs <;> decide
  have hw (t : D.State) : ∏ c, jonesWeight (D.sign c) (t c) =
      (-1) ^ D.numNegative * T 1 ^ D.numPositive * T (-1) ^ (2 * D.numNegative) *
        (-T 1) ^ (Finset.univ.filter fun c => t c = true).card := by
    have h (c : D.Crossing) : jonesWeight (D.sign c) (t c) =
        (if D.sign c = 1 then T 1 else -T (-2)) * if t c = true then -T 1 else 1 := by
      rw [jonesWeight_eq_jonesNorm_mul _ true, jonesNorm, jonesRel, beq_true]
    rw [Finset.prod_congr rfl fun c _ => h c, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_congr fun c _ => hs c,
      neg_pow (T (-2) : ℤ[T;T⁻¹]), pow_mul, T_pow (-1) 2]
    change T 1 ^ D.numPositive * ((-1) ^ D.numNegative * T (-2) ^ D.numNegative) * _ =
      (-1) ^ D.numNegative * T 1 ^ D.numPositive * T (-2) ^ D.numNegative * _
    ring
  rw [LinkPoly.unnormalizedJones, LinkPoly.unnormalizedJonesAt, LinkPoly.qBracketAt,
    Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [SkeinModule.mk_eq_pow_smul_mk (O := O) (funext fun i => i.elim0)
    ((hL t).trans (by rw [hO', zero_add])), smul_smul, hw, mul_assoc, ← D.numNegative_toPD,
    ← D.numPositive_toPD, LinkPoly.unit_T_inv, IsUnit.unit_spec]
  rfl

/-- The Jones polynomial of a diagram without ends, in terms of the Jones polynomial `V` of its link
diagram: `-q` is put for `t ^ (1 / 2)`, and a circle is worth `q + q⁻¹`. -/
theorem jones_eq_eval₂_jones_smul (hO : IsEmpty O.Loop) (h : 0 < D.numCrossings ∨ 0 < D.arcs.loops)
    {u : ℤ[T;T⁻¹]ˣ} (hu : (u : ℤ[T;T⁻¹]) = -T 1) :
    D.jones = ((T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u
      (LinkPoly.jones (toCode D).1 (toCode D).2)) • SkeinModule.mk O := by
  rw [D.jones_eq_unnormalizedJones_smul hO,
    LinkPoly.unnormalizedJones_eq_mul_eval₂_jones _ _ h u hu]

end OrientedTangleDiagram

end BarNatan

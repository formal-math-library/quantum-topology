/-
Coloured Jones polynomials of diagrams in the two parts of the library.
-/
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.QDegree
import Canon.Lemmas.LinkPoly.JonesParity

/-!
# Coloured Jones polynomials of diagrams in the two parts of the library

Both parts of the library combine the brackets of blackboard cables with Chebyshev coefficients and a power
of `A` given by the writhe. For a code `P` of ours and a code `E` of theirs with the same writhe
and the same brackets of cables (`LinkPoly.CableBracketsAgree`) the coloured Jones polynomials
differ by the sign `(-1) ^ ((n - 1) (k + 1))`, `k` the number of components, so they are equal
for knots; the reduced polynomials and their degrees in `q` then agree too.

## Main results

* `LinkPoly.CableBracketsAgree.coloredJones_eq`: the comparison for links and a colour `n ≥ 1`.
* `LinkPoly.CableBracketsAgree.coloredJones_eq_of_knot`,
  `LinkPoly.CableBracketsAgree.coloredJonesRatio_eq_of_knot`: equality for knots.
* `LinkPoly.coloredJones_ne_zero_of_knot`: no colour `n ≥ 1` gives zero on a knot diagram.
* `LinkPoly.CableBracketsAgree.maxQDegree_coloredJonesRatio_eq`,
  `LinkPoly.CableBracketsAgree.minQDegree_coloredJonesRatio_eq`: the extreme powers of `q` agree.
* `LinkPoly.coloredJones_toLinkDiagram`: the case of a knot code and its translation.
-/

open LaurentPolynomial

namespace LinkPoly

open Diagram

variable {P : PD} {o : P.Orientation} {E : Canon.LinkDiagram}
  {e : P.Component ≃ E.Component}

/-- The value `[n]` of the round circle in the two parts of the library. -/
theorem bracketQInt_eq_coloredJones_roundCircle (n : ℕ) :
    Canon.bracketQInt n = coloredJones roundCircle roundCircleOrientation n := by
  rw [coloredJones_roundCircle, Canon.bracketQInt, Canon.qInt, if_pos (Int.natCast_nonneg n),
    Canon.qNat, Int.natAbs_natCast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinkPoly.val_unit_T_zpow]
  congr 1
  ring

/-- A knot diagram has the coloured Jones polynomial zero in the colour `0`. -/
theorem coloredJones_zero_of_knot (D : PD) (o : D.Orientation)
    (hD : Fintype.card D.Component = 1) : coloredJones D o 0 = 0 := by
  have hne : Nonempty D.Component := Fintype.card_pos_iff.1 (hD ▸ one_pos)
  obtain ⟨i⟩ := hne
  have h0 : Fintype.piFinset (fun _ : D.Component => (∅ : Finset ℕ)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun m hm => by
      simpa using Fintype.mem_piFinset.1 hm i
  simp [coloredJones, coloredJonesAt_eq_multiBracketAt, multiBracketAt, h0]

/-- With equal writhes and equal brackets of cables the coloured Jones polynomial of ours is
`(-1) ^ ((n - 1) (k + 1))` times theirs, `k` the number of components. -/
theorem CableBracketsAgree.coloredJones_eq (h : CableBracketsAgree P E e)
    (hw : P.writhe o = E.writhe) {n : ℕ} (hn : 1 ≤ n) :
    coloredJones P o n =
      C ((((n : ℤ) - 1) * (Fintype.card P.Component + 1)).negOnePow : ℤ) *
        E.coloredJones n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [coloredJones, coloredJonesAt_eq_multiBracketAt, Canon.LinkDiagram.coloredJones, ← hw,
    h.multiBracketAt_chebyshev _ fun _ => (((N + 1 : ℕ) : ℤ) - 1), eval₂_T_one_eq_self,
    ← mul_assoc, ← mul_assoc, ← map_mul]
  congr 1
  have hsq : (((N + 1) ^ 2 - 1 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    ring
  have hT : ((((isUnit_T (R := ℤ) 1).unit⁻¹ ^ ((N + 1) ^ 2 - 1)) ^ P.writhe o : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = T (-((((N + 1 : ℕ) : ℤ) ^ 2 - 1) * P.writhe o)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_mul, hsq, val_unit_T_zpow]
    congr 1
    ring
  have hs : ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (N + 1 - 1)) ^ P.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      (-1) ^ ((N + 1 - 1) * Fintype.card P.Component) =
        C ((((((N + 1 : ℕ) : ℤ) - 1) * (Fintype.card P.Component + 1)).negOnePow : ℤ) *
          (((((N + 1 : ℕ) : ℤ) - 1) * (1 + P.writhe o)).negOnePow : ℤ)) := by
    have hz : ∀ z : ℤ, (((-1 : ℤ[T;T⁻¹]ˣ) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        C (z.negOnePow : ℤ) := by
      intro z
      rcases Int.even_or_odd z with hz | hz
      · simp [hz.neg_one_zpow, Int.negOnePow_even z hz]
      · simp [hz.neg_one_zpow, Int.negOnePow_odd z hz]
    have hp : ∀ k : ℕ, (-1 : ℤ[T;T⁻¹]) ^ k = C ((k : ℤ).negOnePow : ℤ) := fun k => by
      rw [← hz, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [← zpow_natCast, ← zpow_mul, hz, hp, ← map_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Units.val_mul, ← Int.negOnePow_add]
    congr 2
    rw [Int.negOnePow_eq_iff]
    refine ⟨-(N : ℤ), ?_⟩
    push_cast [Nat.add_sub_cancel]
    ring
  rw [mul_zpow, Units.val_mul, hT, mul_right_comm, hs]

/-- For knots the coloured Jones polynomials agree in every colour. -/
theorem CableBracketsAgree.coloredJones_eq_of_knot (h : CableBracketsAgree P E e)
    (hw : P.writhe o = E.writhe) (hP : Fintype.card P.Component = 1) (n : ℕ) :
    coloredJones P o n = E.coloredJones n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i⟩ : Nonempty E.Component :=
      (Fintype.card_pos_iff.1 (hP ▸ one_pos) : Nonempty P.Component).map e
    have h0 : E.coloredBracket (fun _ => (-1 : ℤ)) = 0 := by
      have he : Fintype.piFinset (fun _ : E.Component => (∅ : Finset ℕ)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun m hm => by
          simpa using Fintype.mem_piFinset.1 hm i
      simp [Canon.LinkDiagram.coloredBracket, Canon.LinkDiagram.decoratedBracket, he]
    rw [coloredJones_zero_of_knot P o hP, Canon.LinkDiagram.coloredJones]
    simp [h0]
  · rw [h.coloredJones_eq hw hn, hP, Int.negOnePow_even _ ⟨(n : ℤ) - 1, by push_cast; ring⟩]
    simp

/-- For knots the reduced coloured Jones polynomials agree in every colour. -/
theorem CableBracketsAgree.coloredJonesRatio_eq_of_knot (h : CableBracketsAgree P E e)
    (hw : P.writhe o = E.writhe) (hP : Fintype.card P.Component = 1) (n : ℕ) :
    coloredJonesRatio P o n = E.reducedColoredJones n := by
  rw [coloredJonesRatio, Canon.LinkDiagram.reducedColoredJones, h.coloredJones_eq_of_knot hw hP,
    intLaurentToRatFunc_eq_toRatFunc, bracketQInt_eq_coloredJones_roundCircle]

/-- The coloured Jones polynomial of a knot diagram vanishes in no colour `n ≥ 1`. -/
theorem coloredJones_ne_zero_of_knot (D : PD) (o : D.Orientation)
    (hD : Fintype.card D.Component = 1) {n : ℕ} (hn : 1 ≤ n) : coloredJones D o n ≠ 0 := by
  have h1 : D.numComponentsB = 1 := D.card_component ▸ hD
  have hM := multiBracket_chebyshevS_ne_zero D (n - 1) h1 fun k => by
    rw [D.numComponents_cable_const, h1, mul_one]
  rw [show (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 by omega] at hM
  obtain ⟨s, hs, hJ⟩ := coloredJones_eq_sign_mul_T_mul_multiBracket D o hn
  rw [hJ]
  have hT : ∀ {x : ℤ[T;T⁻¹]}, T (-((n : ℤ) ^ 2 - 1) * D.writhe o) * x = 0 ↔ x = 0 :=
    (isUnit_T _).mul_right_eq_zero
  rcases hs with rfl | rfl
  · rw [one_mul, Ne, hT]
    exact hM
  · rw [neg_one_mul, Ne, neg_eq_zero, hT]
    exact hM

/-- For knots the highest powers of `q` of the reduced coloured Jones polynomials agree. -/
theorem CableBracketsAgree.maxQDegree_coloredJonesRatio_eq (h : CableBracketsAgree P E e)
    (hw : P.writhe o = E.writhe) (hP : Fintype.card P.Component = 1) (n : ℕ) :
    maxQDegree (coloredJonesRatio P o n) = E.reducedColoredJonesMaxDegree n := by
  rw [Canon.LinkDiagram.reducedColoredJonesMaxDegree, ← h.coloredJones_eq_of_knot hw hP,
    bracketQInt_eq_coloredJones_roundCircle, ← maxQDegree_toRatFunc_eq, ← maxQDegree_toRatFunc_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coloredJonesRatio_zero, coloredJones_zero_of_knot P o hP, coloredJones_roundCircle,
      maxQDegree_zero]
  · rw [coloredJonesRatio, maxQDegree_div (toRatFunc_ne_zero
      (coloredJones_ne_zero_of_knot P o hP hn))]
    rw [coloredJones_roundCircle]
    exact (qDegree_toRatFunc_sum_range_T n hn).1

/-- For knots the lowest powers of `q` of the reduced coloured Jones polynomials agree. -/
theorem CableBracketsAgree.minQDegree_coloredJonesRatio_eq (h : CableBracketsAgree P E e)
    (hw : P.writhe o = E.writhe) (hP : Fintype.card P.Component = 1) (n : ℕ) :
    minQDegree (coloredJonesRatio P o n) = E.reducedColoredJonesMinDegree n := by
  rw [Canon.LinkDiagram.reducedColoredJonesMinDegree, ← h.coloredJones_eq_of_knot hw hP,
    bracketQInt_eq_coloredJones_roundCircle, ← minQDegree_toRatFunc_eq, ← minQDegree_toRatFunc_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coloredJonesRatio_zero, coloredJones_zero_of_knot P o hP, coloredJones_roundCircle,
      minQDegree_zero]
  · rw [coloredJonesRatio, minQDegree_div (toRatFunc_ne_zero
      (coloredJones_ne_zero_of_knot P o hP hn))]
    rw [coloredJones_roundCircle]
    exact (qDegree_toRatFunc_sum_range_T n hn).1

/-- The translation of a knot code has the same coloured Jones polynomials. -/
theorem coloredJones_toLinkDiagram (P : PD) (o : P.Orientation)
    (hP : Fintype.card P.Component = 1) (n : ℕ) :
    (P.toLinkDiagram o).coloredJones n = coloredJones P o n :=
  ((cableBracketsAgree_toLinkDiagram P o).coloredJones_eq_of_knot
    (P.writhe_toLinkDiagram o).symm hP n).symm

end LinkPoly

/-
The six curves of the standard surface of genus two.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.PantsFamily
import Canon.Bridge.Proofs.Skein.GenusTwo.CurveParity
import Canon.Bridge.Proofs.Skein.GenusTwo.Parity
import Canon.Bridge.Proofs.Skein.GenusTwo.RingCrossing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTwist.ArcDisc
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar

/-!
# Six curves on the standard surface of genus two

The curves across the two holes and the curve between them are three meridians, a pants
decomposition whose crossings give the signs round the holes.  Three circles of the upper sheet
are parallels of the rings round the holes, chosen so that the three twists fix all of them.

## Main definitions

* `Canon.StandardSurface.meridians`, `Canon.StandardSurface.upperCircle`: the six curves.

## Main results

* `Canon.StandardSurface.crossing_meridians_upperCircle`,
  `Canon.StandardSurface.isPantsDecomposition_meridians`,
  `Canon.StandardSurface.collarSigns_eq_iff`
* `Canon.StandardSurface.twist_upperCircle`, `Canon.StandardSurface.twist_meridian`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

/-- The curve between the two holes. -/
def middleMeridian : SimpleClosedCurve (𝓡 2) (Surface 2) :=
  (exists_gapCurve (g := 2) (k := 0) one_lt_two).choose

/-- The points of the curve between the holes. -/
theorem range_middleMeridian : middleMeridian.range = gapSet 2 0 :=
  (exists_gapCurve (g := 2) (k := 0) one_lt_two).choose_spec.1

/-- The three meridians, numbered by the circle each of them misses. -/
def meridian : Fin 3 → SimpleClosedCurve (𝓡 2) (Surface 2) :=
  ![arcCurve 2 true two_pos, middleMeridian, arcCurve 2 true one_lt_two]

/-- The three circles of the upper sheet: round the second hole, round both and round the first. -/
def upperCircle : Fin 3 → SimpleClosedCurve (𝓡 2) (Surface 2) :=
  ![(isAnnularBand_twistRing (i := 1) (j := 2) one_lt_two le_rfl).parallel (-(1 / 2)),
    (isAnnularBand_twistRing (i := 0) (j := 2) two_pos le_rfl).parallel (1 / 2),
    (isAnnularBand_twistRing (i := 0) (j := 1) one_pos one_le_two).parallel (-(1 / 2))]

/-- The points of the circles. -/
theorem range_upperCircle (k : Fin 3) : (upperCircle k).range =
    {p | 0 < incl p 2 ∧ (incl p 0 - ![6, 9 / 2, 3] k) ^ 2 + incl p 1 ^ 2 =
      ![5 / 4, 13 / 4, 5 / 4] k ^ 2} := by
  fin_cases k <;>
  · simp only [upperCircle, Fin.mk_one, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [range_parallel_twistRing (by norm_num) (by norm_num)]
    first | rw [(twistRadius_half _ _).1] | rw [(twistRadius_half _ _).2]
    simp [sqDist, plane, innerRadius, outerRadius, centreBetween]
    norm_num

/-- The circles are disjoint. -/
theorem disjoint_upperCircle : Pairwise fun i j =>
    Disjoint (upperCircle i).range (upperCircle j).range := by
  intro i j hij
  rw [range_upperCircle, range_upperCircle]
  refine disjoint_left.2 fun p ⟨_, h1⟩ ⟨_, h2⟩ => ?_
  fin_cases i <;> fin_cases j <;> simp at hij h1 h2 <;>
    nlinarith [sq_nonneg (incl p 1)]

/-- **A meridian misses its circle and crosses the two others once.** -/
theorem crossing_meridians_upperCircle (k : Fin 3) :
    Disjoint (meridian k).range (upperCircle k).range ∧
      ∀ i, i ≠ k → (upperCircle i).IsTransverse (meridian k) ∧
        ((upperCircle i).range ∩ (meridian k).range).ncard = 1 := by
  have hm := range_middleMeridian
  refine ⟨?_, fun i hik => ?_⟩
  · fin_cases k
    · exact (disjoint_parallel_arcCurve (i := 1) (j := 2) one_lt_two le_rfl _ two_pos
        (.inl one_pos) true).symm
    · exact (disjoint_parallel_gapCurve (i := 0) (j := 2) two_pos le_rfl _ zero_ne_one
        (by decide) hm).symm
    · exact (disjoint_parallel_arcCurve (i := 0) (j := 1) one_pos one_le_two _ one_lt_two
        (.inr le_rfl) true).symm
  · fin_cases k <;> fin_cases i <;> simp at hik
    · exact crossing_parallel_arcCurve (i := 0) (j := 2) two_pos le_rfl _ le_rfl two_pos
    · exact crossing_parallel_arcCurve (i := 0) (j := 1) one_pos one_le_two _ le_rfl one_pos
    · exact crossing_parallel_gapCurve (i := 1) (j := 2) one_lt_two le_rfl _ (.inl rfl) hm
    · exact crossing_parallel_gapCurve (i := 0) (j := 1) one_pos one_le_two _ (.inr rfl) hm
    · exact crossing_parallel_arcCurve (i := 1) (j := 2) one_lt_two le_rfl _ le_rfl one_lt_two
    · exact crossing_parallel_arcCurve (i := 0) (j := 2) two_pos le_rfl _ zero_le_one one_lt_two

/-- The meridians are disjoint. -/
theorem disjoint_meridian : Pairwise fun i j => Disjoint (meridian i).range (meridian j).range := by
  intro i j hij
  refine disjoint_left.2 fun p hi hj => ?_
  have h : ∀ l, p ∈ (meridian l).range →
      incl p 0 ∈ ![Icc (3 : ℝ) 3, Icc 4 5, Icc 6 6] l := fun l hl => by
    fin_cases l
    · simpa [holeAbscissa] using (arcCurve_coord two_pos hl).1
    · simpa [holeAbscissa, show (3 : ℝ) + 1 = 4 by norm_num, show (3 : ℝ) + 2 = 5 by norm_num]
        using (range_middleMeridian.subset hl).2
    · simpa [holeAbscissa, show (3 : ℝ) * (1 + 1) = 6 by norm_num]
        using (arcCurve_coord one_lt_two hl).1
  have hi' := h i hi
  have hj' := h j hj
  fin_cases i <;> fin_cases j <;> simp at hij hi' hj' <;> linarith

/-- The three meridians as a diagram. -/
def meridians : SimpleDiagram (𝓡 2) (Surface 2) where
  numComponents := 3
  component := meridian
  disjoint := disjoint_meridian
  not_boundsDisc k :=
    have h := ((crossing_meridians_upperCircle k).2 (k + 1) (by fin_cases k <;> decide))
    SimpleClosedCurve.not_boundsDisc_of_crossing (StandardCollar.orientation 2) h.1.symm
      (by rw [inter_comm]; exact h.2)

/-- **The meridians are a pants decomposition.** -/
theorem isPantsDecomposition_meridians : meridians.IsPantsDecomposition := by
  refine SimpleDiagram.IsPrimitive.isPantsDecomposition_of_le (g := 2) ?_
    (StandardCollar.orientation 2) (hasEulerChar_surface 2) (by simp [meridians]) le_rfl
  intro i j hij
  obtain ⟨ht, h1⟩ := (crossing_meridians_upperCircle i).2 j (Ne.symm hij)
  exact SimpleClosedCurve.not_coboundAnnulus_of_crossing (StandardCollar.orientation 2) ht.symm
    (by rw [inter_comm]; exact h1) (crossing_meridians_upperCircle j).1

/-- The meridians bound meridian discs. -/
theorem exists_isMeridianDisc_meridian (k : Fin 3) :
    ∃ d, IsMeridianDisc (StandardCollar.isBoundaryCollar 2) (meridian k) d := by
  fin_cases k
  · exact exists_isMeridianDisc_arcCurve true two_pos
  · exact (exists_gapCurve (g := 2) (k := 0) one_lt_two).choose_spec.2
  · exact exists_isMeridianDisc_arcCurve true one_lt_two

/-- **The signs round the holes and the parities of the crossings determine each other.** -/
theorem collarSigns_eq_iff {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface 2 × openUnitInterval)}
    (hL : L.IsTransverseFlat meridians) (hL' : L'.IsTransverseFlat meridians) :
    collarSigns (StandardCollar.collar 2) L = collarSigns (StandardCollar.collar 2) L' ↔
      ∀ i, Even (crossingNumbers meridians L i) ↔ Even (crossingNumbers meridians L' i) := by
  let q : Fin 2 → BHMVPlanar.Hole [2] := fun k => ⟨0, k⟩
  have hq : ∀ q' : BHMVPlanar.Hole [2], ∃ k, q k = q' := fun ⟨l, k⟩ => by
    obtain rfl : l = 0 := Fin.fin_one_eq_zero l
    exact ⟨k, rfl⟩
  have h0 : ∀ {M : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface 2 × openUnitInterval)},
      M.IsTransverseFlat meridians →
      (collarSigns (StandardCollar.collar 2) M (q 0) =
          (-1) ^ crossingNumbers meridians M (0 : Fin 3) ∧
        collarSigns (StandardCollar.collar 2) M (q 1) =
          (-1) ^ crossingNumbers meridians M (2 : Fin 3) ∧
        collarSigns (StandardCollar.collar 2) M (q 0) *
            collarSigns (StandardCollar.collar 2) M (q 1) =
          (-1) ^ crossingNumbers meridians M (1 : Fin 3)) := fun {M} hM =>
    ⟨collarSigns_eq_neg_one_pow_arcCurve two_pos (q 0) rfl hM.1 (hM.2 (0 : Fin 3)),
      collarSigns_eq_neg_one_pow_arcCurve one_lt_two (q 1) rfl hM.1 (hM.2 (2 : Fin 3)),
      collarSigns_mul_eq_neg_one_pow_gapCurve one_lt_two (q 0) (q 1) rfl rfl range_middleMeridian
        hM.1 (hM.2 (1 : Fin 3))⟩
  have hpow : ∀ {a b : ℕ}, (-1 : ℤˣ) ^ a = (-1) ^ b ↔ (Even a ↔ Even b) := fun {a b} => by
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
      simp [ha.neg_one_pow, hb.neg_one_pow, ha, hb, Nat.not_even_iff_odd.2]
  obtain ⟨a0, a2, a1⟩ := h0 hL
  obtain ⟨b0, b2, b1⟩ := h0 hL'
  constructor
  · intro h i
    rw [h] at a0 a2 a1
    fin_cases i
    · exact hpow.1 (a0.symm.trans b0)
    · exact hpow.1 (a1.symm.trans b1)
    · exact hpow.1 (a2.symm.trans b2)
  · intro h
    funext q'
    obtain ⟨k, rfl⟩ := hq q'
    fin_cases k
    · exact a0.trans ((hpow.2 (h (0 : Fin 3))).trans b0.symm)
    · exact a2.trans ((hpow.2 (h (2 : Fin 3))).trans b2.symm)

/-- **The three twists fix the three circles.** -/
theorem twist_upperCircle {i j : ℕ} (h : i < j) (hj : j ≤ 2) (n : ℤ) (k : Fin 3) (t : ℝ) :
    twist 2 h hj n (upperCircle k t) = upperCircle k t := by
  show twistMap 2 i j n _ = _
  refine twistMap_eq_self h n (.inr ?_)
  obtain ⟨-, hp⟩ := (range_upperCircle k).subset ⟨t, rfl⟩
  set p := upperCircle k t
  simp only [sqDist, plane, innerRadius, outerRadius, centreBetween]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
  · fin_cases k <;> simp at hp <;> norm_num
    · right; nlinarith [sq_nonneg (incl p 1)]
    · right; nlinarith [sq_nonneg (incl p 1)]
    · left; nlinarith [sq_nonneg (incl p 1)]
  · fin_cases k <;> simp at hp <;> norm_num
    · left; nlinarith [sq_nonneg (incl p 1)]
    · right; nlinarith [sq_nonneg (incl p 1)]
    · right; nlinarith [sq_nonneg (incl p 1)]
  · fin_cases k <;> simp at hp <;> norm_num
    · left; nlinarith [sq_nonneg (incl p 1)]
    · right; nlinarith [sq_nonneg (incl p 1)]
    · left; nlinarith [sq_nonneg (incl p 1)]

/-- **A twist fixes the meridian that its ring misses.** -/
theorem twist_meridian (n : ℤ) (t : ℝ) :
    twist 2 (i := 1) (j := 2) one_lt_two le_rfl n (meridian 0 t) = meridian 0 t ∧
      twist 2 (i := 0) (j := 2) two_pos le_rfl n (meridian 1 t) = meridian 1 t ∧
      twist 2 (i := 0) (j := 1) one_pos one_le_two n (meridian 2 t) = meridian 2 t := by
  refine ⟨twistMap_eq_self (i := 1) (j := 2) one_lt_two n (.inr ?_),
    twistMap_eq_self (i := 0) (j := 2) two_pos n (.inr ?_),
    twistMap_eq_self (i := 0) (j := 1) one_pos n (.inr ?_)⟩
  · have h := (arcCurve_coord (s := true) two_pos (p := meridian 0 t) ⟨t, rfl⟩).1
    right
    simp only [sqDist, plane, h, outerRadius, centreBetween, holeAbscissa]
    norm_num
    nlinarith [sq_nonneg (incl (meridian 0 t) 1)]
  · obtain ⟨hy, hx⟩ := range_middleMeridian.subset (show meridian 1 t ∈ middleMeridian.range from
      ⟨t, rfl⟩)
    left
    simp only [sqDist, plane, hy, innerRadius, centreBetween]
    simp [holeAbscissa] at hx
    norm_num
    nlinarith [hx.1, hx.2]
  · have h := (arcCurve_coord (s := true) one_lt_two (p := meridian 2 t) ⟨t, rfl⟩).1
    right
    simp only [sqDist, plane, h, outerRadius, centreBetween, holeAbscissa]
    norm_num
    nlinarith [sq_nonneg (incl (meridian 2 t) 1)]

end Canon.StandardSurface

end

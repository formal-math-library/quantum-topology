import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence

noncomputable section

namespace CoordinateFree.GPrespectrum.FurtherChecks

open OnePoint unitInterval Set

/-- The reparametrisation `g(r) = 4r(1 + |r|)/(1 + 2|r|)` of `ℝ` that carries the circle
coordinate `circleQuot` to the printed `t` of (3.1.32) is odd.
See more: Schwede, Global homotopy theory, (3.1.32), Construction 3.1.31.
Catalogue: ht-def-connecting-homomorphism-2. -/
theorem signReparam_neg (r : ℝ) :
    4 * -r * (1 + |-r|) / (1 + 2 * |-r|) = -(4 * r * (1 + |r|) / (1 + 2 * |r|)) := by
  rw [abs_neg]; ring

/-- The reparametrisation `g(r) = 4r(1 + |r|)/(1 + 2|r|)` of `ℝ` that carries the circle
coordinate `circleQuot` to the printed `t` of (3.1.32) is strictly increasing.
See more: Schwede, Global homotopy theory, (3.1.32), Construction 3.1.31.
Catalogue: ht-def-connecting-homomorphism-2. -/
theorem signReparam_strictMono :
    StrictMono fun r : ℝ => 4 * r * (1 + |r|) / (1 + 2 * |r|) := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun r => signReparam_neg r) ?_
  rintro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only [abs_of_nonneg hx, abs_of_nonneg hy]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hx hy, mul_pos (sub_pos.2 hxy) (add_pos_of_nonneg_of_pos hx
    (lt_of_le_of_lt hx hxy))]

/-- The sign dictionary: for `0 < x < 1` the circle coordinate `q(x) = circleQuot x` is a finite
point `r` of `S¹ = ℝ ∪ {∞}`, and the printed `t(x) = (2x - 1)/(x(1 - x))` of (3.1.32) equals
`g(r) = 4r(1 + |r|)/(1 + 2|r|)`, `g` odd and strictly increasing (`signReparam_neg`,
`signReparam_strictMono`).
See more: Schwede, Global homotopy theory, (3.1.32), Construction 3.1.31.
Catalogue: ht-def-connecting-homomorphism-2. -/
theorem printedT_eq_signReparam_circleQuot (x : I) (h0 : 0 < (x : ℝ)) (h1 : (x : ℝ) < 1) :
    ∃ r : ℝ, circleQuot x = (r : OnePoint ℝ) ∧
      (2 * (x : ℝ) - 1) / ((x : ℝ) * (1 - x)) = 4 * r * (1 + |r|) / (1 + 2 * |r|) := by
  have hs : 2 * (x : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨_, hs⟩, ?_, ?_⟩
  · simp only [circleQuot, ContinuousMap.coe_mk, collapse, dif_pos hs, iooHomeo_some]
  · have hr : ((orderIsoIooNegOneOne ℝ).symm ⟨_, hs⟩ : ℝ) =
        (2 * (x : ℝ) - 1) / (1 - |2 * (x : ℝ) - 1|) := by
      rw [orderIsoIooNegOneOne]
      change (2 * (x : ℝ) - 1) / (1 - |2 * (x : ℝ) - 1|) = _
      rfl
    rw [hr, show (x : ℝ) * (1 - x) = (1 - (2 * (x : ℝ) - 1) ^ 2) / 4 by ring]
    have hs1 := hs.1
    have hs2 := hs.2
    generalize 2 * (x : ℝ) - 1 = s at hs1 hs2 ⊢
    have hsq : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    have hp : 0 < 1 - s := by linarith
    have hq : 0 < 1 + s := by linarith
    rcases le_or_gt 0 s with h | h
    · have ha : 1 + |s / (1 - s)| = 1 / (1 - s) := by
        rw [abs_of_nonneg (div_nonneg h hp.le)]
        field_simp
        ring
      have hb : 1 + 2 * |s / (1 - s)| = (1 + s) / (1 - s) := by
        rw [abs_of_nonneg (div_nonneg h hp.le)]
        field_simp
        ring
      rw [abs_of_nonneg h, ha, hb, hsq]
      field_simp
    · have hp' : 0 < 1 - -s := by linarith
      have ha : 1 + |s / (1 - -s)| = 1 / (1 + s) := by
        rw [abs_of_neg (div_neg_of_neg_of_pos h hp')]
        field_simp
        ring
      have hb : 1 + 2 * |s / (1 - -s)| = (1 - s) / (1 + s) := by
        rw [abs_of_neg (div_neg_of_neg_of_pos h hp')]
        field_simp
        ring
      rw [abs_of_neg h, ha, hb, hsq]
      field_simp
      ring

/-- The sign dictionary in order form: on `(0, 1)` the circle coordinate `circleQuot` and the
printed `t` of (3.1.32) order points alike: for `0 < x, y < 1`, with `circleQuot x = a` and
`circleQuot y = b` finite, `a < b` if and only if `t(x) < t(y)`.
See more: Schwede, Global homotopy theory, (3.1.32), Construction 3.1.31.
Catalogue: ht-def-connecting-homomorphism-2. -/
theorem circleQuot_lt_iff_printedT_lt {x y : I} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    (hy0 : 0 < (y : ℝ)) (hy1 : (y : ℝ) < 1) {a b : ℝ} (ha : circleQuot x = (a : OnePoint ℝ))
    (hb : circleQuot y = (b : OnePoint ℝ)) :
    a < b ↔ (2 * (x : ℝ) - 1) / ((x : ℝ) * (1 - x)) < (2 * (y : ℝ) - 1) / ((y : ℝ) * (1 - y)) := by
  obtain ⟨r, hr, hxr⟩ := printedT_eq_signReparam_circleQuot x hx0 hx1
  obtain ⟨r', hr', hyr⟩ := printedT_eq_signReparam_circleQuot y hy0 hy1
  rw [ha] at hr; rw [hb] at hr'
  rw [OnePoint.coe_eq_coe] at hr hr'
  subst hr hr'
  rw [hxr, hyr]
  exact signReparam_strictMono.lt_iff_lt.symm

end CoordinateFree.GPrespectrum.FurtherChecks

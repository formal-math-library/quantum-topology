/-
An inclusion for the Jones slopes of cables that, as we read it, fails in Lean for a cable of the trefoil.
-/
import Canon.Bridge.Proofs.Slope.CableDegrees
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance

/-!
# The slope of the cabling annulus in the theorem on cables

Kalfagianni and Tran print the inclusion `js_C ⊆ q ^ 2 js_K ∪ {p q / 4}` for the Jones slopes of a
`(p, q)`-cable `C` of `K` in their Theorem 1.3.  The cabling annulus has slope `p q`, and the
`(13, 2)`-cable of the right-handed trefoil, whose own slopes are `6` and `0`, has the one upper
slope `26`.  So the inclusion holds with `p q` only.

## Main results

* `Disproofs.hasDegree_cableSum_two`: the cabling sum for `q = 2` when the degrees of the
  companion are `s (m ^ 2 - 1)` and `p / 2` is larger.
* `Disproofs.jonesSlopes_cable_trefoil`: the slopes of the `(13, 2)`-cable of the trefoil.
* `Disproofs.not_forall_jonesSlopes_cable_subset_quarter`: the printed inclusion fails as we read it.
-/

noncomputable section

open scoped Manifold
open Filter LaurentPolynomial Finset Diagram LinkPoly

namespace Disproofs

open Canon.CableDegree

/-- Let an odd sequence have the degrees `s (m ^ 2 - 1)` at all `m ≥ 1`.  If `P + 2 s` is negative,
the sum of the cabling formula with parameters `P` and `2` has degree zero in every colour: its
summand of index `0` or `-1` has degree zero and all others have negative degrees. -/
theorem hasDegree_cableSum_two {P s : ℤ} (hs : P + 2 * s < 0) {G : ℤ → ℤ[T;T⁻¹]}
    (hG : ∀ m, G (-m) = -G m) (hdeg : ∀ m : ℕ, 1 ≤ m → HasDegree (G m) (s * ((m : ℤ) ^ 2 - 1)))
    {n : ℕ} (hn : 1 ≤ n) : HasDegree (cableSum P 2 G (fun _ => 1) n) 0 := by
  have hterm : ∀ j : ℤ, HasDegree (cableTerm P 2 G (fun _ => 1) j)
      (2 * (P + 2 * s) * (j * (j + 1))) := by
    intro j
    rw [show cableTerm P 2 G (fun _ => 1) j =
      C 1 * T (P * j * (2 * j + 2)) * G (2 * j + 1) from rfl]
    rcases le_or_gt 0 j with hj | hj
    · have h := (hdeg (2 * j + 1).toNat (by omega)).monomial_mul (u := 1) one_ne_zero
        (P * j * (2 * j + 2))
      rw [Int.toNat_of_nonneg (by omega)] at h
      convert h using 1
      ring
    · have h := ((hdeg (-(2 * j + 1)).toNat (by omega)).monomial_mul (u := 1) one_ne_zero
        (P * j * (2 * j + 2))).neg
      rw [Int.toNat_of_nonneg (by omega), hG, mul_neg, neg_neg] at h
      convert h using 1
      ring
  obtain ⟨i, hi, hj⟩ :
      ∃ i ∈ range n, (2 * (i : ℤ) - (n - 1)) * (2 * (i : ℤ) - (n - 1) + 1) = 0 := by
    refine ⟨(n - 1) / 2, mem_range.2 (by omega), ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine mul_eq_zero_of_right _ ?_
      omega
    · refine mul_eq_zero_of_left ?_ _
      omega
  rw [cableSum, ← add_sum_erase _ _ hi]
  have h0 := hterm (2 * (i : ℤ) - (n - 1))
  rw [hj, mul_zero] at h0
  refine h0.add fun e he => ?_
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨a, -, ha⟩ := hterm (2 * (k : ℤ) - (n - 1))
  refine ha.1 e (lt_of_lt_of_le ?_ he)
  refine mul_neg_of_neg_of_pos (by omega) ?_
  rcases mul_eq_zero.1 hj with h | h <;> rcases lt_or_gt_of_ne (mem_erase.1 hk).1 with h' | h'
  exacts [mul_pos_of_neg_of_neg (by omega) (by omega), mul_pos (by omega) (by omega),
    mul_pos_of_neg_of_neg (by omega) (by omega), mul_pos (by omega) (by omega)]

/-- The degrees of the right-handed trefoil: the highest power of `q` in colour `n` is
`3 (n ^ 2 - 1) / 2` and the lowest is `(n - 1) / 2`. -/
theorem qDegree_coloredJones_rightTrefoil {D : PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o Knot.rightTrefoil.toSphere) {n : ℕ} (hn : 1 ≤ n) :
    maxQDegree (toRatFunc (coloredJones D o n)) = 3 / 2 * ((n : ℚ) ^ 2 - 1) ∧
      minQDegree (toRatFunc (coloredJones D o n)) = ((n : ℚ) - 1) / 2 := by
  let E := (Example.trefoilCode true).mirror
  let u : E.Orientation := ⟨(Example.trefoilCodeOrientation true).out,
    (Example.trefoilCodeOrientation true).out_edge, (Example.trefoilCodeOrientation true).out_opp,
    (Example.trefoilCodeOrientation true).loopDir⟩
  have hE : E.IsDiagramOfSphere u Knot.rightTrefoil.toSphere :=
    PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere
  rw [coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl _) hD hE]
  have hp : (univ.filter fun c : Fin E.numCrossings => E.sign u c = 1).card = 3 := by decide
  have hm : (univ.filter fun c : Fin E.numCrossings => E.sign u c = -1).card = 0 := by decide
  have hvB : (E.numCircles fun _ : Fin E.numCrossings => true) = 3 := by decide
  have hvA : (E.numCircles fun _ : Fin E.numCrossings => false) = 2 := by decide
  have hc : E.numCrossings = 3 := rfl
  have hmax := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate E u hE.isPlanar
    hE.numComponents_eq (by decide) hn
  obtain ⟨hne, -, hmin, -⟩ := (qDegree_coloredJonesRatio_of_isAdequate E u hE.isPlanar _ _ _ _
    rfl rfl rfl rfl).2.2 hE.numComponents_eq
  have hmin' := hmin (by decide) n hn
  rw [minQDegree_coloredJonesRatio _ _ hn ((coloredJonesRatio_ne_zero_iff _ _ hn).1 (hne n hn)),
    hp, hm, hvA, hc] at hmin'
  rw [hp, hm, hvB, hc] at hmax
  push_cast at hmax hmin'
  constructor <;> linarith

/-- The `(13, 2)`-cable of the right-handed trefoil has the highest degrees `13 (n ^ 2 - 1) / 2`,
and so the one upper Jones slope `26`, that of the cabling annulus. -/
theorem jonesSlopes_cable_trefoil
    {C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : Knot.IsCable 13 2 Knot.rightTrefoil.toSphere C) {E : PD} {u : E.Orientation}
    (hE : E.IsDiagramOfSphere u C) : Slope.jonesSlopes E u = {26} := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link Knot.rightTrefoil.toSphere
  obtain ⟨P, Q, J, J', -, hQ, hPQ, hJ, hn, hf⟩ := hC.exists_cableSum (by norm_num) hD hE
  obtain rfl : Q = 2 := by
    have : (Q : ℤ) = 2 := hQ
    omega
  obtain rfl : P = 13 := by
    rcases hPQ with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hdeg : ∀ m : ℕ, 1 ≤ m → HasDegree (invert (J m)) (6 * ((m : ℤ) ^ 2 - 1)) := by
    intro m hm
    have h0 : invert (J m) ≠ 0 := (map_ne_zero_iff _ invert.injective).2 (by
      rw [← (hn m).1]
      exact coloredJones_ne_zero_of_knot D o hD.card_component hm)
    have h := (qDegree_coloredJones_rightTrefoil hD hm).1
    rw [(hn m).1, maxQDegree_toRatFunc_eq, Canon.maxQDegree] at h
    have e : (invert (J m)).degree.unbotD 0 = 6 * ((m : ℤ) ^ 2 - 1) := by
      have : (((invert (J m)).degree.unbotD 0 : ℤ) : ℚ) = ((6 * ((m : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast this
    exact e ▸ hasDegree_of_ne_zero h0
  have hcab : ∀ n : ℕ, 1 ≤ n → maxQDegree (toRatFunc (coloredJones E u n)) =
      13 / 2 * ((n : ℚ) ^ 2 - 1) := by
    intro n h1
    have h := (hasDegree_cableSum_two (P := -13) (s := 6) (by norm_num)
      (G := fun m => invert (J m)) (fun m => by simp only [hJ, map_neg]) hdeg h1).monomial_mul
      (u := 1) one_ne_zero (-(-13 * (2 : ℕ) * ((n : ℤ) ^ 2 - 1)))
    rw [map_one, one_mul, ← invert_eq_cableSum (H := fun n : ℕ => J' n) (hf n)] at h
    rw [(hn n).2, maxQDegree_toRatFunc_eq, Canon.maxQDegree, h.eq.2]
    push_cast
    ring
  let R : QuadraticQuasiPolynomial := ⟨fun _ => 13 / 2, fun _ => 0, fun _ => -(13 / 2), 1, one_pos,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rw [hE.jonesSlopes_eq_range (P := R) ((eventually_ge_atTop 1).mono fun n h1 => by
    rw [hcab n h1, QuadraticQuasiPolynomial.eval]
    simp only [R]
    ring)]
  norm_num [R, Set.range_const]

/-- Our reading of the inclusion `js_C ⊆ q ^ 2 js_K ∪ {p q / 4}` printed in Theorem 1.3 of Kalfagianni and Tran
fails in Lean, even when `p / q` is a Jones slope of neither kind: it fails for the `(13, 2)`-cable of the
right-handed trefoil. -/
theorem not_forall_jonesSlopes_cable_subset_quarter :
    ¬ ∀ (K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p q : ℤ),
      IsCoprime p q → 1 < |q| → Knot.IsCable p q K C →
      ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∀ (E : PD) (u : E.Orientation), E.IsDiagramOfSphere u C →
      ∀ P Q : QuadraticQuasiPolynomial,
      (∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n) →
      (∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) = Q.eval n) →
      P.period ≤ 2 → Q.period ≤ 2 →
      (∀ᶠ n : ℕ in atTop, P.b n ≤ 0) → (∀ᶠ n : ℕ in atTop, 0 ≤ Q.b n) →
      (∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) → (∀ n : ℕ, (p : ℚ) / q ≠ 4 * Q.a n) →
      Slope.jonesSlopes E u ⊆
        (fun s : ℝ => (q : ℝ) ^ 2 * s) '' Slope.jonesSlopes D o ∪ {(p : ℝ) * q / 4} := by
  intro h
  have hco : IsCoprime (13 : ℤ) 2 := by norm_num
  obtain ⟨T, hz, hpos, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    Knot.rightTrefoil.toSphere isOpen_univ (Set.subset_univ _)
  have hC : Knot.IsCable 13 2 Knot.rightTrefoil.toSphere
      (T.torusKnot 0 13 2 1 one_ne_zero hco) :=
    ⟨T, hz, hpos, _, fun t => by rw [Knot.Tube.torusKnot_apply, one_mul],
      Knot.Link.IsotopicB.refl _⟩
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link Knot.rightTrefoil.toSphere
  obtain ⟨E, u, hE⟩ := PD.exists_isDiagramOfSphere_link (T.torusKnot 0 13 2 1 one_ne_zero hco)
  let P : QuadraticQuasiPolynomial := ⟨fun _ => 3 / 2, fun _ => 0, fun _ => -(3 / 2), 1, one_pos,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  let Q : QuadraticQuasiPolynomial := ⟨fun _ => 0, fun _ => 1 / 2, fun _ => -(1 / 2), 1, one_pos,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hP : ∀ᶠ n : ℕ in atTop, maxQDegree (toRatFunc (coloredJones D o n)) = P.eval n :=
    (eventually_ge_atTop 1).mono fun n h1 => by
      rw [(qDegree_coloredJones_rightTrefoil hD h1).1, QuadraticQuasiPolynomial.eval]
      simp only [P]
      ring
  have hQ : ∀ᶠ n : ℕ in atTop, minQDegree (toRatFunc (coloredJones D o n)) = Q.eval n :=
    (eventually_ge_atTop 1).mono fun n h1 => by
      rw [(qDegree_coloredJones_rightTrefoil hD h1).2, QuadraticQuasiPolynomial.eval]
      simp only [Q]
      ring
  have hP1 : P.period ≤ 1 := Nat.sInf_le ⟨one_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hQ1 : Q.period ≤ 1 := Nat.sInf_le ⟨one_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have key := h _ _ 13 2 hco (by norm_num) hC D o hD E u hE P Q hP hQ
    (hP1.trans one_le_two) (hQ1.trans one_le_two)
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => by norm_num [Q])
    (fun _ => by norm_num [P]) (fun _ => by norm_num [Q])
  rw [jonesSlopes_cable_trefoil hC hE, hD.jonesSlopes_eq_range hP, Set.singleton_subset_iff] at key
  norm_num [P, Set.range_const] at key

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

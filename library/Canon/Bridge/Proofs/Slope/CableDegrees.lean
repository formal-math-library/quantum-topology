import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.QDegree
import Canon.Bridge.Proofs.Slope.DiagramColoredJones
import Canon.Lemmas.Slope.ClusterSlopes
import Canon.Lemmas.Slope.UnreducedDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Iteration
import Canon.Other.Proofs.Lemmas.KnotPolynomial.IteratedTorusSlopes
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Jones
import Canon.Slope.JonesSlope
import Canon.Slope.QuasiPolynomial

/-!
# The degrees of the coloured Jones polynomials of a cable

If the highest degrees of the coloured Jones polynomials of a knot are eventually a quadratic
quasi-polynomial of period at most two and `p / q` is none of its slopes, those of the
`(p, q)`-cable are one too: each of its branches has either the slope `p q` and no linear term, or
`q ^ 2` times a slope of the knot and the linear term that the surfaces of the cable exterior
have. The lowest degrees behave in the same way.

## Main results

* `Knot.IsCable.exists_maxQDegree`, `Knot.IsCable.exists_minQDegree`.
* `Diagram.PD.IsDiagramOfSphere.jonesSlopes_eq_range`,
  `Diagram.PD.IsDiagramOfSphere.lowerJonesSlopes_eq_range`.
-/

noncomputable section

open scoped Manifold
open Filter LaurentPolynomial

namespace QuadraticQuasiPolynomial

/-- The coefficients of a quasi-polynomial of period at most two have period two. -/
theorem periodic_two (P : QuadraticQuasiPolynomial) (h : P.period ≤ 2) :
    Function.Periodic P.a 2 ∧ Function.Periodic P.b 2 ∧ Function.Periodic P.c 2 := by
  obtain ⟨h0, ha, hb, hc⟩ := Nat.sInf_mem P.exists_period
  change P.period ≤ 2 at h
  change 0 < P.period at h0
  change Function.Periodic P.a P.period at ha
  change Function.Periodic P.b P.period at hb
  change Function.Periodic P.c P.period at hc
  interval_cases hk : P.period
  · simpa using ⟨ha.nat_mul 2, hb.nat_mul 2, hc.nat_mul 2⟩
  · exact ⟨ha, hb, hc⟩

end QuadraticQuasiPolynomial

namespace Canon.CableDegree

/-- A sequence given by the cabling formula has a quasi-polynomial degree of period at most two
when the sequence of the companion has one none of whose slopes is critical. -/
theorem exists_quasiPolynomial {P : ℤ} {q : ℕ} (hq : 2 ≤ q) {G : ℤ → ℤ[T;T⁻¹]}
    (hG : ∀ m, G (-m) = -G m) (R : QuadraticQuasiPolynomial) (hR : R.period ≤ 2)
    (hdeg : ∀ᶠ m : ℕ in atTop, G m ≠ 0 ∧ (((G m).degree.unbotD 0 : ℤ) : ℚ) / 4 = R.eval m)
    (hs : ∀ m, (P : ℚ) + q * (4 * R.a m) ≠ 0) {H : ℕ → ℤ[T;T⁻¹]}
    (hH : ∀ n : ℕ, H n =
      T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q G (fun _ => 1) n) :
    ∃ S : QuadraticQuasiPolynomial, S.period ≤ 2 ∧
      (∀ᶠ n : ℕ in atTop, (((H n).degree.unbotD 0 : ℤ) : ℚ) / 4 = S.eval n) ∧
      ∀ n, (4 * S.a n = -(P : ℚ) * q ∧ S.b n = 0) ∨ ∃ m,
        4 * S.a n = (q : ℚ) ^ 2 * (4 * R.a m) ∧
        2 * S.b n = q * (2 * R.b m) - ((q : ℚ) - 1) * |(P : ℚ) + q * (4 * R.a m)| := by
  obtain ⟨ha, hb, hc⟩ := R.periodic_two hR
  obtain ⟨A, B, C₀, hA, hB, hC, hk, hd⟩ := exists_branch (P := P) (w := fun _ => 1)
    (α := fun m => 4 * R.a m) (β := fun m => 4 * R.b m) (γ := fun m => 4 * R.c m) hq
    (fun _ => one_ne_zero) hG (fun m => by simp only [ha m]) (fun m => by simp only [hb m])
    (fun m => by simp only [hc m])
    (hdeg.mono fun m hm => ⟨hm.1, by
      have := hm.2
      simp only [QuadraticQuasiPolynomial.eval] at this
      linarith⟩)
    (fun m => .inl (hs m)) (H := H) (u := fun _ => 1) (fun _ => one_ne_zero)
    (Eventually.of_forall fun n => by rw [hH n, map_one, one_mul])
  refine ⟨⟨fun n => A n / 4, fun n => B n / 4, fun n => C₀ n / 4, 2, two_pos,
    fun n => by simp only [hA n], fun n => by simp only [hB n], fun n => by simp only [hC n]⟩,
    Nat.sInf_le ⟨two_pos, fun n => by simp only [hA n], fun n => by simp only [hB n],
      fun n => by simp only [hC n]⟩, hd.mono fun n hn => ?_, fun n => ?_⟩
  · simp only [QuadraticQuasiPolynomial.eval, hn.2]
    ring
  · rcases hk n with ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · exact .inl ⟨by show 4 * (A n / 4) = _; linarith, by show B n / 4 = 0; simp [h2]⟩
    · refine .inr ⟨m, by show 4 * (A n / 4) = _; linarith, ?_⟩
      show 2 * (B n / 4) = _
      rw [h2]
      ring

end Canon.CableDegree

namespace Knot

variable {K C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- The coloured Jones polynomials of diagrams of a knot and of a non-trivial cable of it are
given by the cabling formula, with a positive winding number. -/
theorem IsCable.exists_cableSum (hC : IsCable p q K C) (hq : 1 < |q|)
    {D E : Diagram.PD} {o : D.Orientation} {u : E.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hE : E.IsDiagramOfSphere u C) :
    ∃ (P : ℤ) (Q : ℕ) (J J' : ℤ → ℤ[T;T⁻¹]), 2 ≤ Q ∧ (Q : ℤ) = |q| ∧
      (P = p ∧ (Q : ℤ) = q ∨ P = -p ∧ (Q : ℤ) = -q) ∧ (∀ m, J (-m) = -J m) ∧
      (∀ n : ℕ, LinkPoly.coloredJones D o n = J n ∧ LinkPoly.coloredJones E u n = J' n) ∧
      ∀ n : ℕ, J' n = T (-(P * Q * ((n : ℤ) ^ 2 - 1))) *
        Canon.CableDegree.cableSum P Q J (fun _ => 1) n := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨c, hc⟩ := Link.exists_isotopic_toSphere C
  obtain ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩ := hC.toOther hk hc
  obtain ⟨X, hX⟩ := k.toPeriodOne.exists_represents
  obtain ⟨Y, hY⟩ := c.toPeriodOne.exists_represents
  suffices key : ∃ (P : ℤ) (Q : ℕ), (Q : ℤ) = |q| ∧
      (P = p ∧ (Q : ℤ) = q ∨ P = -p ∧ (Q : ℤ) = -q) ∧
      Canon.Knot.IsCable P Q k.toPeriodOneKnot c.toPeriodOneKnot by
    obtain ⟨P, Q, hQ, hPQ, hcab⟩ := key
    exact ⟨P, Q, X.coloredJones, Y.coloredJones, by omega, hQ, hPQ,
      fun m => Canon.LinkDiagram.coloredJones_neg (hX.isKnotDiagram_iff.2 k.toPeriodOneKnot.2) m,
      fun n => ⟨hD.coloredJones_eq hk hX n, hE.coloredJones_eq hc hY n⟩,
      hcab.coloredJones_eq (by omega) hX hY⟩
  rcases abs_cases q with ⟨e, -⟩ | ⟨e, -⟩
  · refine ⟨p, q.toNat, by omega, .inl ⟨rfl, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨-p, (-q).toNat, by omega, .inr ⟨rfl, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨hco.neg_neg, τ, L, h1, h2, h3, h4, Canon.cablePattern_neg_neg p q ▸ h5, h6⟩

/-- The highest degrees of a cable: one quasi-polynomial of period at most two, each branch of
which is the cabling annulus or comes from a branch of the knot. -/
theorem IsCable.exists_maxQDegree (hC : IsCable p q K C) (hq : 1 < |q|)
    {D E : Diagram.PD} {o : D.Orientation} {u : E.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hE : E.IsDiagramOfSphere u C) (P : QuadraticQuasiPolynomial)
    (hP2 : P.period ≤ 2) (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n)
    (hs : ∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) :
    ∃ P' : QuadraticQuasiPolynomial, P'.period ≤ 2 ∧
      (∀ᶠ n : ℕ in atTop,
        LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones E u n)) = P'.eval n) ∧
      ∀ n, (4 * P'.a n = (p : ℚ) * q ∧ P'.b n = 0) ∨ ∃ m,
        4 * P'.a n = (q : ℚ) ^ 2 * (4 * P.a m) ∧
        2 * P'.b n = |(q : ℚ)| * (2 * P.b m) - (|(q : ℚ)| - 1) * |(p : ℚ) - q * (4 * P.a m)| := by
  obtain ⟨P₀, Q, J, J', hQ, hQq, hPQ, hJ, hn, hf⟩ := hC.exists_cableSum hq hD hE
  have hQ' : (Q : ℚ) = |(q : ℚ)| := by exact_mod_cast hQq
  have habs : ∀ x : ℚ, |((-P₀ : ℤ) : ℚ) + Q * x| = |(p : ℚ) - q * x| := fun x => by
    rcases hPQ with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [show (Q : ℚ) = q by exact_mod_cast e, ← abs_neg]
      push_cast; ring_nf
    · rw [show (Q : ℚ) = -q by exact_mod_cast e]
      push_cast; ring_nf
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (fun h => by simp [h] at hq : q ≠ 0)
  obtain ⟨S, hS2, hS, hk⟩ := Canon.CableDegree.exists_quasiPolynomial (P := -P₀) hQ
    (G := fun m => invert (J m)) (fun m => by rw [hJ, map_neg]) P hP2
    (by
      filter_upwards [hP, eventually_ge_atTop 1] with m hm h1
      rw [(hn m).1, LinkPoly.maxQDegree_toRatFunc_eq] at hm
      refine ⟨(map_ne_zero_iff _ invert.injective).2 ?_, hm⟩
      rw [← (hn m).1]
      exact LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component h1)
    (fun m h0 => hs m (by
      have := habs (4 * P.a m)
      rw [h0, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at this
      rw [div_eq_iff hq0, this, mul_comm]))
    (H := fun n : ℕ => invert (J' n)) fun n => Canon.CableDegree.invert_eq_cableSum (H := fun n : ℕ => J' n) (hf n)
  refine ⟨S, hS2, hS.mono fun n h => ?_, fun n => ?_⟩
  · rw [(hn n).2, LinkPoly.maxQDegree_toRatFunc_eq]
    exact h
  · rcases hk n with ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · refine .inl ⟨h1.trans ?_, h2⟩
      rcases hPQ with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · rw [show (Q : ℚ) = q by exact_mod_cast e]; push_cast; ring
      · rw [show (Q : ℚ) = -q by exact_mod_cast e]; push_cast; ring
    · exact .inr ⟨m, h1.trans (by rw [hQ', sq_abs]), by rw [h2, habs, hQ']⟩

/-- The lowest degrees of a cable: one quasi-polynomial of period at most two, each branch of
which is the cabling annulus or comes from a branch of the knot. -/
theorem IsCable.exists_minQDegree (hC : IsCable p q K C) (hq : 1 < |q|)
    {D E : Diagram.PD} {o : D.Orientation} {u : E.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hE : E.IsDiagramOfSphere u C) (P : QuadraticQuasiPolynomial)
    (hP2 : P.period ≤ 2) (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n)
    (hs : ∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) :
    ∃ P' : QuadraticQuasiPolynomial, P'.period ≤ 2 ∧
      (∀ᶠ n : ℕ in atTop,
        LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones E u n)) = P'.eval n) ∧
      ∀ n, (4 * P'.a n = (p : ℚ) * q ∧ P'.b n = 0) ∨ ∃ m,
        4 * P'.a n = (q : ℚ) ^ 2 * (4 * P.a m) ∧
        -2 * P'.b n =
          |(q : ℚ)| * (-2 * P.b m) - (|(q : ℚ)| - 1) * |(p : ℚ) - q * (4 * P.a m)| := by
  obtain ⟨P₀, Q, J, J', hQ, hQq, hPQ, hJ, hn, hf⟩ := hC.exists_cableSum hq hD hE
  have hQ' : (Q : ℚ) = |(q : ℚ)| := by exact_mod_cast hQq
  have habs : ∀ x : ℚ, |(P₀ : ℚ) + Q * -x| = |(p : ℚ) - q * x| := fun x => by
    rcases hPQ with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [show (Q : ℚ) = q by exact_mod_cast e]
      ring_nf
    · rw [show (Q : ℚ) = -q by exact_mod_cast e, ← abs_neg]
      push_cast; ring_nf
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (fun h => by simp [h] at hq : q ≠ 0)
  obtain ⟨ha, hb, hc⟩ := P.periodic_two hP2
  let R : QuadraticQuasiPolynomial := ⟨fun n => -P.a n, fun n => -P.b n, fun n => -P.c n, 2,
    two_pos, fun n => by simp only [ha n], fun n => by simp only [hb n],
    fun n => by simp only [hc n]⟩
  obtain ⟨S, hS2, hS, hk⟩ := Canon.CableDegree.exists_quasiPolynomial (P := P₀) hQ
    (G := J) hJ R
    (Nat.sInf_le ⟨two_pos, fun n => by simp only [R, ha n], fun n => by simp only [R, hb n],
      fun n => by simp only [R, hc n]⟩)
    (by
      filter_upwards [hP, eventually_ge_atTop 1] with m hm h1
      rw [(hn m).1, LinkPoly.minQDegree_toRatFunc_eq] at hm
      refine ⟨?_, ?_⟩
      · rw [← (hn m).1]
        exact LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component h1
      · simp only [Canon.minQDegree, QuadraticQuasiPolynomial.eval, R] at hm ⊢
        linarith)
    (fun m h0 => hs m (by
      have := habs (4 * P.a m)
      rw [show -(4 * P.a m) = 4 * R.a m by simp [R], h0, abs_zero, eq_comm, abs_eq_zero,
        sub_eq_zero] at this
      rw [div_eq_iff hq0, this, mul_comm]))
    (H := fun n : ℕ => J' n) hf
  obtain ⟨ha', hb', hc'⟩ := S.periodic_two hS2
  refine ⟨⟨fun n => -S.a n, fun n => -S.b n, fun n => -S.c n, 2, two_pos,
    fun n => by simp only [ha' n], fun n => by simp only [hb' n], fun n => by simp only [hc' n]⟩,
    Nat.sInf_le ⟨two_pos, fun n => by simp only [ha' n], fun n => by simp only [hb' n],
      fun n => by simp only [hc' n]⟩, hS.mono fun n h => ?_, fun n => ?_⟩
  · rw [(hn n).2, LinkPoly.minQDegree_toRatFunc_eq]
    simp only [Canon.minQDegree, QuadraticQuasiPolynomial.eval] at h ⊢
    linarith
  · rcases hk n with ⟨h1, h2⟩ | ⟨m, h1, h2⟩
    · refine .inl ⟨?_, by simp [h2]⟩
      show 4 * -S.a n = _
      rw [mul_neg, h1]
      rcases hPQ with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · rw [show (Q : ℚ) = q by exact_mod_cast e]; ring
      · rw [show (Q : ℚ) = -q by exact_mod_cast e]; push_cast; ring
    · refine .inr ⟨m, ?_, ?_⟩
      · show 4 * -S.a n = _
        rw [mul_neg, h1, hQ', sq_abs]
        simp [R]
      · show -2 * -S.b n = _
        rw [show -2 * -S.b n = 2 * S.b n by ring, h2,
          show 4 * R.a m = -(4 * P.a m) by simp [R], habs, hQ']
        simp [R]

end Knot

namespace Diagram.PD.IsDiagramOfSphere

variable {D : PD} {o : D.Orientation}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The Jones slopes are the slopes of the branches of the highest degree. -/
theorem jonesSlopes_eq_range (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) :
    Slope.jonesSlopes D o = Set.range fun n : ℕ => ((4 * P.a n : ℚ) : ℝ) := by
  rw [← Slope.clusterSlopes_eval P]
  refine Eq.trans (Slope.clusterSlopes_maxQDegree_coloredJones D o fun n hn =>
    LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component hn).symm ?_
  exact Slope.clusterSlopes_congr_of_eventuallyEq (hP.mono fun n hn => congrArg Rat.cast hn)

/-- The lower Jones slopes are the slopes of the branches of the lowest degree. -/
theorem lowerJonesSlopes_eq_range (hD : D.IsDiagramOfSphere o K) {P : QuadraticQuasiPolynomial}
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) :
    Slope.lowerJonesSlopes D o = Set.range fun n : ℕ => ((4 * P.a n : ℚ) : ℝ) := by
  rw [← Slope.clusterSlopes_eval P]
  refine Eq.trans (Slope.clusterSlopes_minQDegree_coloredJones D o fun n hn =>
    LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component hn).symm ?_
  exact Slope.clusterSlopes_congr_of_eventuallyEq (hP.mono fun n hn => congrArg Rat.cast hn)

end Diagram.PD.IsDiagramOfSphere

end

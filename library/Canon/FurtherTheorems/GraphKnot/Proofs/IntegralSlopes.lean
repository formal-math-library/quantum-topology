/-
Knots that satisfy the slope conjecture and have integral Jones slopes.
-/
import Canon.Bridge.Proofs.Slope.CableAssembly
import Canon.Bridge.Proofs.Slope.CableSurface.Transfer
import Canon.Bridge.Proofs.Slope.Realized.AdequateSphere
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.KhovanovRozansky.UnknotDiagram
import Canon.Lemmas.Knot.SphereConnectedSum.Basic
import Canon.Lemmas.FurtherTheorems.GraphKnot.SumColoredJones
import Canon.Slope.Cabling.Proofs.ConnectedSum

/-!
# Knots with integral Jones slopes

The slope conjecture passes to a `(p, q)`-cable of a knot when `p / q` is no Jones slope of the
knot and the degrees of its coloured Jones polynomials are quasi-polynomials of period at most
two.  Both hold as soon as the slopes of these quasi-polynomials are integers, and this property
passes to non-trivial cables and to connected sums.

## Main definitions and results

* `FurtherTheorems.HasIntegralJonesSlopes K`: the slope conjecture with integral slopes.
* `FurtherTheorems.hasIntegralJonesSlopes_of_isotopicB_unknot`,
  `FurtherTheorems.HasIntegralJonesSlopes.cable`,
  `FurtherTheorems.HasIntegralJonesSlopes.connectedSum`: trivial knots have the property, and it
  passes to non-trivial cables and to connected sums.
-/

open scoped Manifold
open Filter

namespace FurtherTheorems

open Diagram LinkPoly

/-- The sequence `d` is for large `n` a quadratic quasi-polynomial of period at most two, four
times whose leading coefficients are integers. -/
def HasIntegralBranches (d : ℕ → ℚ) : Prop :=
  ∃ P : QuadraticQuasiPolynomial, P.period ≤ 2 ∧ (∀ n, ∃ k : ℤ, 4 * P.a n = k) ∧
    ∀ᶠ n : ℕ in atTop, d n = P.eval n

/-- Linear polynomials have the property. -/
theorem HasIntegralBranches.linear {d : ℕ → ℚ} (u v : ℚ)
    (hd : ∀ᶠ n : ℕ in atTop, d n = u * n + v) : HasIntegralBranches d :=
  ⟨⟨fun _ => 0, fun _ => u, fun _ => v, 2, two_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    Nat.sInf_le ⟨two_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨0, by simp⟩,
    hd.mono fun n hn => by simp [hn, QuadraticQuasiPolynomial.eval]⟩

/-- The property passes to a sum, up to a linear term. -/
theorem HasIntegralBranches.add {d e f : ℕ → ℚ} (hd : HasIntegralBranches d)
    (he : HasIntegralBranches e) (u v : ℚ)
    (hf : ∀ᶠ n : ℕ in atTop, f n = d n + e n + (u * n + v)) : HasIntegralBranches f := by
  obtain ⟨P, hP, hPa, hPd⟩ := hd
  obtain ⟨Q, hQ, hQa, hQe⟩ := he
  obtain ⟨pa, pb, pc⟩ := P.periodic_two hP
  obtain ⟨qa, qb, qc⟩ := Q.periodic_two hQ
  refine ⟨⟨fun n => P.a n + Q.a n, fun n => P.b n + Q.b n + u, fun n => P.c n + Q.c n + v, 2,
    two_pos, fun n => by simp only [pa n, qa n], fun n => by simp only [pb n, qb n],
    fun n => by simp only [pc n, qc n]⟩, Nat.sInf_le ⟨two_pos, fun n => by simp only [pa n, qa n],
    fun n => by simp only [pb n, qb n], fun n => by simp only [pc n, qc n]⟩, fun n => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hPa n
    obtain ⟨l, hl⟩ := hQa n
    exact ⟨k + l, by push_cast; linarith⟩
  · filter_upwards [hPd, hQe, hf] with n h1 h2 h3
    rw [h3, h1, h2]
    simp only [QuadraticQuasiPolynomial.eval]
    ring

/-- The knot `K` satisfies the slope conjecture, and the highest and the lowest powers of `q` in
its coloured Jones polynomials are for large colours quasi-polynomials of period at most two with
integral slopes. -/
structure HasIntegralJonesSlopes
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop where
  satisfiesSlopeConjecture : Knot.SatisfiesSlopeConjecture K
  maxQDegree : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K →
    HasIntegralBranches fun n => LinkPoly.maxQDegree (toRatFunc (coloredJones D o n))
  minQDegree : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K →
    HasIntegralBranches fun n => LinkPoly.minQDegree (toRatFunc (coloredJones D o n))

variable {K K₁ K₂ C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Trivial knots have the property. -/
theorem hasIntegralJonesSlopes_of_isotopicB_unknot (hK : K.IsotopicB Knot.unknot.toSphere) :
    HasIntegralJonesSlopes K := by
  obtain ⟨E, u, hE, h0⟩ := KhovanovRozansky.exists_isDiagramOf_unknot
  have hl : E.loops = 1 :=
    KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero hE h0
  have had : E.IsAdequate :=
    ⟨(E.stateGraph_loopless_iff _).2 fun c => absurd c.2 (by omega),
      (E.stateGraph_loopless_iff _).2 fun c => absurd c.2 (by omega)⟩
  have hJ : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K → ∀ n : ℕ,
      coloredJones D o n = coloredJones roundCircle roundCircleOrientation n := fun hD n => by
    rw [coloredJones_eq_of_isDiagramOfSphere hK hD hE.toSphere,
      coloredJones_of_numCrossings_eq_zero E u h0, hl, pow_one, coloredJones_roundCircle]
  refine ⟨(Canon.Knot.IsRealizedEverywhere.slopeConjectures
    (hE.toSphere.isRealizedEverywhere had (.refl _)) hK).1, fun hD => ?_, fun hD => ?_⟩
  · refine .linear (1 / 2) (-1 / 2) ((eventually_ge_atTop 1).mono fun n hn => ?_)
    simp only [hJ hD, (Slope.qDegree_coloredJones_roundCircle _ hn).1]
    ring
  · refine .linear (-1 / 2) (1 / 2) ((eventually_ge_atTop 1).mono fun n hn => ?_)
    simp only [hJ hD, (Slope.qDegree_coloredJones_roundCircle _ hn).2]
    ring

/-- The property passes to non-trivial cables. -/
theorem HasIntegralJonesSlopes.cable (hK : HasIntegralJonesSlopes K) {p q : ℤ} (hq : 1 < |q|)
    (hC : Knot.IsCable p q K C) : HasIntegralJonesSlopes C := by
  have hpq : IsCoprime p q := by
    obtain ⟨k, hk⟩ := Knot.Link.exists_isotopic_toSphere K
    obtain ⟨c, hc⟩ := Knot.Link.exists_isotopic_toSphere C
    exact (hC.toOther hk hc).1
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOfSphere_link K
  obtain ⟨P, hP2, hPa, hP⟩ := hK.maxQDegree hD
  obtain ⟨Q, hQ2, hQa, hQ⟩ := hK.minQDegree hD
  have key : ∀ {x : ℚ}, (∃ k : ℤ, x = k) → (p : ℚ) / q ≠ x := by
    rintro _ ⟨k, rfl⟩ h
    have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    rw [div_eq_iff (Int.cast_ne_zero.2 hq0)] at h
    have hdvd : q ∣ p := ⟨k, by rw [mul_comm]; exact_mod_cast h⟩
    have := Int.isUnit_iff_abs_eq.1 (hpq.isUnit_of_dvd' hdvd dvd_rfl)
    omega
  have hs : ∀ {x : ℚ} {R : QuadraticQuasiPolynomial}, (∀ n, ∃ k : ℤ, 4 * R.a n = k) →
      (x = (p : ℚ) * q ∨ ∃ m, x = (q : ℚ) ^ 2 * (4 * R.a m)) → ∃ k : ℤ, x = k := by
    rintro x R hR (rfl | ⟨m, rfl⟩)
    · exact ⟨p * q, by push_cast; rfl⟩
    · obtain ⟨k, hk⟩ := hR m
      exact ⟨q ^ 2 * k, by rw [hk]; push_cast; rfl⟩
  refine ⟨hC.satisfiesSlopeConjecture_of_transfer hq hD hP hQ hP2 hQ2 (fun n => key (hPa n))
    (fun n => key (hQa n)) (fun hu r hr => hC.isBoundarySlope_of_ne hq hu hr)
    hK.satisfiesSlopeConjecture, fun hE => ?_, fun hE => ?_⟩
  · obtain ⟨P', h2, h', hk⟩ := hC.exists_maxQDegree hq hD hE P hP2 hP fun n => key (hPa n)
    exact ⟨P', h2, fun n => hs hPa ((hk n).imp And.left fun ⟨m, h⟩ => ⟨m, h.1⟩), h'⟩
  · obtain ⟨Q', h2, h', hk⟩ := hC.exists_minQDegree hq hD hE Q hQ2 hQ fun n => key (hQa n)
    exact ⟨Q', h2, fun n => hs hQa ((hk n).imp And.left fun ⟨m, h⟩ => ⟨m, h.1⟩), h'⟩

/-- The extreme degrees of the coloured Jones polynomials of a connected sum. -/
theorem qDegree_of_isSphereConnectedSum (hK : Knot.IsSphereConnectedSum K₁ K₂ K) {D₁ D₂ D : PD}
    {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} {o : D.Orientation}
    (hD₁ : D₁.IsDiagramOfSphere o₁ K₁) (hD₂ : D₂.IsDiagramOfSphere o₂ K₂)
    (hD : D.IsDiagramOfSphere o K) (n : ℕ) :
    maxQDegree (toRatFunc (coloredJones D o (n + 1))) =
        maxQDegree (toRatFunc (coloredJones D₁ o₁ (n + 1))) +
          maxQDegree (toRatFunc (coloredJones D₂ o₂ (n + 1))) - n / 2 ∧
      minQDegree (toRatFunc (coloredJones D o (n + 1))) =
        minQDegree (toRatFunc (coloredJones D₁ o₁ (n + 1))) +
          minQDegree (toRatFunc (coloredJones D₂ o₂ (n + 1))) + n / 2 := by
  have h := congrArg toRatFunc (coloredJones_mul_of_isSphereConnectedSum hK hD₁ hD₂ hD n)
  rw [map_mul, map_mul] at h
  have hne : ∀ {E : PD} {u : E.Orientation}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      E.IsDiagramOfSphere u L → toRatFunc (coloredJones E u (n + 1)) ≠ 0 := fun hE =>
    toRatFunc_ne_zero (coloredJones_ne_zero_of_knot _ _ hE.card_component n.succ_pos)
  have hO : toRatFunc (coloredJones roundCircle roundCircleOrientation (n + 1)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact mul_ne_zero (hne hD₁) (hne hD₂) h.symm
  obtain ⟨e1, e2⟩ := Slope.qDegree_coloredJones_roundCircle roundCircleOrientation n.succ_pos
  have h1 := congrArg maxQDegree h
  have h2 := congrArg minQDegree h
  rw [maxQDegree_mul (hne hD) hO, maxQDegree_mul (hne hD₁) (hne hD₂), e1] at h1
  rw [minQDegree_mul (hne hD) hO, minQDegree_mul (hne hD₁) (hne hD₂), e2] at h2
  push_cast at h1 h2
  constructor <;> linarith

/-- The property passes to connected sums. -/
theorem HasIntegralJonesSlopes.connectedSum (h₁ : HasIntegralJonesSlopes K₁)
    (h₂ : HasIntegralJonesSlopes K₂) (hK : Knot.IsSphereConnectedSum K₁ K₂ K) :
    HasIntegralJonesSlopes K := by
  obtain ⟨D₁, o₁, hD₁⟩ := PD.exists_isDiagramOfSphere_link K₁
  obtain ⟨D₂, o₂, hD₂⟩ := PD.exists_isDiagramOfSphere_link K₂
  have hmax : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K →
      HasIntegralBranches fun n => LinkPoly.maxQDegree (toRatFunc (coloredJones D o n)) :=
    fun hD => (h₁.maxQDegree hD₁).add (h₂.maxQDegree hD₂) (-1 / 2) (1 / 2) <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [(qDegree_of_isSphereConnectedSum hK hD₁ hD₂ hD m).1]
      push_cast
      ring
  have hmin : ∀ {D : PD} {o : D.Orientation}, D.IsDiagramOfSphere o K →
      HasIntegralBranches fun n => LinkPoly.minQDegree (toRatFunc (coloredJones D o n)) :=
    fun hD => (h₁.minQDegree hD₁).add (h₂.minQDegree hD₂) (1 / 2) (-1 / 2) <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [(qDegree_of_isSphereConnectedSum hK hD₁ hD₂ hD m).2]
      push_cast
      ring
  have key : ∀ {D : PD} {o : D.Orientation}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      D.IsDiagramOfSphere o L →
      HasIntegralBranches (fun n => LinkPoly.maxQDegree (toRatFunc (coloredJones D o n))) →
      HasIntegralBranches (fun n => LinkPoly.minQDegree (toRatFunc (coloredJones D o n))) →
      Slope.degreeSlopes D o ∪ Slope.lowerDegreeSlopes D o =
        Slope.jonesSlopes D o ∪ Slope.lowerJonesSlopes D o := by
    rintro D o L hD ⟨P, -, -, hP⟩ ⟨Q, -, -, hQ⟩
    rw [hD.degreeSlopes_eq_range hP, hD.lowerDegreeSlopes_eq_range hQ, hD.jonesSlopes_eq_range hP,
      hD.lowerJonesSlopes_eq_range hQ]
  refine ⟨fun D o hD => ?_, hmax, hmin⟩
  rw [key hD (hmax hD) (hmin hD)]
  refine Slope.slope_conjecture_connectedSum_proved K₁ K₂ K hK D₁ o₁ hD₁ D₂ o₂ hD₂ D o hD ?_ ?_
  · rw [← key hD₁ (h₁.maxQDegree hD₁) (h₁.minQDegree hD₁)]
    exact h₁.satisfiesSlopeConjecture D₁ o₁ hD₁
  · rw [← key hD₂ (h₂.maxQDegree hD₂) (h₂.minQDegree hD₂)]
    exact h₂.satisfiesSlopeConjecture D₂ o₂ hD₂

end FurtherTheorems

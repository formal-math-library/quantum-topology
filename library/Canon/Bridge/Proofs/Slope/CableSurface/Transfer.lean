/-
Surfaces pass from a knot of the sphere to its cables.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Slope.CableSurface.Main
import Canon.Other.Proofs.Lemmas.Knot.Cable.Mirror

/-!
# The transfer of surfaces to cables of knots of the sphere

For a `(p, q)`-cable, `|q| ≥ 2`, of a knot of the 3-sphere that is not trivial, Jones surfaces and
boundary slopes of the knot of slope `r ≠ p / q` give those of slope `q ^ 2 r` of the cable.

## Main results

* `Knot.IsCable.hasJonesSurface_of_ne`
* `Knot.IsCable.isBoundarySlope_of_ne`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Knot

variable {K C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- A cable of a knot of the sphere that is not trivial, read through knots of space, with a
positive winding number. -/
theorem IsCable.exists_natCast (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB unknot.toSphere) :
    ∃ (P : ℤ) (Q : ℕ) (k c : Canon.Knot), 2 ≤ Q ∧ (Q : ℚ) = |(q : ℚ)| ∧
      (∀ r : ℚ, |(P : ℚ) - Q * r| = |(p : ℚ) - q * r|) ∧ Canon.Knot.IsCable P Q k c ∧
      Canon.AreAmbientIsotopic k.1.sphereImage K.carrier ∧
      Canon.AreAmbientIsotopic c.1.sphereImage C.carrier ∧ ¬ k.1.IsUnknot := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨c, hc⟩ := Link.exists_isotopic_toSphere C
  have hknot : ¬ k.toPeriodOneKnot.1.IsUnknot := fun h =>
    hK (hk.trans (Link.isotopic_toSphere_iff.2 (Link.isUnknot_toPeriodOne_iff.1 h)))
  have hk' := hk.areAmbientIsotopic_carrier.symm
  have hc' := hc.areAmbientIsotopic_carrier.symm
  rw [← Link.sphereImage_toPeriodOne] at hk' hc'
  obtain ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩ := hC.toOther hk hc
  rcases abs_cases q with ⟨e, -⟩ | ⟨e, -⟩
  · refine ⟨p, q.toNat, k.toPeriodOneKnot, c.toPeriodOneKnot, by omega, ?_, fun r => ?_, ?_,
      hk', hc', hknot⟩
    · rw [← Int.cast_abs, e]
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q)
    · rw [show ((q.toNat : ℕ) : ℚ) = (q : ℚ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ q)]
    · rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩
  · have hcast : (((-q).toNat : ℕ) : ℚ) = ((-q : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -q)
    refine ⟨-p, (-q).toNat, k.toPeriodOneKnot, c.toPeriodOneKnot, by omega, ?_, fun r => ?_, ?_,
      hk', hc', hknot⟩
    · rw [hcast, ← e, Int.cast_abs]
    · rw [hcast, Int.cast_neg, Int.cast_neg, ← abs_neg]
      congr 1
      ring
    · rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨hco.neg_neg, τ, L, h1, h2, h3, h4, Canon.cablePattern_neg_neg p q ▸ h5, h6⟩

/-- **Jones surfaces of a cable.**  A Jones surface of slope `r ≠ p / q` and ratio `x` of a
non-trivial knot gives one of slope `q ^ 2 r` and ratio `|q| x - (|q| - 1) |p - q r|` of its
`(p, q)`-cable. -/
theorem IsCable.hasJonesSurface_of_ne (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB unknot.toSphere) {r x : ℚ} (hr : (p : ℚ) / q ≠ r)
    (h : HasJonesSurface K r x) :
    HasJonesSurface C ((q : ℚ) ^ 2 * r)
      (|(q : ℚ)| * x - (|(q : ℚ)| - 1) * |(p : ℚ) - q * r|) := by
  obtain ⟨P, Q, k, c, hQ, hQq, habs, hcab, hk, hc, hu⟩ := hC.exists_natCast hq hK
  have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun e => by simp [e] at hq
  have hne : (P : ℚ) ≠ Q * r := fun e => hr <| by
    have := habs r
    rw [e, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at this
    rw [this, mul_div_cancel_left₀ _ hq0]
  have := hcab.hasJonesSurface hQ hk hc hu h hne
  rwa [habs, hQq, sq_abs] at this

/-- A boundary slope `r ≠ p / q` of a non-trivial knot gives the boundary slope `q ^ 2 r` of its
`(p, q)`-cable. -/
theorem IsCable.isBoundarySlope_of_ne (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB unknot.toSphere) {r : ℚ} (hr : (p : ℚ) / q ≠ r)
    (h : IsBoundarySlope (Manifold.sphereOrientation 3) K r.num r.den) :
    IsBoundarySlope (Manifold.sphereOrientation 3) C ((q : ℚ) ^ 2 * r).num
      ((q : ℚ) ^ 2 * r).den := by
  obtain ⟨P, Q, k, c, hQ, hQq, habs, hcab, hk, hc, hu⟩ := hC.exists_natCast hq hK
  have hq0 : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun e => by simp [e] at hq
  have hrd : ((r.num : ℤ) : ℚ) / ((r.den : ℤ) : ℚ) = r := by
    rw [Int.cast_natCast, Rat.num_div_den]
  have hne : (P : ℚ) ≠ Q * (((r.num : ℤ) : ℚ) / ((r.den : ℤ) : ℚ)) := fun e => hr <| by
    rw [hrd] at e
    have := habs r
    rw [e, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at this
    rw [this, mul_div_cancel_left₀ _ hq0]
  obtain ⟨x, hx⟩ := hcab.exists_hasJonesSurface_of_isBoundarySlope hQ hk hc hu
    (Int.natCast_ne_zero.2 r.den_nz) h hne
  rw [hrd, hQq, sq_abs] at hx
  exact hx.isBoundarySlope_num_den

end Knot

end

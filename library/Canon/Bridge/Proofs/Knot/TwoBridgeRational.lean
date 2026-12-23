import Canon.Bridge.Proofs.Knot.BridgePlat.PlatShape
import Canon.Bridge.Proofs.Knot.BridgePlat.Rational
import Canon.Bridge.Proofs.Knot.BridgePlat.Slices
import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Bridge.Proofs.Knot.TwoBridgeCover
import Canon.Bridge.Proofs.Knot.TwoBridgeType
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Knot.DividingPlane
import Canon.Lemmas.Knot.TwoBridgeTrefoilCover
import Canon.Other.Proofs.Lemmas.Knot.BridgeSum.Position

/-!
# Two-bridge knots are closures of rational tangles

A knot of bridge number two is drawn as a plat of four strands, so as the closure of a rational
tangle. By the uniqueness of the double branched cover the denominator of the tangle is, up to
sign, the order of the lens space that defines the knot as a two-bridge knot.

## Main results

* `Knot.exists_isTwoBridgeOfType_of_bridgeNumber_eq_two`: a knot of bridge number two is
  two-bridge of some odd type.
* `Knot.IsTwoBridge.exists_isTwoBridgeOfType`: the type of a two-bridge knot `b(p, m)` has first
  parameter `p`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Metric Set

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A knot of bridge number two is isotopic to one whose height in period one has two peaks
above two troughs. -/
theorem exists_isTwoPeaked_of_bridgeNumber_eq_two (h : bridgeNumber K = 2) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB K' ∧
      ∃ t c, Canon.BridgePlat.IsTwoPeaked (fun s => K'.toPeriodOneKnot.curve s 2) t c := by
  obtain ⟨K', hiso, hM, hn, -, c, hhigh, hlow⟩ := exists_isotopic_bridgePosition K
  refine ⟨K', hiso, ?_⟩
  have hmax : ∀ {g : ℝ → ℝ} {s : ℝ}, IsLocalMax (fun u => g (2 * π * u)) s →
      IsLocalMax g (2 * π * s) := fun {g s} hs => by
    have hc : (2 * π : ℝ) ≠ 0 := by positivity
    rw [← mul_div_cancel_left₀ s hc] at hs
    have hs' := hs.comp_continuous (g := fun u : ℝ => u / (2 * π))
      (continuous_id.div_const _).continuousAt
    convert hs' using 1
    funext u
    simp only [Function.comp, mul_div_cancel₀ u hc]
  obtain ⟨t, ht⟩ := Canon.BridgePlat.exists_isTwoPeaked
    (K'.toPeriodOneKnot.contDiff_curve_apply 2)
    (K'.toPeriodOneKnot.periodic_curve.comp fun p => p 2)
    ((Canon.Knot.isMorse_iff _).1 ((Link.isMorse_toPeriodOne_iff K').2 hM))
    (by
      rw [← Canon.Knot.numMaxima_eq_ncard_peaks]
      have := hM.encard_heightMaxima
      rw [hn, h] at this
      exact_mod_cast this.symm)
    (c := c) (fun s hs => hhigh _ (hmax (g := K'.height 0) hs)) fun s hs => by
      have hmin := (hmax (g := fun u => -K'.height 0 u) hs).neg
      simp only [neg_neg] at hmin
      exact hlow _ hmin
  exact ⟨t, c, ht⟩

/-- A knot of bridge number two is, in period one, two-bridge of some type with odd first
parameter greater than one. -/
theorem exists_isTwoBridgeOfType_of_bridgeNumber_eq_two (h : bridgeNumber K = 2) :
    ∃ (p : ℕ) (m : ℤ), 1 < p ∧ Odd p ∧ K.toPeriodOneKnot.1.IsTwoBridgeOfType p m := by
  obtain ⟨K', hiso, t, c, hz⟩ := exists_isTwoPeaked_of_bridgeNumber_eq_two h
  obtain ⟨k, hk, t', hpos⟩ := Canon.BridgePlat.exists_isSlicedPosition _ hz
  have hKk : K.toPeriodOneKnot.1.IsIsotopic k.1 := (Link.isIsotopic_toPeriodOne hiso).trans hk
  have hu : ¬ K.toPeriodOneKnot.1.IsUnknot := fun hu => by
    have hK : K.IsotopicB unknot := Link.isUnknot_toPeriodOne_iff.1 hu
    rw [(bridgeNumber_eq_one_iff K).2 hK] at h
    omega
  have hu' : ¬ k.1.IsUnknot := fun hu' => hu (hKk.isIsotopicUnoriented.trans hu')
  obtain ⟨a, b, a₁, b₁, l, m, l₁, m₁, w₁, w₃, w₂, h₁, h₂, h₃, hw⟩ := hpos.exists_word hu'
  obtain ⟨β, nested, hplat⟩ := Canon.BridgePlat.exists_isPlatOf h₁ h₂ h₃
    (hw.of_isIsotopic (K' := K.toPeriodOneKnot) hKk.symm)
  obtain ⟨r, hr, hodd, htwo, -⟩ := Canon.BridgePlat.exists_rationalTangle_represents hplat hu
  set n := (Canon.continuedFractionPair r).1
  set d := (Canon.continuedFractionPair r).2
  refine ⟨d.natAbs, if 0 ≤ d then n else -n, by omega, Int.natAbs_odd.2 hodd, r, hr, ?_⟩
  rcases le_or_gt 0 d with hd | hd
  · exact .inl ⟨(Int.natAbs_of_nonneg hd).symm, .inl (by simp [hd, n])⟩
  · refine .inr ⟨by rw [Int.ofNat_natAbs_of_nonpos hd.le, neg_neg], .inl ?_⟩
    simp [hd.not_ge, n]

/-- A two-bridge knot `b(p, m)` of the 3-sphere, with `p` odd, is the image of a knot of space
that in period one is two-bridge of type `p, ± m'` for an odd `m'` less than `p`; and `p > 1`. -/
theorem IsTwoBridge.exists_isTwoBridgeOfType {p : ℕ} {b : ℤ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsTwoBridge p b K)
    (hp : Odd p) :
    1 < p ∧ ∃ (K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (m' : ℕ),
      K.IsotopicB K₀.toSphere ∧ Odd m' ∧ m' < p ∧
      (K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p m' ∨
        K₀.toPeriodOneKnot.1.IsTwoBridgeOfType p (-m')) := by
  obtain ⟨hpb, K₀, hiso, hbr, π₀, hπ₀⟩ := hK
  obtain ⟨q, m, hq1, hq, hqm⟩ := exists_isTwoBridgeOfType_of_bridgeNumber_eq_two hbr
  obtain ⟨hcop, K₁, hiso₁, -, π₁, hπ₁⟩ := isTwoBridge_toSphere_of_isTwoBridgeOfType hq1 hq hqm
  obtain rfl : p = q := TwoBridgeTrefoil.eq_of_homeomorph_lensSpace hp.pos hq.pos hpb hcop
    (Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic hiso₁ hπ₀ hπ₁)
  obtain ⟨m', hm'odd, hm'lt, hm'⟩ := hqm.exists_odd_lt hp hq1 hcop
  exact ⟨hq1, K₀, m', hiso, hm'odd, hm'lt, hm'⟩

end Knot

end

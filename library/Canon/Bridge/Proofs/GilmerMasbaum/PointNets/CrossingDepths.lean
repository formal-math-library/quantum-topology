/-
The crossing times of the legs as functions of the depth.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Crossings
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.RimStrip

/-!
# Crossings at varying depth

The time at which the ribbon of a leg crosses a depth next to the rim is smooth in the depth and
the height together, and moves in the direction of the sign of the leg as the depth grows.

## Main results

* `Canon.BHMVPlanar.contDiffOn_crossTime`
* `Canon.BHMVPlanar.exists_hasDerivAt_crossTime`
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize bundleSize)
open GilmerMasbaum (sectorHeight rimRadius)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {c : Fin n → ℕ} {a b : Fin g → ℕ} {q : Fin (bundleSize c)} {ε w : ℝ}
  (hε : IsThin g c ε)
  (hw : ∀ d ≤ w, (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g d ^ 2)
include hε hw

/-- The crossing time is smooth in the depth and the height. -/
theorem contDiffOn_crossTime :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => crossTime a b c q p.1 ε p.2)
      (Iic w ×ˢ Icc (-1 : ℝ) 1) := by
  have hinv := MonotoneInterpolation.contDiffOn_invFun
    (contDiff_legRise g (petalSize a) (petalSize b))
    (deriv_legRise_pos g (petalSize a) (petalSize b))
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => sectorHeight g p.1 (sectorSlope g c q ε p.2) := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sectorSlope g c q ε p.2 := by
      unfold sectorSlope
      fun_prop
    exact ((GilmerMasbaum.contDiff_rimRadius g).comp contDiff_fst).div
      ((contDiff_const.add (hs.pow 2)).sqrt fun p => by
        show (1 : ℝ) + sectorSlope g c q ε p.2 ^ 2 ≠ 0
        positivity) fun p => (GilmerMasbaum.sqrt_one_add_sq_pos _).ne'
  have hc := hinv.comp hl.contDiffOn (s := Iic w ×ˢ Icc (-1 : ℝ) 1) fun p hp =>
    let ⟨u, _, e⟩ := sectorHeight_mem_rise (a := a) (b := b) (q := q) hε (hw p.1 hp.1) hp.2
    ⟨u, e⟩
  unfold crossTime legTime
  split_ifs
  exacts [contDiffOn_const.sub hc, hc]

/-- **Deeper crossings come later or earlier by the sign of the leg.** -/
theorem exists_hasDerivAt_crossTime {d : ℝ} (hd : d ≤ w) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ v : ℝ, 0 < legSign c q * v ∧ HasDerivAt (fun d => crossTime a b c q d ε t) v d := by
  have hsm := contDiff_legRise g (petalSize a) (petalSize b)
  have hpos := deriv_legRise_pos g (petalSize a) (petalSize b)
  obtain ⟨u, -, e⟩ := sectorHeight_mem_rise (a := a) (b := b) (q := q) hε (hw d hd) ht
  set σ : ℝ → ℝ := fun d => sectorHeight g d (sectorSlope g c q ε t)
  have hσ : HasDerivAt σ (deriv σ d) d :=
    (((GilmerMasbaum.contDiff_rimRadius g).div_const _).differentiable (by simp) d).hasDerivAt
  have hneg : deriv σ d < 0 := GilmerMasbaum.deriv_sectorHeight_neg g _ d
  have hi : HasDerivAt (fun d => invFun (legRise g (petalSize a) (petalSize b)) (σ d))
      ((deriv (legRise g (petalSize a) (petalSize b)) u)⁻¹ * deriv σ d) d :=
    (MonotoneInterpolation.hasDerivAt_invFun hsm hpos u).comp_of_eq d hσ e
  have hv : (deriv (legRise g (petalSize a) (petalSize b)) u)⁻¹ * deriv σ d < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.2 (hpos u)) hneg
  unfold crossTime legTime legSign
  split_ifs
  · exact ⟨_, by linarith, hi.const_sub 1⟩
  · exact ⟨_, by linarith, hi⟩

end Canon.BHMVPlanar

end

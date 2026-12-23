/-
The times at which the ribbons of the legs cross a depth next to the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Sides
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Sectors
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Crossing times

In its window the ribbon of a leg consists of points of sectors.  It crosses every depth next to
the rim once on each of them, at a time that depends smoothly on the slope.

## Main definitions

* `Canon.BHMVPlanar.sectorSlope`: the slopes along the ribbon of a leg.
* `Canon.BHMVPlanar.crossTime`: the times of the crossings.

## Main results

* `Canon.BHMVPlanar.ribbonPoint_legStart_eq_sectorPoint`
* `Canon.BHMVPlanar.crossTime_mem`, `Canon.BHMVPlanar.snd_track_eq_sectorHeight_iff`
-/

noncomputable section

open Set Function Real
open Canon.PlanarMatching (petalSize bundleSize)
open GilmerMasbaum (sectorPoint sectorHeight rimRadius)
open scoped ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ} {c : Fin n → ℕ} {a b : Fin g → ℕ}

/-- The slope of the segment at height `t` of the ribbon of a leg of half width `ε`. -/
def sectorSlope (g : ℕ) (c : Fin n → ℕ) (q : Fin (bundleSize c)) (ε t : ℝ) : ℝ :=
  legSlope g c q + legSign c q * ε * t

/-- The time at which the segment at height `t` of the ribbon of a leg crosses the depth `w`. -/
def crossTime (a b : Fin g → ℕ) (c : Fin n → ℕ) (q : Fin (bundleSize c)) (w ε t : ℝ) : ℝ :=
  legTime c q (invFun (legRise g (petalSize a) (petalSize b))
    (sectorHeight g w (sectorSlope g c q ε t)))

/-- The slopes along a thin ribbon lie in the interval of the slopes. -/
theorem sectorSlope_mem (q : Fin (bundleSize c)) {ε t : ℝ} (hε : IsThin g c ε)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    sectorSlope g c q ε t ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g) := by
  have ht' : -(legSign c q * t) ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := ht
    rw [legSign]
    split_ifs <;> constructor <;> linarith
  convert GilmerMasbaum.strandSlope_sub_mem hε (legStrand c q).1 (legStrand c q).2.rev ht'
    using 1
  unfold sectorSlope legSlope
  ring

variable (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c)) {q : Fin (bundleSize c)}

/-- In the window the ribbon of a leg consists of points of sectors. -/
theorem ribbonPoint_legStart_eq_sectorPoint (ε t : ℝ) {u : ℝ}
    (hu : |(track D E (legStart a b c q) u).2 - crossHeight g| ≤ crossWindow g) :
    ribbonPoint ε (framedPiece D E (legStart a b c q) (0, u)) t =
      sectorPoint (sectorSlope g c q ε t) (track D E (legStart a b c q) u).2 := by
  rw [ribbonPoint_legStart, legRibbonPoint_of_abs_le q ε t hu]
  rfl

variable {w ε : ℝ} (hε : IsThin g c ε)
  (hw : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2)
include hε hw

/-- The height of a crossing is a value of the rise. -/
theorem sectorHeight_mem_rise {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ u ∈ Ioo (0 : ℝ) 1,
      legRise g (petalSize a) (petalSize b) u = sectorHeight g w (sectorSlope g c q ε t) := by
  obtain ⟨h1, h2⟩ :=
    abs_lt.1 (GilmerMasbaum.abs_sectorHeight_sub_lt (sectorSlope_mem q hε ht) hw)
  obtain ⟨e0, e1⟩ := legRise_zero_one g (petalSize a) (petalSize b)
  obtain ⟨w0, w1⟩ := crossWindow_mem g
  obtain ⟨y0, y1⟩ := crossHeight_mem g
  refine intermediate_value_Ioo zero_le_one
    (contDiff_legRise g _ _).continuous.continuousOn ⟨?_, ?_⟩
  · rw [e0]; linarith
  · rw [e1, netHeight]; linarith

/-- The crossing time lies in the piece and is smooth. -/
theorem crossTime_mem :
    ContDiffOn ℝ ∞ (crossTime a b c q w ε) (Icc (-1) 1) ∧
      MapsTo (crossTime a b c q w ε) (Icc (-1) 1) (Ioo 0 1) := by
  have hinv := MonotoneInterpolation.contDiffOn_invFun
    (contDiff_legRise g (petalSize a) (petalSize b))
    (deriv_legRise_pos g (petalSize a) (petalSize b))
  have hl : ContDiff ℝ ∞ fun t => sectorHeight g w (sectorSlope g c q ε t) :=
    (GilmerMasbaum.contDiff_sectorHeight g w).comp (by unfold sectorSlope; fun_prop)
  have hmem : MapsTo (fun t => sectorHeight g w (sectorSlope g c q ε t)) (Icc (-1) 1)
      (range (legRise g (petalSize a) (petalSize b))) := fun t ht =>
    let ⟨u, _, e⟩ := sectorHeight_mem_rise (a := a) (b := b) (q := q) hε hw ht
    ⟨u, e⟩
  have hc := hinv.comp hl.contDiffOn hmem
  refine ⟨?_, fun t ht => ?_⟩
  · unfold crossTime legTime
    split_ifs
    exacts [contDiffOn_const.sub hc, hc]
  · obtain ⟨u, hu, e⟩ := sectorHeight_mem_rise (a := a) (b := b) (q := q) hε hw ht
    rw [crossTime, ← e, Function.leftInverse_invFun (strictMono_legRise g _ _).injective u]
    unfold legTime
    split_ifs
    exacts [⟨by linarith [hu.2], by linarith [hu.1]⟩, hu]

/-- At the crossing time the leg is at the height of the crossing. -/
theorem snd_track_crossTime {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (track D E (legStart a b c q) (crossTime a b c q w ε t)).2 =
      sectorHeight g w (sectorSlope g c q ε t) := by
  obtain ⟨u, -, e⟩ := sectorHeight_mem_rise (a := a) (b := b) (q := q) hε hw ht
  have hinv : legTime c q (crossTime a b c q w ε t) = u := by
    rw [crossTime, ← e, Function.leftInverse_invFun (strictMono_legRise g _ _).injective u]
    unfold legTime
    split_ifs <;> ring
  rw [track_legStart, hinv]
  exact e

/-- **The crossing.**  A leg is at the height of a crossing only at the crossing time. -/
theorem snd_track_eq_sectorHeight_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {u : ℝ} :
    (track D E (legStart a b c q) u).2 = sectorHeight g w (sectorSlope g c q ε t) ↔
      u = crossTime a b c q w ε t := by
  refine ⟨fun h => ?_, fun h => h ▸ snd_track_crossTime D E hε hw ht⟩
  have h2 := h.trans (snd_track_crossTime (q := q) D E hε hw ht).symm
  rw [track_legStart, track_legStart] at h2
  have h3 := (strictMono_legRise g (petalSize a) (petalSize b)).injective h2
  unfold legTime at h3
  split_ifs at h3 <;> linarith

end Canon.BHMVPlanar

end

/-
The triple of fixed circles and two waves in the same bands.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Signs.Finger.WaveTriple

/-!
# The triple of two waves

Two waves agree only where their difference vanishes, so fixed circles that keep away from those
points of the graphs have no common point with both.  Bands may be recentred on the graph of a
small wave, and the graph of a nearby one then has mean zero in them.  So if the fixed circles and
the first graphs have a witness outside the bands, the three families make an admissible triple,
even where the fixed circles are not transverse to the cores.

## Main results

* `FarFloer.Based.Isotopy.inter_waves_eq_empty`: no common point.
* `FarFloer.Based.Isotopy.isAdmissible_waveTriple`: admissibility.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based.Isotopy

open FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve wave waveGraph abs_wave_le
  periodic_wave contDiff_wave integral_wave wave_sub)

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {K : Set S}
  {G : Fin d → ℝ × ℝ → S}

/-- Two waves meet only where their difference vanishes, so no point is on both and in a set
that avoids those points of the second. -/
theorem inter_waves_eq_empty (hG : IsBandFamily K G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {A : Set S}
    (hA : ∀ i t, wave (v - v') t = 0 → G i (t, wave v' t) ∉ A) :
    A ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨hxA, hx⟩, hx'⟩ => ?_
  simp only [circleSet, mem_iUnion, hG.range_bandCurve, mem_range] at hx hx'
  obtain ⟨i, s, hs⟩ := hx
  obtain ⟨j, t, ht⟩ := hx'
  obtain ⟨-, -, h0⟩ := hG.exists_eq_of_mem hv hv' (hs.trans ht.symm)
  exact hA j t h0 (by rw [← ht] at hxA; exact hxA)

end

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v v' : ℝ × ℝ} {a : Fin D.d → Circle → D.Surface}

/-- **The triple of two waves is admissible** when the fixed circles and the first graphs have a
witness outside the bands and the waves are near the cores and each other. -/
theorem isAdmissible_waveTriple (hG : IsBandFamily (range D.w ∪ Q) G)
    (hsum : |v.1| + |v.2| + (|v'.1 - v.1| + |v'.2 - v.2|) < 1)
    (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D (bandCurve G v))
    (hc : IsDiagramFamily D (bandCurve G v')) (hab : CurveFamily.Crosses a (bandCurve G v))
    (hbc : CurveFamily.Crosses (bandCurve G v) (bandCurve G v'))
    (hac : CurveFamily.Crosses a (bandCurve G v'))
    (h3 : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (hwit : IsCircleWitness (range D.w) Q a (bandCurve G v)) :
    (withTriple ha hb hc hab hbc hac h3).IsAdmissible := by
  set M := withTriple ha hb hc hab hbc hac h3
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hv : |v.1| + |v.2| < 1 := by linarith [abs_nonneg (v'.1 - v.1), abs_nonneg (v'.2 - v.2)]
  have hne : v ≠ v' := fun e => by
    subst e
    have hi : ∀ i : Fin D.d, False := fun i =>
      hbc i i 1 1 rfl (by simp [Complex.mul_im]; ring)
    exact hi ⟨0, D.d_pos⟩
  have hzero : ∀ {φ : D.Surface → ℤ}, M.IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ i, ⋃ r, range (M.curve i r), 0 ≤ φ p) →
      ∀ p ∉ ⋃ i, ⋃ r, range (M.curve i r), φ p = 0 := fun {φ} hφ hpos p hp => by
    have hall : ∀ i, p ∉ ⋃ r, range (M.curve i r) := fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
    have hb0 : (range D.w).Nonempty :=
      let ⟨m, _, _⟩ := M.component 0 p (hall 0)
      ⟨_, mem_range_self m⟩
    exact Signs.eq_zero_of_nonneg_waves hG hv (by linarith) hne (M.isCurveFamily_curve 0) h3
      (M.finite_inter (show (0 : Fin 3) ≠ 2 by decide))
      (fun y hy => exists_crossingChart (withCircles ha hb hab) hy) Subset.rfl hb0 hwit
      hφ.isSplit (fun y hy => (hφ 0).2.1 y hy)
      (fun x hx => hpos x fun hm => (mem_iUnion.1 hm).elim hx) hall
  intro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra hneg
    push Not at hneg
    exact hne (neg_eq_zero.1 (hzero hφ.neg (fun x hx => neg_nonneg.2 (hneg x hx)) p hp))
  · by_contra hneg
    push Not at hneg
    exact hne (hzero hφ hneg p hp)

end FarFloer.Based.Isotopy

end

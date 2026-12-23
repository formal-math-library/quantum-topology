/-
Regions cut off the closed half plane by one arc.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonStraightening
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Regions under arcs of the half plane

An arc of the closed upper half plane with both ends on the axis cuts off a compact region over
the interval between its ends.  A connected subset of the half plane that avoids the arc lies in
the region or outside it, and the region lies in every closed convex set containing the arc.

The arcs used for lunes are pieces of one curve between two times.

## Main results

* `BorderedFloer.CurveFloer.IsArcRegion`: the region under an arc.
* `BorderedFloer.CurveFloer.exists_isArcRegion`: it exists.
* `BorderedFloer.CurveFloer.IsArcRegion.subset_of_convex`: it lies in the closed convex sets
  around the arc.
* `BorderedFloer.CurveFloer.isHalfPlaneArc_timeArc`: pieces of a curve as arcs.
-/

open Complex Set Filter Metric
open Canon.PlaneCurves (IsHalfPlaneArc semicircle)
open scoped Topology ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The closed upper half plane. -/
abbrev closedUpper : Set ℂ := {z | 0 ≤ z.im}

/-- The region `R` is the one that the arc `u` cuts off the closed upper half plane: it is compact,
contains the arc, meets the axis in the interval between the ends, is open in the half plane away
from the arc, and no connected subset of the half plane off the arc leaves it. -/
structure IsArcRegion (u : ℝ → ℂ) (R : Set ℂ) : Prop where
  isCompact : IsCompact R
  subset_closedUpper : R ⊆ closedUpper
  mem_axis : ∀ z : ℂ, z.im = 0 → (z ∈ R ↔ z.re ∈ uIcc (u 0).re (u 1).re)
  image_subset : u '' Icc 0 1 ⊆ R
  mem_nhds : ∀ z ∈ R, z ∉ u '' Icc 0 1 → R ∈ 𝓝[closedUpper] z
  subset_of_isPreconnected : ∀ S, IsPreconnected S → S ⊆ closedUpper →
    Disjoint S (u '' Icc 0 1) → (S ∩ R).Nonempty → S ⊆ R

/-- Every arc of the half plane cuts off a region. -/
theorem exists_isArcRegion {u : ℝ → ℂ} (hu : IsHalfPlaneArc u) : ∃ R, IsArcRegion u R := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hfix, hhalf, himg⟩ := hu.exists_straightening
  set m : ℝ := ((u 0).re + (u 1).re) / 2 with hm
  set c : ℝ := |(u 0).re - (u 1).re| / 2 with hc
  set D : Set ℂ := {w | 0 ≤ w.im ∧ ‖w - m‖ ≤ c} with hD
  have hmemR : ∀ z, z ∈ F ⁻¹' D ↔ 0 ≤ z.im ∧ ‖F z - m‖ ≤ c := fun z => by
    simp only [mem_preimage, hD, mem_ofPred_eq, hhalf]
  have harc : ∀ {z : ℂ}, 0 ≤ z.im → z ∉ u '' Icc 0 1 → ‖F z - m‖ ≠ c := fun {z} hz hzu h => by
    have hzs : F z ∈ F '' (u '' Icc 0 1) := himg.symm ▸ ⟨(hhalf z).2 hz, h⟩
    exact hzu ((Function.LeftInverse.injective hGF).mem_set_image.1 hzs)
  have hDc : IsCompact D := by
    refine (isCompact_closedBall (m : ℂ) c).of_isClosed_subset ?_ fun w hw => ?_
    · exact (isClosed_le continuous_const continuous_im).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    · exact mem_closedBall_iff_norm.2 hw.2
  refine ⟨F ⁻¹' D, ?_, fun z hz => ((hmemR z).1 hz).1, fun z hz => ?_, ?_, ?_, ?_⟩
  · have hpre : F ⁻¹' D = G '' D := by
      ext z
      exact ⟨fun h => ⟨F z, h, hGF z⟩, fun ⟨w, hw, hwz⟩ => by
        rw [mem_preimage, ← hwz, hFG w]; exact hw⟩
    rw [hpre]
    exact hDc.image hG.continuous
  · rw [hmemR, hfix z hz, and_iff_right hz.ge, ← Complex.abs_re_eq_norm.2 (by simp [hz])]
    simp only [sub_re, ofReal_re, hm, hc]
    rcases le_total (u 0).re (u 1).re with h | h
    · rw [uIcc_of_le h, mem_Icc, abs_le, abs_of_nonpos (by linarith)]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · rw [uIcc_of_ge h, mem_Icc, abs_le, abs_of_nonneg (by linarith)]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro z hz
    have hFz : F z ∈ semicircle m c := himg ▸ mem_image_of_mem F hz
    exact (hmemR z).2 ⟨(hhalf z).1 hFz.1, hFz.2.le⟩
  · intro z hz hzu
    obtain ⟨hzi, hzn⟩ := (hmemR z).1 hz
    have hopen : IsOpen {v : ℂ | ‖F v - m‖ < c} :=
      isOpen_lt ((hF.continuous.sub continuous_const).norm) continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (lt_of_le_of_ne hzn (harc hzi hzu))),
      self_mem_nhdsWithin] with v hv hvi
    exact (hmemR v).2 ⟨hvi, hv.le⟩
  · intro S hS hSup hSu ⟨z, hzS, hzR⟩ w hw
    refine (hmemR w).2 ⟨hSup hw, le_of_lt ?_⟩
    have hup : ∀ v ∈ F '' S, 0 ≤ v.im := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hhalf v).2 (hSup hv)
    have hdis : Disjoint (F '' S) (semicircle m c) := by
      rw [← himg]
      exact hSu.image (Function.LeftInverse.injective hGF).injOn (subset_univ _) (subset_univ _)
    exact (Canon.PlaneCurves.norm_lt_iff_of_isPreconnected (hS.image F hF.continuous.continuousOn)
      hup hdis (mem_image_of_mem F hzS) (mem_image_of_mem F hw)).1
      (lt_of_le_of_ne ((hmemR z).1 hzR).2 (harc (hSup hzS) (disjoint_left.1 hSu hzS)))

namespace IsArcRegion

variable {u v : ℝ → ℂ} {R R' : Set ℂ}

/-- The region under an arc lies in each closed convex set that contains the arc. -/
theorem subset_of_convex (hR : IsArcRegion u R) (h0 : (u 0).im = 0) {C : Set ℂ}
    (hC : Convex ℝ C) (hCcl : IsClosed C) (huC : u '' Icc 0 1 ⊆ C) : R ⊆ C := by
  intro z hz
  by_contra hzn
  obtain ⟨φ, t, hlt, htz⟩ := geometric_hahn_banach_closed_point hC hCcl hzn
  have hsub : ∀ y ∈ C, φ y < φ z := fun y hy => (hlt y hy).trans htz
  -- some direction of the closed half plane increases `φ`
  obtain ⟨w, hwi, hwφ⟩ : ∃ w : ℂ, 0 ≤ w.im ∧ 0 < φ w := by
    by_contra! hneg
    have h1r : φ 1 ≤ 0 := hneg 1 (by simp)
    have h1l : φ (-1) ≤ 0 := hneg (-1) (by simp)
    have hI : φ I ≤ 0 := hneg I (by simp)
    rw [map_neg] at h1l
    have hu0 : u 0 ∈ C := huC (mem_image_of_mem u (by simp))
    have hφ : ∀ y : ℂ, φ y = y.im * φ I := fun y => by
      rw [FloerAnalysis.CPT.apply_eq_re_im φ y, show φ 1 = 0 by linarith]
      simp
    have := hsub _ hu0
    rw [hφ, hφ z, h0, zero_mul] at this
    exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hR.subset_closedUpper hz) hI))
  have hray : IsPreconnected ((fun r : ℝ => z + r • w) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hrayup : (fun r : ℝ => z + r • w) '' Ici 0 ⊆ closedUpper := by
    rintro _ ⟨r, hr, rfl⟩
    have : 0 ≤ r * w.im := mul_nonneg hr hwi
    have hz0 : 0 ≤ z.im := hR.subset_closedUpper hz
    show 0 ≤ (z + r • w).im
    simp only [add_im, smul_im, smul_eq_mul]
    linarith
  have hdis : Disjoint ((fun r : ℝ => z + r • w) '' Ici 0) (u '' Icc 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hmem
    have := hsub _ (huC hmem)
    simp only [map_add, map_smul, smul_eq_mul] at this
    nlinarith [mem_Ici.1 hr]
  have hin := hR.subset_of_isPreconnected _ hray hrayup hdis
    ⟨z, ⟨0, self_mem_Ici, by simp⟩, hz⟩
  obtain ⟨B, hB⟩ := hR.isCompact.bddAbove_image φ.continuous.continuousOn
  obtain ⟨r, hr0, hrB⟩ : ∃ r : ℝ, 0 ≤ r ∧ B < φ z + r * φ w := by
    refine ⟨(|B - φ z| + 1) / φ w, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hwφ.ne']
    linarith [le_abs_self (B - φ z)]
  have := hB (mem_image_of_mem φ (hin ⟨r, hr0, rfl⟩))
  simp only [map_add, map_smul, smul_eq_mul] at this
  linarith

/-- An arc that avoids the arc of a region and starts over its interval lies in the region. -/
theorem arc_subset (hR : IsArcRegion u R) (hv : ContinuousOn v (Icc 0 1))
    (hup : v '' Icc 0 1 ⊆ closedUpper) (hdis : Disjoint (v '' Icc 0 1) (u '' Icc 0 1))
    (h0 : (v 0).im = 0) (hin : (v 0).re ∈ uIcc (u 0).re (u 1).re) : v '' Icc 0 1 ⊆ R :=
  hR.subset_of_isPreconnected _ (isPreconnected_Icc.image v hv) hup hdis
    ⟨v 0, mem_image_of_mem v (by simp), (hR.mem_axis _ h0).2 hin⟩

/-- An arc that avoids the arc of a region and starts off its interval avoids the region. -/
theorem arc_disjoint (hR : IsArcRegion u R) (hv : ContinuousOn v (Icc 0 1))
    (hup : v '' Icc 0 1 ⊆ closedUpper) (hdis : Disjoint (v '' Icc 0 1) (u '' Icc 0 1))
    (h0 : (v 0).im = 0) (hout : (v 0).re ∉ uIcc (u 0).re (u 1).re) :
    Disjoint (v '' Icc 0 1) R := by
  rw [disjoint_left]
  intro z hz hzR
  exact hout ((hR.mem_axis _ h0).1 (hR.subset_of_isPreconnected _ (isPreconnected_Icc.image v hv)
    hup hdis ⟨z, hz, hzR⟩ (mem_image_of_mem v (by simp))))

end IsArcRegion

/-- A smooth injective curve of the plane with velocity nowhere zero that crosses the axis
transversally. -/
structure IsTransverseLine (ℓ : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ ℓ
  injective : Function.Injective ℓ
  deriv_ne : ∀ t, deriv ℓ t ≠ 0
  transverse : ∀ t, (ℓ t).im = 0 → (deriv ℓ t).im ≠ 0

/-- The curve reflected through the origin crosses the axis transversally as well. -/
theorem IsTransverseLine.neg {ℓ : ℝ → ℂ} (hℓ : IsTransverseLine ℓ) :
    IsTransverseLine (fun t => -ℓ t) := by
  have hd : ∀ t, deriv (fun t => -ℓ t) t = -deriv ℓ t := fun t => deriv.neg
  refine ⟨hℓ.contDiff.neg, fun a b h => hℓ.injective (neg_injective h), fun t => ?_,
    fun t h => ?_⟩
  · rw [hd, neg_ne_zero]
    exact hℓ.deriv_ne t
  · rw [hd, neg_im, neg_ne_zero]
    exact hℓ.transverse t (by simpa using h)

/-- The piece of the curve `ℓ` from the time `s` to the time `t`, run at constant speed. -/
def timeArc (ℓ : ℝ → ℂ) (s t : ℝ) : ℝ → ℂ := fun r => ℓ (s + r * (t - s))

@[simp]
theorem timeArc_zero (ℓ : ℝ → ℂ) (s t : ℝ) : timeArc ℓ s t 0 = ℓ s := by simp [timeArc]

@[simp]
theorem timeArc_one (ℓ : ℝ → ℂ) (s t : ℝ) : timeArc ℓ s t 1 = ℓ t := by simp [timeArc]

/-- The piece of the curve has the points of the times between its ends. -/
theorem image_timeArc (ℓ : ℝ → ℂ) (s t : ℝ) : timeArc ℓ s t '' Icc 0 1 = ℓ '' uIcc s t := by
  have h : (fun r : ℝ => s + r * (t - s)) '' Icc 0 1 = uIcc s t := by
    rw [← segment_eq_uIcc, segment_eq_image']
    refine image_congr fun r _ => ?_
    simp
  rw [← h, ← image_comp]
  rfl

/-- A piece of a transverse line between two crossings, above the axis inside, is an arc of the
half plane. -/
theorem isHalfPlaneArc_timeArc {ℓ : ℝ → ℂ} (hℓ : IsTransverseLine ℓ) {s t : ℝ} (hst : s ≠ t)
    (hpos : ∀ τ ∈ uIoo s t, 0 < (ℓ τ).im) (hs : (ℓ s).im = 0) (ht : (ℓ t).im = 0) :
    IsHalfPlaneArc (timeArc ℓ s t) := by
  have hd : ∀ r, deriv (timeArc ℓ s t) r = (t - s) • deriv ℓ (s + r * (t - s)) := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => s + r * (t - s)) (t - s) r := by
      simpa using ((hasDerivAt_id r).mul_const (t - s)).const_add s
    exact ((hℓ.contDiff.differentiable (by simp) _).hasDerivAt.scomp r h1).deriv
  have hne : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm hst)
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (hℓ.contDiff.comp (by fun_prop)).contDiffOn⟩,
    fun r _ => ?_, fun a _ b _ h => ?_, fun r hr => ?_, by simpa using hs, by simpa using ht,
    ?_, ?_⟩
  · rw [hd]
    exact smul_ne_zero hne (hℓ.deriv_ne _)
  · exact mul_right_cancel₀ hne (add_left_cancel (hℓ.injective h))
  · apply hpos
    rcases lt_or_gt_of_ne hst with h | h
    · rw [uIoo_of_lt h]
      constructor <;> nlinarith [hr.1, hr.2]
    · rw [uIoo_of_gt h]
      constructor <;> nlinarith [hr.1, hr.2]
  · rw [hd]
    simpa [hne] using hℓ.transverse s hs
  · rw [hd]
    simpa [hne] using hℓ.transverse t ht

end BorderedFloer.CurveFloer

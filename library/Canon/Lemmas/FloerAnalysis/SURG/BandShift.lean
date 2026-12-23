/-
Twisting a surface in a band about a circle.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Twisting in a band

Let `G` be band coordinates `(s, t)` on a surface, periodic in `s`, and `h` a smooth function of
`t` that takes values in the periods outside `|t| < δ`.  The map `G (s, t) ↦ G (s + h t, t)`,
continued by the identity, is a diffeomorphism of the surface: a power of the twist about the core
of the band.  The curve that winds about the meridian is the image of a longitude under such a map.

## Main definitions

* `FloerAnalysis.Surgery.bandShift`: the twist with the shift `h`.
* `FloerAnalysis.Isotopy.IsBand.shiftDiffeomorph`: it is a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A shift across the band: smooth, and a whole number of periods from `|t| = δ` on. -/
structure IsShift (δ : ℝ) (h : ℝ → ℝ) : Prop where
  lt_one : δ < 1
  contDiff : ContDiff ℝ ∞ h
  period : ∀ t, δ ≤ |t| → ∃ k : ℤ, h t = k * (2 * Real.pi)

/-- The opposite of a shift is one. -/
theorem IsShift.neg {δ : ℝ} {h : ℝ → ℝ} (hh : IsShift δ h) : IsShift δ (-h) :=
  ⟨hh.lt_one, hh.contDiff.neg, fun t ht => by
    obtain ⟨k, hk⟩ := hh.period t ht
    exact ⟨-k, by simp [hk]⟩⟩

open scoped Classical in
/-- The twist in the band `G` with the shift `h`: on the band `G (s, t) ↦ G (s + h t, t)`, and
the identity off it. -/
def bandShift (G : ℝ × ℝ → S) (h : ℝ → ℝ) (x : S) : S :=
  if hx : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = x then G (hx.choose.1 + h hx.choose.2, hx.choose.2)
  else x

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The twist fixes the points off the band. -/
theorem bandShift_of_notMem {G : ℝ × ℝ → S} (h : ℝ → ℝ) {x : S}
    (hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x) : bandShift G h x = x :=
  dif_neg fun ⟨p, hp, hpx⟩ => hx p hp hpx

end FloerAnalysis.Surgery

namespace FloerAnalysis.Isotopy.IsBand

open Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} (hG : IsBand G)

include hG

/-- The twist in band coordinates. -/
theorem bandShift_apply (h : ℝ → ℝ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    bandShift G h (G p) = G (p.1 + h p.2, p.2) := by
  have hx : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G q = G p := ⟨p, hp, rfl⟩
  rw [bandShift, dif_pos hx]
  obtain ⟨h2, k, hk⟩ := hG.injective _ p hx.choose_spec.1 hp hx.choose_spec.2
  rw [h2, show hx.choose.1 + h p.2 = p.1 + h p.2 + k * (2 * Real.pi) by linarith,
    hG.periodic_int]

/-- The twist fixes the points outside `|t| < δ`. -/
theorem bandShift_eq_self {δ : ℝ} {h : ℝ → ℝ} (hh : IsShift δ h) {x : S}
    (hx : ∀ p : ℝ × ℝ, |p.2| < δ → G p ≠ x) : bandShift G h x = x := by
  by_cases hb : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x
  · exact bandShift_of_notMem h hb
  push Not at hb
  obtain ⟨p, hp, rfl⟩ := hb
  obtain ⟨k, hk⟩ := hh.period p.2 (not_lt.1 fun hlt => hx p hlt rfl)
  rw [hG.bandShift_apply h hp, hk, hG.periodic_int]

/-- Twisting back undoes the twist. -/
theorem bandShift_neg (h : ℝ → ℝ) (x : S) : bandShift G (-h) (bandShift G h x) = x := by
  by_cases hx : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ≠ x
  · rw [bandShift_of_notMem h hx, bandShift_of_notMem _ hx]
  push Not at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [hG.bandShift_apply h hp, hG.bandShift_apply (-h) (p := (p.1 + h p.2, p.2)) hp]
  simp

/-- The closed middle of the band is closed. -/
theorem isClosed_image_middle [T2Space S] {δ : ℝ} :
    IsClosed (G '' (univ ×ˢ Icc (-δ) δ)) := by
  have e : G '' (univ ×ˢ Icc (-δ) δ) = G '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-δ) δ) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(toIcoMod Real.two_pi_pos 0 s, t), ⟨?_, ht⟩, ?_⟩
    · have h := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      exact ⟨h.1, by linarith [h.2]⟩
    · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 s
      rw [zsmul_eq_mul] at h
      conv_rhs => rw [← h, hG.periodic_int]
  rw [e]
  exact ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed

/-- The twist is smooth. -/
theorem contMDiff_bandShift [T2Space S] {δ : ℝ} {h : ℝ → ℝ} (hh : IsShift δ h) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (bandShift G h) := by
  intro x
  by_cases hx : x ∈ G '' (univ ×ˢ Icc (-δ) δ)
  · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
    have hp1 : |p.2| < 1 := (abs_le.2 hp).trans_lt hh.lt_one
    have hd := hG.isLocalDiffeomorphAt p hp1
    set V := hd.localInverse.source ∩
      hd.localInverse ⁻¹' (univ ×ˢ Ioo (-1 : ℝ) 1) with hV
    have hVo : IsOpen V := hd.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hd.localInverse_open_source (isOpen_univ.prod isOpen_Ioo)
    have hpV : G p ∈ V := by
      refine ⟨hd.localInverse_mem_source, ?_⟩
      have e : hd.localInverse (G p) = p :=
        hd.localInverse_eqOn_left hd.localInverse_mem_target
      rw [mem_preimage, e]
      exact ⟨mem_univ _, abs_lt.1 hp1⟩
    have hshear : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1 + h q.2, q.2) :=
      ((contDiff_fst.add (hh.contDiff.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
    refine (((hG.contMDiff.comp hshear).comp_contMDiffOn
      (hd.contmdiffOn_localInverse.mono inter_subset_left)).congr fun y hy => ?_).contMDiffAt
      (hVo.mem_nhds hpV)
    conv_lhs => rw [← hd.localInverse_right_inv hy.1]
    exact hG.bandShift_apply h (abs_lt.2 hy.2.2)
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hG.isClosed_image_middle.isOpen_compl.mem_nhds hx] with y hy
    exact hG.bandShift_eq_self hh fun q hq hqy =>
      hy ⟨q, ⟨mem_univ _, abs_le.1 hq.le⟩, hqy⟩

/-- The twist as a diffeomorphism. -/
def shiftDiffeomorph [T2Space S] {δ : ℝ} {h : ℝ → ℝ} (hh : IsShift δ h) :
    S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S where
  toFun := bandShift G h
  invFun := bandShift G (-h)
  left_inv := hG.bandShift_neg h
  right_inv x := by simpa using hG.bandShift_neg (-h) x
  contMDiff_toFun := hG.contMDiff_bandShift hh
  contMDiff_invFun := hG.contMDiff_bandShift hh.neg

end FloerAnalysis.Isotopy.IsBand

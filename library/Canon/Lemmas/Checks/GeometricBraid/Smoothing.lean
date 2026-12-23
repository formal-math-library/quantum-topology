/-
Smoothing a map of a square that is smooth on the boundary.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smoothing maps of a square

A continuous map of a square into an open subset of a normed space, whose values on the four sides
are smooth, constant on the two sides `s = 0` and `s = 1`, can be replaced by a smooth map into the
same open set with the same values on the sides.

## Main statements

* `Checks.GeometricBraid.exists_contDiff_square`
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace Checks.GeometricBraid

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map that interpolates between four maps of the sides of a square, the last two constant. -/
def sidePatch (p q : ℝ → F) (r t : ℝ → F) (z : ℝ × ℝ) : F :=
  (1 - z.1) • p z.2 + z.1 • q z.2 + ((1 - z.2) • r z.1 + z.2 • t z.1) -
    ((1 - z.1) • ((1 - z.2) • p 0 + z.2 • p 1) + z.1 • ((1 - z.2) • q 0 + z.2 • q 1))

/-- The interpolation is small when the maps of the sides are small. -/
theorem norm_sidePatch_le {p q r t : ℝ → F} {ε : ℝ} (hp : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ ≤ ε)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, ‖q s‖ ≤ ε) (hr : ∀ s ∈ Icc (0 : ℝ) 1, ‖r s‖ ≤ ε)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, ‖t s‖ ≤ ε) {z : ℝ × ℝ} (h1 : z.1 ∈ Icc (0 : ℝ) 1)
    (h2 : z.2 ∈ Icc (0 : ℝ) 1) : ‖sidePatch p q r t z‖ ≤ 3 * ε := by
  have hc : ∀ {a b : F} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ‖a‖ ≤ ε → ‖b‖ ≤ ε →
      ‖(1 - u) • a + u • b‖ ≤ ε := fun {a b u} hu ha hb => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
    nlinarith [hu.1, hu.2]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine (norm_sub_le _ _).trans ?_
  have e1 := hc h1 (hp _ h2) (hq _ h2)
  have e2 := hc h2 (hr _ h1) (ht _ h1)
  have e3 := hc h1 (hc h2 (hp _ h01) (hp _ h11)) (hc h2 (hq _ h01) (hq _ h11))
  linarith [norm_add_le ((1 - z.1) • p z.2 + z.1 • q z.2) ((1 - z.2) • r z.1 + z.2 • t z.1)]

/-- The interpolation between smooth maps is smooth. -/
theorem contDiff_sidePatch {p q r t : ℝ → F} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (ht : ContDiff ℝ ∞ t) : ContDiff ℝ ∞ (sidePatch p q r t) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.1 := contDiff_const.sub contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - z.2 := contDiff_const.sub contDiff_snd
  exact (((h1.smul (hp.comp contDiff_snd)).add (contDiff_fst.smul (hq.comp contDiff_snd))).add
    ((h2.smul (hr.comp contDiff_fst)).add (contDiff_snd.smul (ht.comp contDiff_fst)))).sub
    ((h1.smul ((h2.smul contDiff_const).add (contDiff_snd.smul contDiff_const))).add
      (contDiff_fst.smul ((h2.smul contDiff_const).add (contDiff_snd.smul contDiff_const))))

/-- **Smoothing a map of a square.**  A continuous map of the unit square into an open set, smooth
on two opposite sides and constant on the others, can be replaced by a smooth map into the open set
with the same values on the sides. -/
theorem exists_contDiff_square {U : Set F} (hU : IsOpen U) {K : ℝ × ℝ → F}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1))
    (hKU : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K z ∈ U) {A B : ℝ → F} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) {a b : F} (h0 : ∀ s ∈ Icc (0 : ℝ) 1, K (0, s) = A s)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, K (1, s) = B s) (ha : ∀ v ∈ Icc (0 : ℝ) 1, K (v, 0) = a)
    (hb : ∀ v ∈ Icc (0 : ℝ) 1, K (v, 1) = b) :
    ∃ Γ : ℝ × ℝ → F, ContDiff ℝ ∞ Γ ∧ (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Γ z ∈ U) ∧
      (∀ s, Γ (0, s) = A s) ∧ (∀ s, Γ (1, s) = B s) ∧ (∀ v, Γ (v, 0) = a) ∧ ∀ v, Γ (v, 1) = b := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA0 : A 0 = a := (h0 0 h01).symm.trans (ha 0 h01)
  have hB0 : B 0 = a := (h1 0 h01).symm.trans (ha 1 h11)
  have hA1 : A 1 = b := (h0 1 h11).symm.trans (hb 0 h01)
  have hB1 : B 1 = b := (h1 1 h11).symm.trans (hb 1 h11)
  -- a margin
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hK).exists_thickening_subset_open hU (image_subset_iff.2 hKU)
  -- the map, extended to the plane, and a smooth map near it
  let c : ℝ × ℝ → ℝ × ℝ := fun z => (max 0 (min 1 z.1), max 0 (min 1 z.2))
  have hcm : ∀ z, c z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun z =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hci : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, c z = z := fun z hz => by
    show (max 0 (min 1 z.1), max 0 (min 1 z.2)) = z
    rw [min_eq_right hz.1.2, max_eq_right hz.1.1, min_eq_right hz.2.2, max_eq_right hz.2.1]
  have hf : Continuous (K ∘ c) := hK.comp_continuous
    ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))) hcm
  obtain ⟨g, hg, hgf, -⟩ := hf.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => δ / 5)
    continuous_const fun _ => by positivity
  have hgK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖K z - g z‖ ≤ δ / 5 := fun z hz => by
    have h := (hgf z).le
    rwa [Function.comp_apply, hci z hz, dist_comm, dist_eq_norm] at h
  have hgv : ∀ v : ℝ, ContDiff ℝ ∞ fun s => g (v, s) := fun v =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hgs : ∀ s : ℝ, ContDiff ℝ ∞ fun v => g (v, s) := fun s =>
    hg.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨fun z => g z + sidePatch (fun s => A s - g (0, s)) (fun s => B s - g (1, s))
    (fun v => a - g (v, 0)) (fun v => b - g (v, 1)) z, hg.add (contDiff_sidePatch
      (hA.sub (hgv 0)) (hB.sub (hgv 1)) (contDiff_const.sub (hgs 0)) (contDiff_const.sub (hgs 1))),
    fun z hz => hsub (mem_thickening_iff.2 ⟨K z, mem_image_of_mem K hz, ?_⟩), fun s => ?_,
    fun s => ?_, fun v => ?_, fun v => ?_⟩
  · have hs := norm_sidePatch_le (p := fun s => A s - g (0, s)) (q := fun s => B s - g (1, s))
      (r := fun v => a - g (v, 0)) (t := fun v => b - g (v, 1)) (ε := δ / 5)
      (fun s hs => by simpa only [h0 s hs] using hgK (0, s) ⟨h01, hs⟩)
      (fun s hs => by simpa only [h1 s hs] using hgK (1, s) ⟨h11, hs⟩)
      (fun v hv => by simpa only [ha v hv] using hgK (v, 0) ⟨hv, h01⟩)
      (fun v hv => by simpa only [hb v hv] using hgK (v, 1) ⟨hv, h11⟩) hz.1 hz.2
    rw [dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    have := hgK z hz
    rw [norm_sub_rev] at this
    linarith
  · simp only [sidePatch, hA0, hA1]
    module
  · simp only [sidePatch, hB0, hB1]
    module
  · simp only [sidePatch, hA0, hB0]
    module
  · simp only [sidePatch, hA1, hB1]
    module

end Checks.GeometricBraid

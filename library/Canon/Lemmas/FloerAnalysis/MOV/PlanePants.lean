/-
Smooth pairs of pants read in a punctured plane, with circles collapsed onto cores.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth pairs of pants in a punctured plane model

A surface cut along circles is read as a map of the plane without punctures; a side of a circle
is a puncture at which this map, in polar coordinates, goes on smoothly across the circle.  A
round pair of pants of the plane whose holes are such punctures or round circles gives a smooth
pair of pants in the surface, bounded by the circles at the punctures and the images of the round
circles, and defined on an open neighbourhood of the model pants.

## Main results

* `FloerAnalysis.injective_fderiv_radialMap`: radial maps are immersions.
* `FloerAnalysis.exists_planePants`: the pair of pants.
-/

open Set Topology Metric Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The radial map of `ℂ` multiplying a point of norm `r` by `q r`. -/
def radialMap (q : ℝ → ℝ) (z : ℂ) : ℂ :=
  q ‖z‖ • z

/-- The norm of a radial image. -/
theorem norm_radialMap {q : ℝ → ℝ} {z : ℂ} (hq : 0 ≤ q ‖z‖) :
    ‖radialMap q z‖ = q ‖z‖ * ‖z‖ := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg hq]

/-- Where it is smooth the factor gives a smooth radial map away from zero. -/
theorem contDiffAt_radialMap {q : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hq : ContDiffAt ℝ ∞ q ‖z‖) : ContDiffAt ℝ ∞ (radialMap q) z :=
  (hq.comp z (contDiffAt_norm ℝ hz)).smul contDiffAt_id

/-- The radial map is an immersion where neither the factor nor the derivative of the radius it
gives vanishes. -/
theorem injective_fderiv_radialMap {q : ℝ → ℝ} {z : ℂ} {d : ℝ} (hz : z ≠ 0)
    (hq : HasDerivAt q d ‖z‖) (h0 : q ‖z‖ ≠ 0) (h1 : q ‖z‖ + d * ‖z‖ ≠ 0) :
    Function.Injective (fderiv ℝ (radialMap q) z) := by
  have hn : DifferentiableAt ℝ (fun y : ℂ => ‖y‖) z :=
    (contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero
  set L := fderiv ℝ (fun y : ℂ => ‖y‖) z with hL
  have hLz : L z = ‖z‖ := DifferentiableAt.fderiv_norm_self hn
  have hd : HasFDerivAt (radialMap q)
      (q ‖z‖ • ContinuousLinearMap.id ℝ ℂ + (d • L).smulRight z) z :=
    (hq.comp_hasFDerivAt z hn.hasFDerivAt).smul (hasFDerivAt_id z)
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : q ‖z‖ • v + (d * L v) • z = 0 := by simpa using hv
  have h2 := congrArg L hv'
  rw [map_add, map_smul, map_smul, map_zero, hLz, smul_eq_mul, smul_eq_mul] at h2
  have hLv : L v = 0 := by
    have : (q ‖z‖ + d * ‖z‖) * L v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h1
  rw [hLv, mul_zero, zero_smul, add_zero] at hv'
  exact (smul_eq_zero.1 hv').resolve_left h0

/-- The immersion condition for a radial map given by the new radius `h`. -/
theorem injective_fderiv_radialMap_div {h : ℝ → ℝ} {z : ℂ} {d : ℝ} (hz : z ≠ 0)
    (hh : HasDerivAt h d ‖z‖) (h0 : h ‖z‖ ≠ 0) (h1 : d ≠ 0) :
    Function.Injective (fderiv ℝ (radialMap fun r => h r / r) z) := by
  have hr := norm_ne_zero_iff.2 hz
  refine injective_fderiv_radialMap hz (hh.div (hasDerivAt_id _) hr) (div_ne_zero h0 hr) ?_
  convert h1 using 1
  simp only [mul_one]
  field_simp
  ring

/-- The norm of the image under the radial map given by the new radius. -/
theorem norm_radialMap_div {h : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) (h0 : 0 ≤ h ‖z‖) :
    ‖radialMap (fun r => h r / r) z‖ = h ‖z‖ := by
  rw [norm_radialMap (q := fun r => h r / r) (div_nonneg h0 (norm_nonneg z))]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)

/-- The collapse profile: `c` at `1 / 4`, increasing, and the identity from `1 / 2` on. -/
def collapseRadius (c r : ℝ) : ℝ :=
  r - (1 / 4 - c) * Real.smoothTransition ((1 / 2 - r) * 4)

theorem collapseRadius_quarter (c : ℝ) : collapseRadius c (1 / 4) = c := by
  rw [collapseRadius, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

theorem collapseRadius_of_half_le (c : ℝ) {r : ℝ} (h : 1 / 2 ≤ r) : collapseRadius c r = r := by
  rw [collapseRadius, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

theorem collapseRadius_le {c : ℝ} (hc : c ≤ 1 / 4) (r : ℝ) : collapseRadius c r ≤ r :=
  sub_le_self r (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

theorem collapseRadius_strictMono {c : ℝ} (hc : c ≤ 1 / 4) : StrictMono (collapseRadius c) := by
  intro r r' h
  have := Real.smoothTransition.monotone (show (1 / 2 - r') * 4 ≤ (1 / 2 - r) * 4 by linarith)
  unfold collapseRadius
  nlinarith

theorem collapseRadius_gt {c r : ℝ} (hc : c ≤ 1 / 4) (h : 1 / 4 < r) : c < collapseRadius c r :=
  (collapseRadius_quarter c).symm.trans_lt (collapseRadius_strictMono hc h)

theorem contDiff_collapseRadius (c : ℝ) : ContDiff ℝ ∞ (collapseRadius c) :=
  contDiff_id.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).mul contDiff_const)))

theorem deriv_collapseRadius_pos {c : ℝ} (hc : c ≤ 1 / 4) (r : ℝ) :
    0 < deriv (collapseRadius c) r := by
  set σ : ℝ → ℝ := fun r => (1 / 4 - c) * Real.smoothTransition ((1 / 2 - r) * 4) with hσ
  have hd : DifferentiableAt ℝ σ r :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).mul contDiff_const))).differentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)) r
  have hmono : Antitone σ := fun a b hab => by
    have := Real.smoothTransition.monotone (show (1 / 2 - b) * 4 ≤ (1 / 2 - a) * 4 by linarith)
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have : deriv (collapseRadius c) r = 1 - deriv σ r :=
    ((hasDerivAt_id r).sub hd.hasDerivAt).deriv
  rw [this]
  linarith [hmono.deriv_nonpos (x := r)]

/-- The radial squeeze about `w` taking the circle of radius `1 / 4` to that of radius `c`. -/
def holeSqueeze (w : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  w + radialMap (fun r => collapseRadius c r / r) (z - w)

/-- The annular coordinate at a hole: its circle goes to the unit circle. -/
def holeCoord (w : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  radialMap (fun r => (1 + (collapseRadius c r - c)) / r) (z - w)

theorem holeSqueeze_of_half_le (w : ℂ) (c : ℝ) {z : ℂ} (h : 1 / 2 ≤ ‖z - w‖) :
    holeSqueeze w c z = z := by
  rw [holeSqueeze, radialMap, collapseRadius_of_half_le c h, div_self (by linarith), one_smul,
    add_sub_cancel]

theorem norm_holeSqueeze_sub {w : ℂ} {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) {z : ℂ}
    (h : 1 / 4 < ‖z - w‖) : ‖holeSqueeze w c z - w‖ = collapseRadius c ‖z - w‖ := by
  rw [holeSqueeze, add_sub_cancel_left, norm_radialMap_div (norm_ne_zero_iff.1 (by linarith))
    (hc₀.trans (collapseRadius_gt hc h).le)]

theorem injOn_holeSqueeze (w : ℂ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) :
    InjOn (holeSqueeze w c) {z | 1 / 4 < ‖z - w‖} := by
  intro z hz z' hz' e
  have hn := congrArg (fun y => ‖y - w‖) e
  rw [norm_holeSqueeze_sub hc₀ hc hz, norm_holeSqueeze_sub hc₀ hc hz'] at hn
  have hr := (collapseRadius_strictMono hc).injective hn
  simp only [holeSqueeze, add_right_inj, radialMap, ← hr] at e
  exact sub_left_injective (b := w) (smul_right_injective ℂ
    (div_ne_zero (hc₀.trans_lt (collapseRadius_gt hc hz)).ne'
      (show ‖z - w‖ ≠ 0 by linarith [show (1 : ℝ) / 4 < ‖z - w‖ from hz])) e)

theorem contDiffAt_holeSqueeze {w : ℂ} (c : ℝ) {z : ℂ} (h : z ≠ w) :
    ContDiffAt ℝ ∞ (holeSqueeze w c) z :=
  contDiffAt_const.add ((contDiffAt_radialMap (sub_ne_zero.2 h)
    ((contDiff_collapseRadius c).contDiffAt.div contDiffAt_id
      (norm_ne_zero_iff.2 (sub_ne_zero.2 h)))).comp z (contDiffAt_id.sub contDiffAt_const))

theorem contDiffAt_holeCoord {w : ℂ} (c : ℝ) {z : ℂ} (h : z ≠ w) :
    ContDiffAt ℝ ∞ (holeCoord w c) z :=
  (contDiffAt_radialMap (sub_ne_zero.2 h)
    ((contDiffAt_const.add ((contDiff_collapseRadius c).contDiffAt.sub contDiffAt_const)).div
      contDiffAt_id (norm_ne_zero_iff.2 (sub_ne_zero.2 h)))).comp z
    (contDiffAt_id.sub contDiffAt_const)

theorem injective_fderiv_holeSqueeze {w : ℂ} {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) {z : ℂ}
    (h : 1 / 4 < ‖z - w‖) : Function.Injective (fderiv ℝ (holeSqueeze w c) z) := by
  have e : holeSqueeze w c =
      fun z => w + radialMap (fun r => collapseRadius c r / r) (z - w) := rfl
  rw [e, fderiv_const_add, fderiv_comp_sub]
  exact injective_fderiv_radialMap_div (norm_ne_zero_iff.1 (by linarith))
    ((contDiff_collapseRadius c).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt
    (hc₀.trans_lt (collapseRadius_gt hc h)).ne' (deriv_collapseRadius_pos hc _).ne'

theorem injective_fderiv_holeCoord {w : ℂ} {c : ℝ} (hc : c ≤ 1 / 4) {z : ℂ} (hz : z ≠ w)
    (h : c - 1 < collapseRadius c ‖z - w‖) :
    Function.Injective (fderiv ℝ (holeCoord w c) z) := by
  have e : holeCoord w c =
      fun z => radialMap (fun r => (1 + (collapseRadius c r - c)) / r) (z - w) := rfl
  have hd := ((contDiff_collapseRadius c).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    ‖z - w‖).hasDerivAt
  rw [e, fderiv_comp_sub]
  exact injective_fderiv_radialMap_div (sub_ne_zero.2 hz) ((hd.sub_const c).const_add 1)
    (by linarith : (1 + (collapseRadius c ‖z - w‖ - c)) ≠ 0) (deriv_collapseRadius_pos hc _).ne'

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- An immersion after an immersion of the plane is an immersion. -/
theorem injective_mfderiv_comp_plane {g : ℂ → X} {ψ : ℂ → ℂ} {z : ℂ}
    (hψ : ContDiffAt ℝ ∞ ψ z) (hψ' : Function.Injective (fderiv ℝ ψ z))
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g (ψ z))
    (hg' : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I g (ψ z))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (g ∘ ψ) z) := by
  rw [mfderiv_comp z (hg.mdifferentiableAt (by simp))
    (hψ.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hg'.comp hψ'

/-- The annulus of half width `ε` about the unit circle. -/
def unitAnnulus (ε : ℝ) : Set ℂ :=
  {ζ | |‖ζ‖ - 1| < ε}

theorem isOpen_unitAnnulus (ε : ℝ) : IsOpen (unitAnnulus ε) :=
  isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const)) continuous_const

/-- In the plane model `g` the circle of radius `c` about `w` (for `c = 0` the puncture `w`) is an
end at the circle `A '' sphere 0 1`: the immersion `A` of an annulus is, outside the unit circle,
the model read radially from radius `c` on. -/
structure IsSmoothEnd (I : ModelWithCorners ℝ E H) (g : ℂ → X) (w : ℂ) (c : ℝ) (A : ℂ → X)
    (ε : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < ε
  /-- The annulus misses zero. -/
  le_one : ε ≤ 1
  /-- The annulus is mapped smoothly. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ A (unitAnnulus ε)
  /-- The map of the annulus is an immersion. -/
  injective_mfderiv : ∀ ζ ∈ unitAnnulus ε, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I A ζ)
  /-- The circle is simple. -/
  injOn : InjOn A (sphere 0 1)
  /-- Outside the unit circle the annulus is the model. -/
  eq : ∀ ζ ∈ unitAnnulus ε, 1 < ‖ζ‖ → A ζ = g (w + radialMap (fun r => (r - 1 + c) / r) ζ)

/-- Near its hole the collapsed model is the end, read in the annular coordinate of the hole. -/
theorem IsSmoothEnd.apply_holeCoord {g : ℂ → X} {w : ℂ} {c : ℝ} {A : ℂ → X} {ε : ℝ}
    (hA : IsSmoothEnd I g w c A ε) (hc : c ≤ 1 / 4) {z : ℂ} (h : 1 / 4 < ‖z - w‖)
    (hε : collapseRadius c ‖z - w‖ < c + ε) :
    A (holeCoord w c z) = g (holeSqueeze w c z) := by
  have h0 := collapseRadius_gt hc h
  have hz : z - w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hn : ‖holeCoord w c z‖ = 1 + (collapseRadius c ‖z - w‖ - c) :=
    norm_radialMap_div (h := fun r => 1 + (collapseRadius c r - c)) hz
      (show (0 : ℝ) ≤ 1 + (collapseRadius c ‖z - w‖ - c) by linarith)
  rw [hA.eq _ (show |_ - 1| < ε by rw [hn, abs_of_pos] <;> linarith) (by rw [hn]; linarith)]
  congr 1
  rw [holeSqueeze, radialMap, hn, holeCoord, radialMap, radialMap, smul_smul]
  congr 2
  field_simp [show (1 + (collapseRadius c ‖z - w‖ - c)) ≠ 0 by linarith,
    norm_ne_zero_iff.2 hz]
  ring

/-- The open round pants inside the disc of radius `3`, with holes of radius `c₀` about `0` and
`c₁` about `1`. -/
def roundPants (c₀ c₁ : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 3 ∧ c₀ < ‖z‖ ∧ c₁ < ‖z - 1‖}

theorem one_sub_norm_sub_one_le (z : ℂ) : 1 - ‖z - 1‖ ≤ ‖z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (1 - z)
  rw [norm_one, norm_sub_rev 1 z, sub_sub_cancel] at h
  exact h

theorem mem_discWithHoles_two {z : ℂ} :
    z ∈ Manifold3.discWithHoles 2 ↔ ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := by
  constructor
  · rintro ⟨h3, h⟩
    exact ⟨by norm_num at h3 ⊢; linarith, by simpa using h 0 (by norm_num),
      by simpa using h 1 (by norm_num)⟩
  · rintro ⟨a, b, c⟩
    refine ⟨by norm_num; linarith, fun k hk => ?_⟩
    rcases k with _ | _ | k
    · simpa using b
    · simpa using c
    · omega

theorem isCompact_discWithHoles_two : IsCompact (Manifold3.discWithHoles 2) := by
  have : Manifold3.discWithHoles 2 =
      {z : ℂ | ‖z‖ ≤ 3} ∩ ({z | 1 / 4 ≤ ‖z‖} ∩ {z | 1 / 4 ≤ ‖z - 1‖}) := by
    ext z; exact mem_discWithHoles_two
  rw [this]
  exact (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))))
    fun z hz => mem_closedBall_zero_iff.2 hz.1

/-- A round pair of pants of a plane model, with its holes collapsed onto the circles of two ends,
is a smooth pair of pants of the surface on a neighbourhood of the model pants. -/
theorem exists_planePants [T2Space X] {g : ℂ → X} {V : Set ℂ} (hV : IsOpen V) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₀' : c₀ ≤ 1 / 4) (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hpV : roundPants c₀ c₁ ⊆ V) (hg : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ g V)
    (hg' : ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I g z))
    (hgi : InjOn g (roundPants c₀ c₁)) {A₀ A₁ : ℂ → X} {ε₀ ε₁ : ℝ}
    (h₀ : IsSmoothEnd I g 0 c₀ A₀ ε₀) (h₁ : IsSmoothEnd I g 1 c₁ A₁ ε₁)
    (hd₀ : Disjoint (A₀ '' sphere 0 1) (g '' roundPants c₀ c₁))
    (hd₁ : Disjoint (A₁ '' sphere 0 1) (g '' roundPants c₀ c₁))
    (hd : Disjoint (A₀ '' sphere 0 1) (A₁ '' sphere 0 1)) :
    ∃ (U : Set ℂ) (P : ℂ → X), IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn P U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ P U ∧ (∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I P ζ)) ∧
      P '' sphere 0 3 = g '' sphere 0 3 ∧ P '' sphere 0 (1 / 4) = A₀ '' sphere 0 1 ∧
      P '' sphere 1 (1 / 4) = A₁ '' sphere 0 1 ∧
      P '' Manifold3.discWithHoles 2 ⊆
        g '' roundPants c₀ c₁ ∪ A₀ '' sphere 0 1 ∪ A₁ '' sphere 0 1 := by
  classical
  set ψ : ℂ → ℂ := holeSqueeze 1 c₁ ∘ holeSqueeze 0 c₀ with hψ
  set P : ℂ → X := fun z => if ‖z - 0‖ ≤ 1 / 4 then A₀ (holeCoord 0 c₀ z)
    else if ‖z - 1‖ ≤ 1 / 4 then A₁ (holeCoord 1 c₁ z) else g (ψ z) with hPdef
  set O : Set ℂ := {z | 1 / 4 < ‖z - 0‖ ∧ 1 / 4 < ‖z - 1‖} with hO
  have hcn : ∀ w : ℂ, Continuous fun z : ℂ => ‖z - w‖ := fun w =>
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hOo : IsOpen O :=
    (isOpen_lt continuous_const (hcn 0)).inter (isOpen_lt continuous_const (hcn 1))
  -- the inner squeeze keeps the outside of the hole about one
  have hsq : ∀ z ∈ O, 1 / 4 < ‖holeSqueeze 0 c₀ z - 1‖ := by
    rintro z ⟨a, b⟩
    rcases le_or_gt (1 / 2) ‖z - 0‖ with h | h
    · rwa [holeSqueeze_of_half_le _ _ h]
    · have hn := norm_holeSqueeze_sub hc₀ hc₀' a
      have := collapseRadius_le hc₀' ‖z - 0‖
      simp only [sub_zero] at hn h this a
      linarith [one_sub_norm_sub_one_le (holeSqueeze 0 c₀ z)]
  have hψi : InjOn ψ O := (injOn_holeSqueeze 1 hc₁ hc₁').comp
    ((injOn_holeSqueeze 0 hc₀ hc₀').mono fun z hz => hz.1) hsq
  have hψd : ∀ z ∈ O, ContDiffAt ℝ ∞ ψ z ∧ Function.Injective (fderiv ℝ ψ z) := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by have := hz.1; rw [h, sub_zero, norm_zero] at this; linarith
    have hy : holeSqueeze 0 c₀ z ≠ 1 := fun h => by
      have := hsq z hz; rw [h, sub_self, norm_zero] at this; linarith
    have a := contDiffAt_holeSqueeze c₀ hz0
    have b := contDiffAt_holeSqueeze c₁ hy
    refine ⟨b.comp z a, ?_⟩
    rw [hψ, fderiv_comp z (b.differentiableAt (by simp)) (a.differentiableAt (by simp))]
    exact (injective_fderiv_holeSqueeze hc₁ hc₁' (hsq z hz)).comp
      (injective_fderiv_holeSqueeze hc₀ hc₀' hz.1)
  have hψmem : ∀ z ∈ O, ‖z‖ ≤ 3 → ψ z ∈ roundPants c₀ c₁ := by
    intro z hz h3
    have hn := norm_holeSqueeze_sub hc₀ hc₀' hz.1
    have hn' := norm_holeSqueeze_sub hc₁ hc₁' (hsq z hz)
    have h0 := collapseRadius_gt hc₀' hz.1
    have hle := collapseRadius_le hc₀' ‖z - 0‖
    set y := holeSqueeze 0 c₀ z
    simp only [sub_zero] at hn hle h0
    refine ⟨?_, ?_, ?_⟩
    · rcases le_or_gt (1 / 2) ‖y - 1‖ with h | h
      · simp only [hψ, Function.comp_apply]; rw [holeSqueeze_of_half_le _ _ h]; linarith
      · have := collapseRadius_le hc₁' ‖y - 1‖
        have := norm_le_norm_add_norm_sub' (ψ z) 1
        rw [norm_one] at this
        change ‖holeSqueeze 1 c₁ y‖ ≤ 3
        simp only [hψ, Function.comp_apply] at this
        linarith
    · rcases le_or_gt (1 / 2) ‖y - 1‖ with h | h
      · simp only [hψ, Function.comp_apply]; rw [holeSqueeze_of_half_le _ _ h]; linarith
      · have := collapseRadius_le hc₁' ‖y - 1‖
        change c₀ < ‖holeSqueeze 1 c₁ y‖
        linarith [one_sub_norm_sub_one_le (holeSqueeze 1 c₁ y)]
    · change c₁ < ‖holeSqueeze 1 c₁ y - 1‖
      rw [hn']; exact collapseRadius_gt hc₁' (hsq z hz)
  -- the three open parts
  let N : ℂ → ℝ → ℝ → Set ℂ := fun w c ε =>
    {z | 0 < ‖z - w‖ ∧ ‖z - w‖ < 1 / 2 ∧ |collapseRadius c ‖z - w‖ - c| < ε}
  have hNo : ∀ w c ε, IsOpen (N w c ε) := fun w c ε =>
    (isOpen_lt continuous_const (hcn w)).inter ((isOpen_lt (hcn w) continuous_const).inter
      (isOpen_lt (continuous_abs.comp
        (((contDiff_collapseRadius c).continuous.comp (hcn w)).sub continuous_const))
        continuous_const))
  have hPN₀ : ∀ z ∈ N 0 c₀ ε₀, P z = A₀ (holeCoord 0 c₀ z) := by
    rintro z ⟨-, h2, h3⟩
    rcases le_or_gt ‖z - 0‖ (1 / 4) with h | h
    · exact if_pos h
    · rw [h₀.apply_holeCoord hc₀' h (by linarith [le_abs_self (collapseRadius c₀ ‖z - 0‖ - c₀)])]
      have hb : 1 / 2 < ‖z - 1‖ := by
        rw [sub_zero] at h2; linarith [one_sub_norm_sub_one_le z]
      have hy : 1 / 2 ≤ ‖holeSqueeze 0 c₀ z - 1‖ := by
        have hn := norm_holeSqueeze_sub hc₀ hc₀' h
        have := collapseRadius_le hc₀' ‖z - 0‖
        simp only [sub_zero] at hn this h2
        linarith [one_sub_norm_sub_one_le (holeSqueeze 0 c₀ z)]
      simp only [hPdef, if_neg h.not_ge, if_neg (show ¬ ‖z - 1‖ ≤ 1 / 4 by linarith), hψ,
        Function.comp_apply, holeSqueeze_of_half_le 1 c₁ hy]
  have hPN₁ : ∀ z ∈ N 1 c₁ ε₁, P z = A₁ (holeCoord 1 c₁ z) := by
    rintro z ⟨-, h2, h3⟩
    have ha : 1 / 2 < ‖z - 0‖ := by rw [sub_zero]; linarith [one_sub_norm_sub_one_le z]
    have hna : ¬ ‖z - 0‖ ≤ 1 / 4 := by linarith
    rcases le_or_gt ‖z - 1‖ (1 / 4) with h | h
    · simp only [hPdef, if_neg hna, if_pos h]
    · rw [h₁.apply_holeCoord hc₁' h (by linarith [le_abs_self (collapseRadius c₁ ‖z - 1‖ - c₁)])]
      simp only [hPdef, if_neg hna, if_neg h.not_ge, hψ, Function.comp_apply,
        holeSqueeze_of_half_le 0 c₀ ha.le]
  have hend : ∀ {w : ℂ} {c ε : ℝ} {A : ℂ → X}, IsSmoothEnd I g w c A ε → c ≤ 1 / 4 →
      (∀ z ∈ N w c ε, P z = A (holeCoord w c z)) → ∀ z ∈ N w c ε,
        ContMDiffAt 𝓘(ℝ, ℂ) I ∞ P z ∧ Function.Injective (mfderiv 𝓘(ℝ, ℂ) I P z) := by
    intro w c ε A hA hc heq z hz
    have hev : P =ᶠ[𝓝 z] A ∘ holeCoord w c := eventuallyEq_of_mem ((hNo w c ε).mem_nhds hz) heq
    obtain ⟨z1, z2, z3⟩ := hz
    have hzw : z ≠ w := fun h => by rw [h, sub_self, norm_zero] at z1; exact lt_irrefl _ z1
    have hmem : holeCoord w c z ∈ unitAnnulus ε := by
      have := neg_abs_le (collapseRadius c ‖z - w‖ - c)
      have hn := norm_radialMap_div (h := fun r => 1 + (collapseRadius c r - c))
        (sub_ne_zero.2 hzw)
        (show (0 : ℝ) ≤ 1 + (collapseRadius c ‖z - w‖ - c) by linarith [hA.le_one])
      change |‖holeCoord w c z‖ - 1| < ε
      rw [holeCoord, hn, add_sub_cancel_left]
      exact z3
    have hAat := hA.contMDiffOn.contMDiffAt ((isOpen_unitAnnulus ε).mem_nhds hmem)
    refine ⟨(hAat.comp z (contDiffAt_holeCoord c hzw).contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    refine injective_mfderiv_comp_plane (contDiffAt_holeCoord c hzw)
      (injective_fderiv_holeCoord hc hzw ?_) hAat (hA.injective_mfderiv _ hmem)
    linarith [neg_abs_le (collapseRadius c ‖z - w‖ - c), hA.le_one]
  have hψc : ContinuousOn ψ O := fun z hz => (hψd z hz).1.continuousAt.continuousWithinAt
  set C : Set ℂ := O ∩ ψ ⁻¹' V
  have hCo : IsOpen C := hψc.isOpen_inter_preimage hOo hV
  have hPC : ∀ z ∈ O, P z = g (ψ z) := fun z hz => by
    simp only [hPdef, if_neg hz.1.not_ge, if_neg hz.2.not_ge]
  have hC : ∀ z ∈ C, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ P z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) I P z) := fun z hz => by
    have hev : P =ᶠ[𝓝 z] g ∘ ψ := eventuallyEq_of_mem (hOo.mem_nhds hz.1) hPC
    have hgat := hg.contMDiffAt (hV.mem_nhds hz.2)
    refine ⟨(hgat.comp z (hψd z hz.1).1.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    exact injective_mfderiv_comp_plane (hψd z hz.1).1 (hψd z hz.1).2 hgat (hg' _ hz.2)
  set W : Set ℂ := N 0 c₀ ε₀ ∪ N 1 c₁ ε₁ ∪ C
  have hW : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ P z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) I P z) := by
    rintro z ((hz | hz) | hz)
    · exact hend h₀ hc₀' hPN₀ z hz
    · exact hend h₁ hc₁' hPN₁ z hz
    · exact hC z hz
  have hcirc : ∀ {w : ℂ} {c ε : ℝ} {z : ℂ}, 0 < ε → ‖z - w‖ = 1 / 4 → z ∈ N w c ε ∧
      holeCoord w c z = (4 : ℝ) • (z - w) := fun {w c ε z} hε h => by
    refine ⟨⟨by rw [h]; norm_num, by rw [h]; norm_num, ?_⟩, ?_⟩
    · rwa [h, collapseRadius_quarter, sub_self, abs_zero]
    · rw [holeCoord, radialMap, h, collapseRadius_quarter]; norm_num
  have hcases : ∀ z ∈ Manifold3.discWithHoles 2,
      (‖z - 0‖ = 1 / 4 ∧ P z = A₀ ((4 : ℝ) • (z - 0))) ∨
      (‖z - 1‖ = 1 / 4 ∧ P z = A₁ ((4 : ℝ) • (z - 1))) ∨
      (z ∈ O ∧ P z = g (ψ z) ∧ ψ z ∈ roundPants c₀ c₁) := fun z hz => by
    obtain ⟨a, b, c⟩ := mem_discWithHoles_two.1 hz
    replace b : 1 / 4 ≤ ‖z - 0‖ := by rwa [sub_zero]
    rcases b.eq_or_lt with b | b
    · exact Or.inl ⟨b.symm, by rw [hPN₀ z (hcirc h₀.pos b.symm).1, (hcirc h₀.pos b.symm).2]⟩
    rcases c.eq_or_lt with c | c
    · exact Or.inr (Or.inl ⟨c.symm,
        by rw [hPN₁ z (hcirc h₁.pos c.symm).1, (hcirc h₁.pos c.symm).2]⟩)
    exact Or.inr (Or.inr ⟨⟨b, c⟩, hPC z ⟨b, c⟩, hψmem z ⟨b, c⟩ a⟩)
  have hKW : Manifold3.discWithHoles 2 ⊆ W := fun z hz => by
    rcases hcases z hz with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, h'⟩
    · exact Or.inl (Or.inl (hcirc h₀.pos h).1)
    · exact Or.inl (Or.inr (hcirc h₁.pos h).1)
    · exact Or.inr ⟨h, hpV h'⟩
  have h4 : ∀ {w z : ℂ}, ‖z - w‖ = 1 / 4 → (4 : ℝ) • (z - w) ∈ sphere (0 : ℂ) 1 := fun h => by
    rw [mem_sphere_zero_iff_norm, norm_smul, h]; norm_num
  have hinj : InjOn P (Manifold3.discWithHoles 2) := by
    intro z hz z' hz' e
    have hcirc' : ∀ {A : ℂ → X} {w : ℂ}, InjOn A (sphere 0 1) → ‖z - w‖ = 1 / 4 →
        ‖z' - w‖ = 1 / 4 → A ((4 : ℝ) • (z - w)) = A ((4 : ℝ) • (z' - w)) → z = z' :=
      fun hA h h' e => sub_left_injective (smul_right_injective ℂ (by norm_num)
        (hA (h4 h) (h4 h') e))
    rcases hcases z hz with ⟨n, E⟩ | ⟨n, E⟩ | ⟨n, E, hY⟩ <;>
      rcases hcases z' hz' with ⟨n', E'⟩ | ⟨n', E'⟩ | ⟨n', E', hY'⟩ <;> rw [E, E'] at e
    · exact hcirc' h₀.injOn n n' e
    · exact absurd e (Set.disjoint_iff_forall_ne.1 hd (mem_image_of_mem _ (h4 n))
        (mem_image_of_mem _ (h4 n')))
    · exact absurd e (Set.disjoint_iff_forall_ne.1 hd₀ (mem_image_of_mem _ (h4 n))
        (mem_image_of_mem _ hY'))
    · exact absurd e.symm (Set.disjoint_iff_forall_ne.1 hd (mem_image_of_mem _ (h4 n'))
        (mem_image_of_mem _ (h4 n)))
    · exact hcirc' h₁.injOn n n' e
    · exact absurd e (Set.disjoint_iff_forall_ne.1 hd₁ (mem_image_of_mem _ (h4 n))
        (mem_image_of_mem _ hY'))
    · exact absurd e.symm (Set.disjoint_iff_forall_ne.1 hd₀ (mem_image_of_mem _ (h4 n'))
        (mem_image_of_mem _ hY))
    · exact absurd e.symm (Set.disjoint_iff_forall_ne.1 hd₁ (mem_image_of_mem _ (h4 n'))
        (mem_image_of_mem _ hY))
    · exact hψi n n' (hgi hY hY' e)
  obtain ⟨U₀, hU₀, hKU₀, hU₀i⟩ := hinj.exists_isOpen_superset isCompact_discWithHoles_two
    (fun z hz => (hW z (hKW hz)).1.continuousAt)
    (fun z hz => Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hW z (hKW hz)).1.of_le (by simp)) (hW z (hKW hz)).2)
  refine ⟨U₀ ∩ W, P, hU₀.inter (((hNo _ _ _).union (hNo _ _ _)).union hCo),
    subset_inter hKU₀ hKW, hU₀i.mono inter_subset_left,
    fun z hz => (hW z hz.2).1.contMDiffWithinAt, fun z hz => (hW z hz.2).2, ?_, ?_, ?_, ?_⟩
  · have hout : ∀ z ∈ sphere (0 : ℂ) 3, P z = g z := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      have h1 : 1 / 2 ≤ ‖z - 1‖ := by
        have := norm_sub_norm_le z 1
        rw [norm_one, hz] at this
        linarith
      rw [hPC z ⟨by rw [sub_zero, hz]; norm_num, by linarith⟩]
      simp only [hψ, Function.comp_apply]
      rw [holeSqueeze_of_half_le 0 c₀ (by rw [sub_zero, hz]; norm_num),
        holeSqueeze_of_half_le 1 c₁ h1]
    exact image_congr hout
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have h : ‖z - 0‖ = 1 / 4 := by rwa [sub_zero, ← mem_sphere_zero_iff_norm]
      rw [hPN₀ z (hcirc h₀.pos h).1, (hcirc h₀.pos h).2]
      exact mem_image_of_mem _ (h4 h)
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      have h : ‖(1 / 4 : ℝ) • u - 0‖ = 1 / 4 := by rw [sub_zero, norm_smul, hu]; norm_num
      refine ⟨(1 / 4 : ℝ) • u, by rwa [mem_sphere_zero_iff_norm, ← sub_zero ((1 / 4 : ℝ) • u)], ?_⟩
      rw [hPN₀ _ (hcirc h₀.pos h).1, (hcirc h₀.pos h).2, sub_zero, smul_smul]
      norm_num
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have h : ‖z - 1‖ = 1 / 4 := by rwa [← mem_sphere_iff_norm]
      rw [hPN₁ z (hcirc h₁.pos h).1, (hcirc h₁.pos h).2]
      exact mem_image_of_mem _ (h4 h)
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      have h : ‖1 + (1 / 4 : ℝ) • u - 1‖ = 1 / 4 := by
        rw [add_sub_cancel_left, norm_smul, hu]; norm_num
      refine ⟨1 + (1 / 4 : ℝ) • u, by rwa [mem_sphere_iff_norm], ?_⟩
      rw [hPN₁ _ (hcirc h₁.pos h).1, (hcirc h₁.pos h).2, add_sub_cancel_left, smul_smul]
      norm_num
  · rintro _ ⟨z, hz, rfl⟩
    rcases hcases z hz with ⟨h, E⟩ | ⟨h, E⟩ | ⟨-, E, hY⟩
    · exact Or.inl (Or.inr ⟨_, h4 h, E.symm⟩)
    · exact Or.inr ⟨_, h4 h, E.symm⟩
    · exact Or.inl (Or.inl ⟨_, hY, E.symm⟩)

end FloerAnalysis

end

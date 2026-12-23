/-
The radial inversion of the plane and inverted planar models of bordisms.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.PlanarDomain.Diffeo.Shift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The radial inversion and inverted planar models

A planar model of a bordism shows one boundary circle as the outer circle of a plane domain.
To glue along another circle one needs models in which a different circle is the outer one.
The radial inversion `PlanarDomain.radialInversion`, `z ↦ (g ‖z‖ / ‖z‖) z` for a smooth
decreasing profile `g`, turns the annulus between the radii `1 / 12` and `1` inside out and
reverses the orientation of the plane, so it carries planar models of a bordism in that annulus
to planar models of the reversed bordism.  The profile is affine near both boundary circles, in
such a way that the polar collars of the two circles are exchanged.

## Main results

* `PlanarDomain.radialInversion` with its three formulas `radialInversion_of_le`,
  `radialInversion_of_mid`, `radialInversion_of_ge` and `bijOn_radialInversion`.
* `PlanarDomain.preservesAt_neg_radialInversion`: the radial inversion reverses orientation.
* `BordismB.IsPlanarEmbedding.reverse_radialInversion`: the inverted model of the reversed
  bordism.
* `BordismB.IsPlanarEmbedding.reverse_conj`, `BordismB.IsPlanarEmbedding.of_reverse_conj`: complex
  conjugation exchanges planar models of a bordism and of its reverse.
* `PlanarDomain.radialInversion_polar_twelfth`, `PlanarDomain.radialInversion_polar_one_neg`:
  the radial inversion exchanges the polar collars of the two boundary circles of the annulus.
* `BordismB.exists_isPlanarEmbedding_cylinder_reflected`: a planar model of the cylinder over the
  circle whose incoming end is the outer circle.
* `PlaneDiffeo.exists_isOrientedDiffeo_frobenius`, `PlaneDiffeo.image_frobenius_region`,
  `BordismB.equiv_of_planar_frobenius`: the diffeomorphism of the plane comparing the planar
  models of the two sides of the Frobenius relation, and the resulting equivalence of bordisms.
-/

open Set Filter Function Module
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace PlanarDomain

/-- A smooth increasing profile on the line which is `(2 + u) / 12` for `u ≤ -9 / 10`, `1 + u`
for `-7 / 10 ≤ u ≤ -9 / 100` and `2 + 12 u` for `-17 / 200 ≤ u`. -/
theorem exists_inversionProfile :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ u, 0 < deriv φ u) ∧
      (∀ u, u ≤ -9 / 10 → φ u = (2 + u) / 12) ∧
      (∀ u, -7 / 10 ≤ u → u ≤ -9 / 100 → φ u = 1 + u) ∧
      ∀ u, -17 / 200 ≤ u → φ u = 2 + 12 * u := by
  have hd₀ : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (2 + u) / 12) (1 / 12) t := fun t =>
    ((hasDerivAt_id t).const_add 2).div_const 12
  have hd₁ : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 1 + u) 1 t := fun t =>
    (hasDerivAt_id t).const_add 1
  have hd₂ : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 2 + 12 * u) 12 t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul 12).const_add 2
  obtain ⟨φ₁, hφ₁, hφ₁d, hφ₁l, hφ₁r⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := -9 / 10) (b := -7 / 10)
      (by norm_num) (f₀ := fun u : ℝ => (2 + u) / 12) (f₁ := fun u : ℝ => 1 + u)
      isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
      (by fun_prop) (by fun_prop)
      (fun t _ => by rw [(hd₀ t).deriv]; norm_num) (fun t _ => by rw [(hd₁ t).deriv]; norm_num)
      (fun t ht => by
        have := ht.1
        show (2 + t) / 12 ≤ 1 + t
        linarith)
  obtain ⟨φ, hφ, hφd, hφl, hφr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := -9 / 100) (b := -17 / 200)
      (by norm_num) (f₀ := φ₁) (f₁ := fun u : ℝ => 2 + 12 * u)
      isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
      hφ₁.contDiffOn (by fun_prop)
      (fun t _ => hφ₁d t) (fun t _ => by rw [(hd₂ t).deriv]; norm_num)
      (fun t ht => by
        have h1 := ht.1
        rw [hφ₁r t (by linarith)]
        show 1 + t ≤ 2 + 12 * t
        linarith)
  refine ⟨φ, hφ, hφd, fun u hu => ?_, fun u hu hu' => ?_, fun u hu => hφr u hu⟩
  · rw [hφl u (by linarith), hφ₁l u hu]
  · rw [hφl u hu', hφ₁r u hu]

/-- The profile of the radial inversion, read on the negative half line: a smooth function with
positive derivative which is `(2 + u) / 12` for `u ≤ -9 / 10`, `1 + u` for
`-7 / 10 ≤ u ≤ -9 / 100` and `2 + 12 u` for `-17 / 200 ≤ u`. -/
def inversionProfile : ℝ → ℝ := Classical.choose exists_inversionProfile

/-- The profile of the radial inversion is smooth. -/
theorem contDiff_inversionProfile : ContDiff ℝ ∞ inversionProfile :=
  (Classical.choose_spec exists_inversionProfile).1

/-- The profile of the radial inversion has positive derivative. -/
theorem deriv_inversionProfile_pos (u : ℝ) : 0 < deriv inversionProfile u :=
  (Classical.choose_spec exists_inversionProfile).2.1 u

/-- The profile of the radial inversion below `-9 / 10`. -/
theorem inversionProfile_of_le {u : ℝ} (hu : u ≤ -9 / 10) : inversionProfile u = (2 + u) / 12 :=
  (Classical.choose_spec exists_inversionProfile).2.2.1 u hu

/-- The profile of the radial inversion between `-7 / 10` and `-9 / 100`. -/
theorem inversionProfile_of_mid {u : ℝ} (hu : -7 / 10 ≤ u) (hu' : u ≤ -9 / 100) :
    inversionProfile u = 1 + u :=
  (Classical.choose_spec exists_inversionProfile).2.2.2.1 u hu hu'

/-- The profile of the radial inversion above `-17 / 200`. -/
theorem inversionProfile_of_ge {u : ℝ} (hu : -17 / 200 ≤ u) : inversionProfile u = 2 + 12 * u :=
  (Classical.choose_spec exists_inversionProfile).2.2.2.2 u hu

/-- The profile of the radial inversion is strictly increasing. -/
theorem strictMono_inversionProfile : StrictMono inversionProfile :=
  strictMono_of_deriv_pos deriv_inversionProfile_pos

/-- The profile of the radial inversion at `-1`. -/
theorem inversionProfile_neg_one : inversionProfile (-1) = 1 / 12 := by
  rw [inversionProfile_of_le (by norm_num)]
  norm_num

/-- The profile of the radial inversion at `-1 / 12`. -/
theorem inversionProfile_neg_twelfth : inversionProfile (-(1 / 12)) = 1 := by
  rw [inversionProfile_of_ge (by norm_num)]
  norm_num

/-- The profile of the radial inversion is at least `1 / 12` on `[-1, ∞)`. -/
theorem twelfth_le_inversionProfile {u : ℝ} (hu : -1 ≤ u) : 1 / 12 ≤ inversionProfile u := by
  rw [← inversionProfile_neg_one]
  exact strictMono_inversionProfile.monotone hu

/-- The profile of the radial inversion is at most `1` on `(-∞, -1 / 12]`. -/
theorem inversionProfile_le_one {u : ℝ} (hu : u ≤ -(1 / 12)) : inversionProfile u ≤ 1 := by
  rw [← inversionProfile_neg_twelfth]
  exact strictMono_inversionProfile.monotone hu

/-- Every value between `1 / 12` and `1` is taken by the profile of the radial inversion on
`[-1, -1 / 12]`. -/
theorem exists_inversionProfile_eq {s : ℝ} (h1 : 1 / 12 ≤ s) (h2 : s ≤ 1) :
    ∃ u, -1 ≤ u ∧ u ≤ -(1 / 12) ∧ inversionProfile u = s := by
  have h := intermediate_value_Icc (a := (-1 : ℝ)) (b := -(1 / 12)) (by norm_num)
    contDiff_inversionProfile.continuous.continuousOn
  rw [inversionProfile_neg_one, inversionProfile_neg_twelfth] at h
  obtain ⟨u, hu, hus⟩ := h ⟨h1, h2⟩
  exact ⟨u, hu.1, hu.2, hus⟩

/-- The radial inversion of the plane: `z ↦ (g ‖z‖ / ‖z‖) z` for a smooth decreasing profile `g`
with `g r = 2 - 12 r` near `r = 1 / 12`, `g r = 1 - r` for `9 / 100 ≤ r ≤ 7 / 10` and
`g r = (2 - r) / 12` near `r = 1`.  It turns the annulus between the radii `1 / 12` and `1`
inside out. -/
def radialInversion (z : ℂ) : ℂ :=
  ((inversionProfile (-‖z‖) / ‖z‖ : ℝ) : ℂ) * z

/-- The radial inversion near the inner circle of the annulus. -/
theorem radialInversion_of_le {z : ℂ} (h1 : 1 / 12 ≤ ‖z‖) (h2 : ‖z‖ ≤ 17 / 200) :
    radialInversion z = (((2 - 12 * ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
  have _ := h1
  rw [radialInversion, inversionProfile_of_ge (by linarith)]
  congr 3
  ring

/-- The radial inversion in the middle of the annulus. -/
theorem radialInversion_of_mid {z : ℂ} (h1 : 9 / 100 ≤ ‖z‖) (h2 : ‖z‖ ≤ 7 / 10) :
    radialInversion z = (((1 - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
  rw [radialInversion, inversionProfile_of_mid (by linarith) (by linarith)]
  congr 3

/-- The radial inversion near the outer circle of the annulus. -/
theorem radialInversion_of_ge {z : ℂ} (h1 : 9 / 10 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) :
    radialInversion z = (((2 - ‖z‖) / 12 / ‖z‖ : ℝ) : ℂ) * z := by
  have _ := h2
  rw [radialInversion, inversionProfile_of_le (by linarith)]
  congr 3

/-- The norm of the image of a point under the radial inversion. -/
theorem norm_radialInversion {z : ℂ} (hz : z ≠ 0) (hle : ‖z‖ ≤ 1) :
    ‖radialInversion z‖ = inversionProfile (-‖z‖) := by
  have hpos : 0 < inversionProfile (-‖z‖) :=
    lt_of_lt_of_le (by norm_num) (twelfth_le_inversionProfile (by linarith))
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [radialInversion, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hpos hn).le,
    div_mul_cancel₀ _ hn.ne']

/-- The radial inversion maps the annulus between the radii `1 / 12` and `1` onto itself,
bijectively. -/
theorem bijOn_radialInversion :
    Set.BijOn radialInversion {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
      {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  have hne : ∀ z : ℂ, 1 / 12 ≤ ‖z‖ → z ≠ 0 := fun z hz => by
    rw [← norm_pos_iff]
    linarith
  refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw => ?_⟩
  · rw [mem_ofPred_eq, norm_radialInversion (hne z hz.1) hz.2]
    exact ⟨twelfth_le_inversionProfile (by linarith [hz.2]),
      inversionProfile_le_one (by linarith [hz.1])⟩
  · have hn := congrArg norm h
    rw [norm_radialInversion (hne z hz.1) hz.2, norm_radialInversion (hne z' hz'.1) hz'.2] at hn
    have hn' : ‖z‖ = ‖z'‖ := by
      have := strictMono_inversionProfile.injective hn
      linarith
    have hpos : 0 < inversionProfile (-‖z'‖) :=
      lt_of_lt_of_le (by norm_num) (twelfth_le_inversionProfile (by linarith [hz'.2]))
    have hn0 : 0 < ‖z'‖ := norm_pos_iff.2 (hne z' hz'.1)
    simp only [radialInversion, hn'] at h
    have hc : ((inversionProfile (-‖z'‖) / ‖z'‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos hpos hn0).ne'
    exact mul_left_cancel₀ hc h
  · obtain ⟨u, hu1, hu2, hu⟩ := exists_inversionProfile_eq hw.1 hw.2
    have hs : 0 < ‖w‖ := by linarith [hw.1]
    have hw0 : w ≠ 0 := norm_pos_iff.1 hs
    have hnz : ‖(((-u / ‖w‖ : ℝ) : ℂ) * w)‖ = -u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hs.le),
        div_mul_cancel₀ _ hs.ne']
    refine ⟨((-u / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
    · rw [mem_ofPred_eq, hnz]
      constructor <;> linarith
    · rw [radialInversion, hnz, neg_neg, hu, ← mul_assoc, ← Complex.ofReal_mul]
      have : ‖w‖ / -u * (-u / ‖w‖) = 1 := by
        have hu0 : u ≠ 0 := by linarith
        field_simp
      rw [this, Complex.ofReal_one, one_mul]

/-- The inverse of the radial inversion near the annulus: `z ↦ (g⁻¹ ‖z‖ / ‖z‖) z`. -/
def radialInversionInv (z : ℂ) : ℂ :=
  ((-Function.invFun inversionProfile ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

/-- The map `radialInversionInv` undoes the radial inversion on the punctured closed unit
disc. -/
theorem radialInversionInv_radialInversion {z : ℂ} (hz : z ≠ 0) (hle : ‖z‖ ≤ 1) :
    radialInversionInv (radialInversion z) = z := by
  have hpos : 0 < inversionProfile (-‖z‖) :=
    lt_of_lt_of_le (by norm_num) (twelfth_le_inversionProfile (by linarith))
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [radialInversionInv, norm_radialInversion hz hle,
    MonotoneInterpolation.invFun_apply deriv_inversionProfile_pos, neg_neg, radialInversion,
    ← mul_assoc, ← Complex.ofReal_mul]
  have : ‖z‖ / inversionProfile (-‖z‖) * (inversionProfile (-‖z‖) / ‖z‖) = 1 := by
    field_simp
  rw [this, Complex.ofReal_one, one_mul]

/-- The radial inversion is smooth away from the origin. -/
theorem contDiffAt_radialInversion {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ radialInversion z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => inversionProfile (-‖w‖)) z :=
    contDiff_inversionProfile.contDiffAt.comp z (contDiffAt_norm ℝ hz).neg
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => ((inversionProfile (-‖w‖) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z h1
  refine (h2.mul (contDiffAt_div_norm hz)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [radialInversion]
  push_cast
  ring

/-- The inverse of the radial inversion is smooth at the non-zero points whose norm is a value
of the profile. -/
theorem contDiffAt_radialInversionInv {z : ℂ} (hz : z ≠ 0)
    (hr : ‖z‖ ∈ range inversionProfile) : ContDiffAt ℝ ∞ radialInversionInv z := by
  have h0 : ContDiffAt ℝ ∞ (Function.invFun inversionProfile) ‖z‖ :=
    MonotoneInterpolation.contDiffAt_invFun contDiff_inversionProfile deriv_inversionProfile_pos
      hr
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => -Function.invFun inversionProfile ‖w‖) z :=
    (h0.comp z (contDiffAt_norm ℝ hz)).neg
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => ((-Function.invFun inversionProfile ‖w‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z h1
  refine (h2.mul (contDiffAt_div_norm hz)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [radialInversionInv]
  push_cast
  ring

/-- The radial inversion reverses the orientation of the plane at every point of the punctured
closed unit disc: radially it is decreasing, and it keeps the directions. -/
theorem preservesAt_neg_radialInversion {z : ℂ} (hz : z ≠ 0) (hle : ‖z‖ ≤ 1) :
    planeOrientation.PreservesAt (-planeOrientation) radialInversion z := by
  have hr₀ : 0 < ‖z‖ := norm_pos_iff.2 hz
  let p : EuclideanHalfSpace 1 × Circle := (Manifold.halfLineMk 0, dir z)
  let K₁ : EuclideanHalfSpace 1 × Circle → ℂ := fun q =>
    polar 0 ‖z‖ (Manifold.halfLineCoord q.1, q.2)
  have hp : Manifold.halfLineCoord p.1 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hK₁p : K₁ p = z := by
    simp only [K₁, polar, hp, kappa_zero, mul_one, zero_add]
    exact norm_mul_dir hz
  have hK₁d : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K₁ p :=
    (contMDiff_polar_halfLineCoord 0 ‖z‖ p).mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) radialInversion (K₁ p) := by
    rw [hK₁p]
    exact ((contDiffAt_radialInversion hz).differentiableAt (by simp)).mdifferentiableAt
  have hf₁ : HasDerivAt (fun t => ‖z‖ * kappa t) (‖z‖ * (1 / (1 + (0 : ℝ) ^ 2) / Real.pi))
      (Manifold.halfLineCoord p.1) := by
    rw [hp]
    exact (hasDerivAt_kappa 0).const_mul ‖z‖
  have hdk : 0 < ‖z‖ * (1 / (1 + (0 : ℝ) ^ 2) / Real.pi) := mul_pos hr₀ (deriv_kappa_pos 0)
  have h₁ : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt planeOrientation
      K₁ p := by
    refine preservesAt_radial p hK₁d (fun q => ?_) hf₁ ?_
    · simp [K₁, polar]
    · rw [hp, kappa_zero, mul_one]
      exact mul_pos hdk hr₀
  have hK₂f : ∀ q : EuclideanHalfSpace 1 × Circle, (radialInversion ∘ K₁) q =
      ((inversionProfile (-(‖z‖ * kappa (Manifold.halfLineCoord q.1))) : ℝ) : ℂ) * (q.2 : ℂ) := by
    intro q
    have hc : 0 < ‖z‖ * kappa (Manifold.halfLineCoord q.1) := mul_pos hr₀ (kappa_pos _)
    have hn : ‖K₁ q‖ = ‖z‖ * kappa (Manifold.halfLineCoord q.1) := by
      have := norm_polar_sub 0 hr₀ (Manifold.halfLineCoord q.1, q.2)
      rwa [sub_zero] at this
    change radialInversion (K₁ q) = _
    rw [radialInversion, hn]
    simp only [K₁, polar, zero_add]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hc.ne']
  have hf₂ : HasDerivAt (fun t => inversionProfile (-(‖z‖ * kappa t)))
      (deriv inversionProfile (-(‖z‖ * kappa 0)) * -(‖z‖ * (1 / (1 + (0 : ℝ) ^ 2) / Real.pi)))
      (Manifold.halfLineCoord p.1) := by
    rw [hp]
    exact (MonotoneInterpolation.hasDerivAt_of_contDiff contDiff_inversionProfile _).comp 0
      ((hasDerivAt_kappa 0).const_mul ‖z‖).neg
  have h₂ : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-planeOrientation)
      (radialInversion ∘ K₁) p := by
    refine preservesAt_neg_radial p (hσd.comp p hK₁d) hK₂f hf₂ ?_
    rw [hp, kappa_zero, mul_one]
    have hpos : 0 < inversionProfile (-‖z‖) :=
      lt_of_lt_of_le (by norm_num) (twelfth_le_inversionProfile (by linarith))
    have hd := deriv_inversionProfile_pos (-‖z‖)
    have : deriv inversionProfile (-‖z‖) * -(‖z‖ * (1 / (1 + (0 : ℝ) ^ 2) / Real.pi)) < 0 := by
      rw [mul_neg, neg_lt_zero]
      exact mul_pos hd hdk
    exact mul_neg_of_neg_of_pos this hpos
  have h := Manifold.Orientation.PreservesAt.of_comp_right h₁ h₂ hσd hK₁d
  rwa [hK₁p] at h

end PlanarDomain

namespace BordismB

open PlanarDomain

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}

/-- **The inverted model.**  A planar embedding of a bordism into the annulus between the radii
`1 / 12` and `1`, followed by the radial inversion, is a planar embedding of the reversed
bordism. -/
theorem IsPlanarEmbedding.reverse_radialInversion (h : W.IsPlanarEmbedding ι)
    (hr : ∀ x, 1 / 12 ≤ ‖ι x‖ ∧ ‖ι x‖ ≤ 1) :
    W.reverse.IsPlanarEmbedding (fun x => PlanarDomain.radialInversion (ι x)) := by
  have hne : ∀ x, ι x ≠ 0 := fun x => by
    rw [← norm_pos_iff]
    linarith [(hr x).1]
  have hsm : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ radialInversion (ι x) := fun x =>
    (contDiffAt_radialInversion (hne x)).contMDiffAt
  have ho : ∀ x : W.carrier,
      (-W.orientation).PreservesAt planeOrientation (radialInversion ∘ ι) x := fun x => by
    have h1 : W.orientation.PreservesAt (-planeOrientation) (radialInversion ∘ ι) x :=
      Manifold.Orientation.PreservesAt.comp
        (preservesAt_neg_radialInversion (hne x) (hr x).2) (h.2.2.2 x)
        ((hsm x).mdifferentiableAt (by simp)) ((h.2.1 x).mdifferentiableAt (by simp))
    have h2 := (Manifold.Orientation.preservesAt_neg_neg_iff (o := W.orientation)
      (o' := -planeOrientation)).2 h1
    rwa [Manifold.Orientation.neg_neg] at h2
  refine ⟨fun x y hxy => h.1 (bijOn_radialInversion.injOn (hr x) (hr y) hxy),
    fun x => (hsm x).comp x (h.2.1 x), ?_, ho⟩
  intro E _ _ H _ J X _ _ f x hf
  refine h.2.2.1 J f x ?_
  have hcomp : ι ∘ f = radialInversionInv ∘ ((fun x => radialInversion (ι x)) ∘ f) := by
    funext y
    exact (radialInversionInv_radialInversion (hne (f y)) (hr (f y)).2).symm
  rw [hcomp]
  have hmem := bijOn_radialInversion.mapsTo (hr (f x))
  have hne' : radialInversion (ι (f x)) ≠ 0 := by
    rw [← norm_pos_iff]
    linarith [hmem.1]
  have hrange : ‖radialInversion (ι (f x))‖ ∈ range inversionProfile := by
    rw [norm_radialInversion (hne (f x)) (hr (f x)).2]
    exact mem_range_self _
  exact (contDiffAt_radialInversionInv hne' hrange).contMDiffAt.comp x hf

end BordismB

namespace BordismB

open PlanarDomain

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {ι : W.carrier → ℂ}

/-- A smooth domain of the plane followed by complex conjugation is a smooth domain. -/
theorem isSmoothDomain_conj {A : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 2) A] {ι : A → ℂ}
    (h : Manifold.IsSmoothDomain (𝓡∂ 2) ι) :
    Manifold.IsSmoothDomain (𝓡∂ 2) (fun x => conj (ι x)) :=
  h.comp_homeomorph Complex.conjCLE.toHomeomorph Complex.conjCLE.contDiff
    Complex.conjCLE.symm.contDiff

/-- A planar embedding followed by complex conjugation is a planar embedding of the reversed
bordism. -/
theorem IsPlanarEmbedding.reverse_conj (h : W.IsPlanarEmbedding ι) :
    W.reverse.IsPlanarEmbedding (fun x => conj (ι x)) := by
  have hsd := isSmoothDomain_conj h.isSmoothDomain
  have ho : ∀ x : W.carrier,
      (-W.orientation).PreservesAt planeOrientation ((fun w : ℂ => conj w) ∘ ι) x := fun x => by
    have h1 : W.orientation.PreservesAt (-planeOrientation) ((fun w : ℂ => conj w) ∘ ι) x :=
      Manifold.Orientation.PreservesAt.comp (preservesAt_neg_conj (ι x)) (h.2.2.2 x)
        (Complex.conjCLE.differentiableAt.mdifferentiableAt)
        ((h.2.1 x).mdifferentiableAt (by simp))
    have h2 := (Manifold.Orientation.preservesAt_neg_neg_iff (o := W.orientation)
      (o' := -planeOrientation)).2 h1
    rwa [Manifold.Orientation.neg_neg] at h2
  exact ⟨hsd.injective, hsd.contMDiff, hsd.lift, ho⟩

/-- A planar embedding of the reversed bordism followed by complex conjugation is a planar
embedding of the bordism. -/
theorem IsPlanarEmbedding.of_reverse_conj (h : W.reverse.IsPlanarEmbedding ι) :
    W.IsPlanarEmbedding (fun x => conj (ι x)) := by
  have hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (fun x : W.carrier => conj (ι x)) :=
    isSmoothDomain_conj (A := W.carrier) ⟨h.1, h.2.1, h.2.2.1⟩
  have ho : ∀ x : W.carrier,
      W.orientation.PreservesAt planeOrientation ((fun w : ℂ => conj w) ∘ ι) x := fun x => by
    have h0 : (-W.orientation).PreservesAt planeOrientation ι x := h.2.2.2 x
    have h1 : (-W.orientation).PreservesAt (-planeOrientation) ((fun w : ℂ => conj w) ∘ ι) x :=
      Manifold.Orientation.PreservesAt.comp (preservesAt_neg_conj (ι x)) h0
        (Complex.conjCLE.differentiableAt.mdifferentiableAt)
        ((h.2.1 x).mdifferentiableAt (by simp))
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h1
  exact ⟨hsd.injective, hsd.contMDiff, hsd.lift, ho⟩

end BordismB

namespace PlaneDiffeo

/-- The half turn `z ↦ -z` of the plane is an orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_neg : IsOrientedDiffeo (Homeomorph.neg ℂ) where
  contDiff := contDiff_neg
  contDiff_symm := contDiff_neg
  det_pos z := by
    have h1 : HasFDerivAt (fun w : ℂ => -w) (-ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).neg
    have h2 : fderiv ℝ (Homeomorph.neg ℂ) z = -ContinuousLinearMap.id ℝ ℂ := h1.fderiv
    rw [h2]
    have h3 : (-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).det = 1 := by
      change LinearMap.det (-(LinearMap.id : ℂ →ₗ[ℝ] ℂ)) = 1
      have h4 : -(LinearMap.id : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • LinearMap.id := by simp
      rw [h4, LinearMap.det_smul, Complex.finrank_real_complex, LinearMap.det_id]
      norm_num
    rw [h3]
    exact one_pos

end PlaneDiffeo

namespace PlanarDomain

/-- The profile `κ` stays below `51 / 50` up to `t = 1 / 20`. -/
theorem kappa_le_of_le {t : ℝ} (ht : t ≤ 1 / 20) : kappa t ≤ 51 / 50 := by
  have h1 : Real.arctan t ≤ Real.arctan (1 / 20) := Real.arctan_mono ht
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2 : Real.arctan (1 / 20) < Real.pi / 50 := by
    have h3 : (1 / 20 : ℝ) < Real.tan (Real.pi / 50) :=
      lt_trans (by linarith) (Real.lt_tan (by positivity) (by linarith))
    have h4 := Real.arctan_strictMono h3
    rwa [Real.arctan_tan (by linarith) (by linarith)] at h4
  have h5 : Real.arctan t / Real.pi ≤ 1 / 50 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  simp only [kappa]
  linarith

/-- The radial inversion carries the polar collar of the inner circle of the annulus to the
reflected polar collar of the unit circle. -/
theorem radialInversion_polar_twelfth {t : ℝ} (ht : t ≤ 1 / 20) (w : Circle) :
    radialInversion (polar 0 (1 / 12) (t, w)) = polar 0 1 (-t, w) := by
  have hk := kappa_le_of_le ht
  have hpos : 0 < 1 / 12 * kappa t := mul_pos (by norm_num) (kappa_pos t)
  have hn : ‖polar 0 (1 / 12) (t, w)‖ = 1 / 12 * kappa t := by
    have := norm_polar_sub 0 (r := 1 / 12) (by norm_num) (t, w)
    rwa [sub_zero] at this
  rw [radialInversion, hn, inversionProfile_of_ge (by linarith)]
  simp only [polar, zero_add, kappa_neg]
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
  congr 2
  ring

/-- The radial inversion carries the reflected polar collar of the unit circle to the polar
collar of the inner circle of the annulus. -/
theorem radialInversion_polar_one_neg {t : ℝ} (ht : t ≤ 1 / 20) (w : Circle) :
    radialInversion (polar 0 1 (-t, w)) = polar 0 (1 / 12) (t, w) := by
  have hk := kappa_le_of_le ht
  have hpos : 0 < 1 * kappa (-t) := mul_pos one_pos (kappa_pos _)
  have hn : ‖polar 0 1 (-t, w)‖ = 1 * kappa (-t) := by
    have := norm_polar_sub 0 (r := 1) one_pos (-t, w)
    rwa [sub_zero] at this
  have hkn : kappa (-t) = 2 - kappa t := kappa_neg t
  rw [radialInversion, hn, inversionProfile_of_le (by linarith)]
  simp only [polar, zero_add]
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
  congr 2
  rw [hkn]
  ring

end PlanarDomain

namespace BordismB

open PlanarDomain

/-- **The reflected cylinder.**  The cylinder over the circle has a planar model on the annulus
between the radii `1 / 12` and `1` in which the unit circle is the incoming end and the inner
circle is the outgoing end: near the ends its collars are the polar collars of the two circles,
reflected in the imaginary axis. -/
theorem exists_isPlanarEmbedding_cylinder_reflected :
    ∃ ι : (cylinder circle).carrier → ℂ, (cylinder circle).IsPlanarEmbedding ι ∧
      range ι = {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
      (∃ ε > 0, ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι ((cylinder circle).inCollar p) =
          -conj (PlanarDomain.polar 0 1 (-Manifold.halfLineCoord p.1, p.2))) ∧
      ∃ ε > 0, ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι ((cylinder circle).outCollar p) =
          -conj (PlanarDomain.polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)) := by
  obtain ⟨ιc, hc, hcr, hcin, hcout⟩ :=
    exists_isPlanarEmbedding_cylinder (ρ₀ := 1 / 12) (by norm_num) (by norm_num)
  have hmem : ∀ x, 1 / 12 ≤ ‖ιc x‖ ∧ ‖ιc x‖ ≤ 1 := fun x => by
    have : ιc x ∈ range ιc := mem_range_self x
    rwa [hcr] at this
  have h1 := hc.reverse_radialInversion hmem
  have h2 := h1.of_reverse_conj
  have h3 := h2.comp_isOrientedDiffeo PlaneDiffeo.isOrientedDiffeo_neg
  refine ⟨Homeomorph.neg ℂ ∘ fun x => conj (radialInversion (ιc x)), h3, ?_,
    ⟨1 / 20, by norm_num, fun p hp => ?_⟩, ⟨1 / 20, by norm_num, fun p hp => ?_⟩⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      have := bijOn_radialInversion.mapsTo (hmem x)
      change 1 / 12 ≤ ‖-conj (radialInversion (ιc x))‖ ∧ ‖-conj (radialInversion (ιc x))‖ ≤ 1
      rwa [norm_neg, RCLike.norm_conj]
    · intro hz
      have hz' : conj (-z) ∈ {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
        change 1 / 12 ≤ ‖conj (-z)‖ ∧ ‖conj (-z)‖ ≤ 1
        rwa [RCLike.norm_conj, norm_neg]
      obtain ⟨y, hy, hyz⟩ := bijOn_radialInversion.surjOn hz'
      have hy' : y ∈ range ιc := by rw [hcr]; exact hy
      obtain ⟨x, rfl⟩ := hy'
      refine ⟨x, ?_⟩
      change -conj (radialInversion (ιc x)) = z
      rw [hyz, Complex.conj_conj, neg_neg]
  · change -conj (radialInversion (ιc ((cylinder circle).inCollar p))) = _
    rw [hcin p (by linarith), radialInversion_polar_twelfth hp.le]
  · change -conj (radialInversion (ιc ((cylinder circle).outCollar p))) = _
    rw [hcout p (by linarith), radialInversion_polar_one_neg hp.le]

end BordismB

namespace PlaneDiffeo

/-- **The comparison diffeomorphism for the Frobenius relation.**  There is an
orientation-preserving diffeomorphism of the plane which translates the closed disc of radius
`1 / 96` about `-1 / 48` by `-11 / 48` and the one about `1 / 48` by `11 / 48`, shrinks the
closed disc of radius `1 / 8` about `1 / 2` by the factor `1 / 144` onto a disc about `7 / 24`,
and is the identity outside the disc of radius `9 / 10` about the origin. -/
theorem exists_isOrientedDiffeo_frobenius :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧
      (∀ z : ℂ, ‖z - (-1 / 48)‖ ≤ 1 / 96 → F z = z - 11 / 48) ∧
      (∀ z : ℂ, ‖z - 1 / 48‖ ≤ 1 / 96 → F z = z + 11 / 48) ∧
      (∀ z : ℂ, ‖z - 1 / 2‖ ≤ 1 / 8 → F z = 7 / 24 + (z - 1 / 2) / 144) ∧
      ∀ z : ℂ, 9 / 10 ≤ ‖z‖ → F z = z := by
  obtain ⟨D, hD, hDd, hDo⟩ := exists_isOrientedDiffeo_dilation (1 / 2 : ℂ) (c := 1 / 144)
    (ρ := 1 / 8) (R := 3 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Tc, hTc, hTct, hTcl, hTcr, -, hTco⟩ := exists_isOrientedDiffeo_translate_re (1 / 2 : ℂ)
    (-5 / 24 : ℂ) (by norm_num) (by norm_num) (r := 1 / 576) (R := 1 / 288) (lo := 7 / 24)
    (hi := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨Tb, hTb, hTbt, hTbl, hTbr, -, hTbo⟩ := exists_isOrientedDiffeo_translate_re (1 / 48 : ℂ)
    (11 / 48 : ℂ) (by norm_num) (by norm_num) (r := 1 / 96) (R := 1 / 64) (lo := 1 / 48)
    (hi := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨Ta, hTa, hTat, hTal, hTar, -, hTao⟩ := exists_isOrientedDiffeo_translate_re
    (-1 / 48 : ℂ) (-11 / 48 : ℂ) (by norm_num) (by norm_num) (r := 1 / 96) (R := 1 / 64)
    (lo := -1 / 4) (hi := -1 / 48) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hre : ∀ (z c : ℂ) (ρ : ℝ), ‖z - c‖ ≤ ρ → c.re - ρ ≤ z.re ∧ z.re ≤ c.re + ρ :=
    fun z c ρ hz => by
      have h := abs_le.1 ((Complex.abs_re_le_norm (z - c)).trans hz)
      rw [Complex.sub_re] at h
      constructor <;> linarith [h.1, h.2]
  have hfar : ∀ z : ℂ, z.re ≤ 1 / 3 → (3 / 20 : ℝ) ≤ dist z (1 / 2) := fun z hz => by
    refine le_dist_of_le_abs_re ?_
    rw [le_abs]
    right
    norm_num
    linarith
  refine ⟨D.trans (Tc.trans (Tb.trans Ta)), hD.trans (hTc.trans (hTb.trans hTa)), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    have e1 : D z = z := hDo z (hfar z (by linarith [hb.2]))
    have e2 : Tc z = z := hTcl z (by linarith [hb.2])
    have e3 : Tb z = z := hTbl z (by linarith [hb.2])
    have e4 : Ta z = z + -11 / 48 := hTat z hz
    change Ta (Tb (Tc (D z))) = _
    rw [e1, e2, e3, e4]
    ring
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    have e1 : D z = z := hDo z (hfar z (by linarith [hb.2]))
    have e2 : Tc z = z := hTcl z (by linarith [hb.2])
    have e3 : Tb z = z + 11 / 48 := hTbt z hz
    have e4 : Ta (z + 11 / 48) = z + 11 / 48 := hTar _ (by
      simp only [Complex.add_re]
      norm_num
      linarith [hb.1])
    change Ta (Tb (Tc (D z))) = _
    rw [e1, e2, e3, e4]
  · intro z hz
    have e1 : D z = 1 / 2 + (z - 1 / 2) / 144 := by
      rw [hDd z (by rw [dist_eq_norm]; exact hz), Complex.real_smul]
      push_cast
      ring
    have hn : ‖(1 / 2 + (z - 1 / 2) / 144 : ℂ) - 1 / 2‖ ≤ 1 / 576 := by
      have e : (1 / 2 + (z - 1 / 2) / 144 : ℂ) - 1 / 2 = (z - 1 / 2) / 144 := by ring
      rw [e, norm_div]
      norm_num
      linarith
    have e2 : Tc (1 / 2 + (z - 1 / 2) / 144) = 1 / 2 + (z - 1 / 2) / 144 + -5 / 24 :=
      hTct _ hn
    have hb := hre z _ _ hz
    norm_num at hb
    have e5 : (1 / 2 + (z - 1 / 2) / 144 + -5 / 24 : ℂ) = 7 / 24 + (z - 1 / 2) / 144 := by ring
    have hre' : (7 / 24 + (z - 1 / 2) / 144 : ℂ).re = 7 / 24 + (z.re - 1 / 2) / 144 := by
      simp only [Complex.add_re, Complex.div_re, Complex.sub_re]
      norm_num
      ring
    have e3 : Tb (7 / 24 + (z - 1 / 2) / 144) = 7 / 24 + (z - 1 / 2) / 144 := hTbr _ (by
      rw [hre']
      linarith [hb.1])
    have e4 : Ta (7 / 24 + (z - 1 / 2) / 144) = 7 / 24 + (z - 1 / 2) / 144 := hTar _ (by
      rw [hre']
      linarith [hb.1])
    change Ta (Tb (Tc (D z))) = _
    rw [e1, e2, e5, e3, e4]
  · intro z hz
    have e1 : D z = z := hDo z (by
      have h1 : ‖z‖ ≤ ‖z - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by
        have := norm_add_le (z - 1 / 2) (1 / 2 : ℂ)
        rwa [sub_add_cancel] at this
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [dist_eq_norm]
      linarith)
    have e2 : Tc z = z := hTco z (by
      have : max (-(7 / 24 : ℝ)) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
      rw [this]
      linarith)
    have e3 : Tb z = z := hTbo z (by
      have : max (-(1 / 48 : ℝ)) (1 / 4) = 1 / 4 := max_eq_right (by norm_num)
      rw [this]
      linarith)
    have e4 : Ta z = z := hTao z (by
      have : max (-(-1 / 4 : ℝ)) (-1 / 48) = 1 / 4 := by
        rw [max_eq_left (by norm_num)]
        norm_num
      rw [this]
      linarith)
    change Ta (Tb (Tc (D z))) = _
    rw [e1, e2, e3, e4]

/-- A homeomorphism of the plane which is the similarity `z ↦ c' + (z - c) / 144` on the closed
disc of radius `r` about `c` carries the open disc of radius `ρ ≤ r` about `c` onto the open
disc of radius `ρ / 144` about `c'`. -/
theorem image_ball_of_shrink {F : ℂ ≃ₜ ℂ} {c c' : ℂ} {r ρ : ℝ}
    (hF : ∀ z : ℂ, ‖z - c‖ ≤ r → F z = c' + (z - c) / 144) (hρ : ρ ≤ r) :
    F '' Metric.ball c ρ = Metric.ball c' (ρ / 144) := by
  have hn : ∀ w : ℂ, ‖w / 144‖ = ‖w‖ / 144 := fun w => by
    rw [norm_div]
    norm_num
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [hF w (hw.le.trans hρ), Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
    linarith
  · intro hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : c + 144 * (z - c') - c = 144 * (z - c') := by ring
    have hw : ‖c + 144 * (z - c') - c‖ < ρ := by
      rw [e, norm_mul]
      norm_num
      linarith
    refine ⟨c + 144 * (z - c'), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      exact hw
    · rw [hF _ (hw.le.trans hρ)]
      ring

/-- The comparison diffeomorphism for the Frobenius relation carries the closed unit disc with
the discs of radius `1 / 144` about `-1 / 48` and `1 / 48` and the disc of radius `1 / 12` about
`1 / 2` removed onto the closed unit disc with the discs of radius `1 / 144` about `-1 / 4` and
`1 / 4` and the disc of radius `1 / 1728` about `7 / 24` removed. -/
theorem image_frobenius_region {F : ℂ ≃ₜ ℂ}
    (hFa : ∀ z : ℂ, ‖z - (-1 / 48)‖ ≤ 1 / 96 → F z = z - 11 / 48)
    (hFb : ∀ z : ℂ, ‖z - 1 / 48‖ ≤ 1 / 96 → F z = z + 11 / 48)
    (hFc : ∀ z : ℂ, ‖z - 1 / 2‖ ≤ 1 / 8 → F z = 7 / 24 + (z - 1 / 2) / 144)
    (hFo : ∀ z : ℂ, 9 / 10 ≤ ‖z‖ → F z = z) :
    F '' (Metric.closedBall 0 1 \ (Metric.ball (-1 / 48) (1 / 144) ∪
        (Metric.ball (1 / 48) (1 / 144) ∪ Metric.ball (1 / 2) (1 / 12)))) =
      Metric.closedBall 0 1 \ (Metric.ball (-1 / 4) (1 / 144) ∪
        (Metric.ball (1 / 4) (1 / 144) ∪ Metric.ball (7 / 24) (1 / 1728))) := by
  have hFa' : ∀ z : ℂ, ‖z - (-1 / 48)‖ ≤ 1 / 96 → F z = z + -11 / 48 := fun z hz => by
    rw [hFa z hz]
    ring
  have e1 : (-1 / 48 + -11 / 48 : ℂ) = -1 / 4 := by norm_num
  have e2 : (1 / 48 + 11 / 48 : ℂ) = 1 / 4 := by norm_num
  have e3 : (1 / 12 / 144 : ℝ) = 1 / 1728 := by norm_num
  rw [Set.image_sdiff F.injective, image_closedBall_of_fix (R := 9 / 10) (by norm_num) hFo,
    image_union, image_union, image_ball_of_translate hFa' (by norm_num),
    image_ball_of_translate hFb (by norm_num), image_ball_of_shrink hFc (by norm_num), e1, e2, e3]

end PlaneDiffeo

namespace BordismB

open PlanarDomain ClosedOrientedManifold

/-- **Comparison of the two planar models behind the Frobenius relation.**  A bordism from two
circles to two circles with the planar model of a gluing of the pair of pants with the reversed
pair of pants is equivalent to one with the planar model of a gluing of the two whiskered
pieces: the comparison diffeomorphism `PlaneDiffeo.exists_isOrientedDiffeo_frobenius` carries
the first model onto the second, with all four collars. -/
theorem equiv_of_planar_frobenius {X₁ X₂ : BordismB (circle.sum circle) (circle.sum circle)}
    {ι₁ : X₁.carrier → ℂ} (h₁ : X₁.IsPlanarEmbedding ι₁)
    (hr₁ : range ι₁ = Metric.closedBall 0 1 \ (Metric.ball (-1 / 48) (1 / 144) ∪
      (Metric.ball (1 / 48) (1 / 144) ∪ Metric.ball (1 / 2) (1 / 12))))
    (hin₁l : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₁ (X₁.inCollar (p.1, Sum.inl p.2)) =
        polar (-1 / 48) (1 / 144) (Manifold.halfLineCoord p.1, p.2))
    (hin₁r : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₁ (X₁.inCollar (p.1, Sum.inr p.2)) =
        polar (1 / 48) (1 / 144) (Manifold.halfLineCoord p.1, p.2))
    (hout₁l : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₁ (X₁.outCollar (p.1, Sum.inl p.2)) =
        polar 0 1 (-Manifold.halfLineCoord p.1, p.2))
    (hout₁r : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₁ (X₁.outCollar (p.1, Sum.inr p.2)) =
        1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)))
    {ι₂ : X₂.carrier → ℂ} (h₂ : X₂.IsPlanarEmbedding ι₂)
    (hr₂ : range ι₂ = Metric.closedBall 0 1 \ (Metric.ball (-1 / 4) (1 / 144) ∪
      (Metric.ball (1 / 4) (1 / 144) ∪ Metric.ball (7 / 24) (1 / 1728))))
    (hin₂l : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₂ (X₂.inCollar (p.1, Sum.inl p.2)) =
        polar (-1 / 4) (1 / 144) (Manifold.halfLineCoord p.1, p.2))
    (hin₂r : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₂ (X₂.inCollar (p.1, Sum.inr p.2)) =
        polar (1 / 4) (1 / 144) (Manifold.halfLineCoord p.1, p.2))
    (hout₂l : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₂ (X₂.outCollar (p.1, Sum.inl p.2)) =
        polar 0 1 (-Manifold.halfLineCoord p.1, p.2))
    (hout₂r : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε → ι₂ (X₂.outCollar (p.1, Sum.inr p.2)) =
        7 / 24 - conj (polar 0 (1 / 1728) (Manifold.halfLineCoord p.1, p.2))) :
    X₁.Equiv X₂ := by
  obtain ⟨F, hF, hFa, hFb, hFc, hFo⟩ := PlaneDiffeo.exists_isOrientedDiffeo_frobenius
  obtain ⟨εa, hεa, ha₁⟩ := hin₁l
  obtain ⟨εb, hεb, hb₁⟩ := hin₁r
  obtain ⟨εc, hεc, hc₁⟩ := hout₁l
  obtain ⟨εd, hεd, hd₁⟩ := hout₁r
  obtain ⟨εa', hεa', ha₂⟩ := hin₂l
  obtain ⟨εb', hεb', hb₂⟩ := hin₂r
  obtain ⟨εc', hεc', hc₂⟩ := hout₂l
  obtain ⟨εd', hεd', hd₂⟩ := hout₂r
  have hball : ∀ (c : ℂ) (t : ℝ) (w : Circle), ‖polar c (1 / 144) (t, w) - c‖ ≤ 1 / 96 :=
    fun c t w => by
      rw [norm_polar_sub c (by norm_num)]
      linarith [kappa_lt t]
  refine Equiv.of_isSmoothDomain complexOrientation h₁.isSmoothDomain h₂.isSmoothDomain
    h₁.preserves h₂.preserves hF ?_ ?_ ?_
  · rw [hr₁, hr₂]
    exact PlaneDiffeo.image_frobenius_region hFa hFb hFc hFo
  · refine ⟨min (min εa εb) (min εa' εb'), by positivity, ?_⟩
    rintro ⟨s, w | w⟩ hs
    · have hs1 : Manifold.halfLineCoord s < εa :=
        lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
      have hs2 : Manifold.halfLineCoord s < εa' :=
        lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
      change F (ι₁ (X₁.inCollar (s, Sum.inl w))) = ι₂ (X₂.inCollar (s, Sum.inl w))
      rw [ha₁ (s, w) hs1, ha₂ (s, w) hs2, hFa _ (hball _ _ _)]
      simp only [polar]
      ring
    · have hs1 : Manifold.halfLineCoord s < εb :=
        lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
      have hs2 : Manifold.halfLineCoord s < εb' :=
        lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_right _ _))
      change F (ι₁ (X₁.inCollar (s, Sum.inr w))) = ι₂ (X₂.inCollar (s, Sum.inr w))
      rw [hb₁ (s, w) hs1, hb₂ (s, w) hs2, hFb _ (hball _ _ _)]
      simp only [polar]
      ring
  · refine ⟨min (min (min εc εd) (min εc' εd')) (1 / 20), by positivity, ?_⟩
    rintro ⟨s, w | w⟩ hs
    · have hs1 : Manifold.halfLineCoord s < εc := lt_of_lt_of_le hs
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hs2 : Manifold.halfLineCoord s < εc' := lt_of_lt_of_le hs
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hs3 : Manifold.halfLineCoord s ≤ 1 / 20 := (lt_of_lt_of_le hs (min_le_right _ _)).le
      change F (ι₁ (X₁.outCollar (s, Sum.inl w))) = ι₂ (X₂.outCollar (s, Sum.inl w))
      rw [hc₁ (s, w) hs1, hc₂ (s, w) hs2]
      refine hFo _ ?_
      rw [← sub_zero (polar 0 1 (-Manifold.halfLineCoord s, w)), norm_polar_sub 0 one_pos,
        one_mul, kappa_neg]
      linarith [kappa_le_of_le hs3]
    · have hs1 : Manifold.halfLineCoord s < εd := lt_of_lt_of_le hs
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hs2 : Manifold.halfLineCoord s < εd' := lt_of_lt_of_le hs
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      change F (ι₁ (X₁.outCollar (s, Sum.inr w))) = ι₂ (X₂.outCollar (s, Sum.inr w))
      rw [hd₁ (s, w) hs1, hd₂ (s, w) hs2]
      have hn : ‖(1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord s, w)) : ℂ) - 1 / 2‖
          ≤ 1 / 8 := by
        have e : (1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord s, w)) : ℂ) - 1 / 2 =
            -conj (polar 0 (1 / 12) (Manifold.halfLineCoord s, w)) := by ring
        have hp := norm_polar_sub 0 (r := 1 / 12) (by norm_num) (Manifold.halfLineCoord s, w)
        rw [sub_zero] at hp
        rw [e, norm_neg, RCLike.norm_conj, hp]
        linarith [kappa_lt (Manifold.halfLineCoord s)]
      rw [hFc _ hn]
      simp only [polar, zero_add, map_mul, Complex.conj_ofReal]
      push_cast
      ring

end BordismB

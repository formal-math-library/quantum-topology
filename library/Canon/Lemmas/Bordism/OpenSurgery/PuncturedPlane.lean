/-
The ends of the plane punctured at the roots of unity.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The plane punctured at the roots of unity

For `d > 0` the plane without the `d`-th roots of unity has `d + 1` ends, on which the function
`q ↦ q ^ d - 1` is a power of the coordinate: one at infinity, with exponent `-d`, and one at
each root, with exponent `1`, for ends oriented with the time first.  It is the surface of the
surgery which replaces a circle covering a circle `d` times by `d` copies of the circle.

## Main results

* `BordismB.exists_polarOrientation`: the orientation of the circle with which polar coordinates
  preserve orientation.
* `BordismB.preservesAt_of_hasDerivAt_complex`: holomorphic maps preserve orientation.
* `BordismB.exists_puncturedPlaneEnds`: the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Complex

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismB

/-- A complex function with non-zero derivative preserves every constant orientation. -/
theorem preservesAt_of_hasDerivAt_complex {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z)
    (hf' : f' ≠ 0) (w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) f z := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos w ?_
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  show 0 < LinearMap.det
    ((ContinuousLinearMap.toSpanSingleton ℂ f').toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
  exact Complex.normSq_pos.2 (by simpa using hf')

/-- A complex function with non-zero derivative is a local diffeomorphism of the real plane. -/
theorem isLocalDiffeomorphAt_of_hasDerivAt_complex {f : ℂ → ℂ} {f' z : ℂ}
    (hfs : ∀ᶠ y in 𝓝 z, ContDiffAt ℂ ∞ f y) (hf : HasDerivAt f f' z) (hf' : f' ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (hfs.mono fun y hy => (hy.restrict_scalars ℝ).contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, (hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  have hb : Bijective fun u : ℂ => u * f' :=
    ⟨fun _ _ h => mul_right_cancel₀ hf' h, fun u => ⟨u / f', div_mul_cancel₀ u hf'⟩⟩
  exact hb

/-- Polar coordinates. -/
def polarMap (p : ℝ × Circle) : ℂ := (Real.exp p.1 : ℂ) * p.2

/-- Polar coordinates do not reach the centre. -/
theorem polarMap_ne_zero (p : ℝ × Circle) : polarMap p ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Circle.coe_ne_zero _)

/-- The norm of a point in polar coordinates. -/
theorem norm_polarMap (p : ℝ × Circle) : ‖polarMap p‖ = Real.exp p.1 := by
  rw [polarMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Polar coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_polarMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ polarMap := fun p => by
  have h : ∀ z : ℂ, z ≠ 0 → polarMap (Real.log ‖z‖, circleArg z) = z := fun z hz => by
    rw [polarMap, Real.exp_log (norm_pos_iff.2 hz), norm_mul_circleArg]
  have h' : ∀ q : ℝ × Circle, (Real.log ‖polarMap q‖, circleArg (polarMap q)) = q := fun q =>
    Prod.ext (by simp [norm_polarMap]) (circleArg_ofReal_mul_coe (Real.exp_pos _) _)
  refine ⟨
    { toFun := polarMap
      invFun := fun z => (Real.log ‖z‖, circleArg z)
      source := univ
      target := {z | z ≠ 0}
      map_source' := fun q _ => polarMap_ne_zero q
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => h' q
      right_inv' := h
      open_source := isOpen_univ
      open_target := isOpen_ne
      contMDiffOn_toFun := (((Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul
        (contMDiff_coe_sphere.comp contMDiff_snd)).congr fun q => by
          simp [polarMap, Complex.real_smul]).contMDiffOn
      contMDiffOn_invFun := fun z hz => (ContMDiffAt.prodMk
        (((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z
          (contDiffAt_norm ℝ hz)).contMDiffAt)
        (contMDiffAt_circleArg hz)).contMDiffWithinAt },
    mem_univ _, fun _ _ => rfl⟩

/-- **The orientation of the circle in polar coordinates.** -/
theorem exists_polarOrientation (w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    ∃ R : Manifold.Orientation (𝓡 1) Circle, ∀ p, (Manifold.lineOrientation.prod R).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) polarMap p := by
  have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
  let oC := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w
  have hb : ∀ q, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) polarMap q) := fun q =>
    (isLocalDiffeomorph_polarMap q).bijective_mfderiv (by simp)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) 1 polarMap :=
    isLocalDiffeomorph_polarMap.contMDiff.of_le (by simp)
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_eq_prod_right Manifold.lineOrientation (0 : ℝ)
    (oC.comap polarMap hs hb)
  have h0 : ∀ y, (Manifold.lineOrientation.prod R).PreservesAt oC polarMap (0, y) := fun y => by
    obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap oC polarMap hs hb (0, y)
    refine ⟨A, hA, ?_⟩
    rw [← hR y]
    exact hAo
  refine ⟨R, fun p => ?_⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.lineOrientation.prod R) oC (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => isLocalDiffeomorph_polarMap x) with h | h
  · exact h p (mem_univ _)
  · exact absurd (h (0, p.2) (mem_univ _)) (h0 p.2).not_neg

/-- The logarithm of the radius of the ends: it increases from `-∞` to `-log 2`. -/
def endLogRadius (s : ℝ) : ℝ := s - Real.log (1 + Real.exp s) - Real.log 2

/-- The radius of the ends. -/
theorem exp_endLogRadius (s : ℝ) :
    Real.exp (endLogRadius s) = Real.exp s / (1 + Real.exp s) / 2 := by
  rw [endLogRadius, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log two_pos]

/-- The logarithm of the radius has positive derivative. -/
theorem hasDerivAt_endLogRadius (s : ℝ) :
    HasDerivAt endLogRadius (1 / (1 + Real.exp s)) s := by
  have hne : (1 : ℝ) + Real.exp s ≠ 0 := by positivity
  refine (((hasDerivAt_id s).sub (((Real.hasDerivAt_exp s).const_add 1).log hne)).sub_const
    (Real.log 2)).congr_deriv ?_
  field_simp
  ring

/-- The logarithm of the radius is increasing. -/
theorem strictMono_endLogRadius : StrictMono endLogRadius :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_endLogRadius s).deriv]
    positivity

/-- The coordinate of the ends, in the punctured disc of radius `1 / 2`. -/
def endCoord (p : ℝ × Circle) : ℂ := polarMap (endLogRadius p.1, p.2)

/-- The coordinate lies in the disc of radius `1 / 2`. -/
theorem norm_endCoord_lt (p : ℝ × Circle) : ‖endCoord p‖ < 1 / 2 := by
  rw [endCoord, norm_polarMap, exp_endLogRadius]
  have h : Real.exp p.1 / (1 + Real.exp p.1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- The direction of the coordinate. -/
theorem circleArg_endCoord (p : ℝ × Circle) : circleArg (endCoord p) = p.2 :=
  circleArg_ofReal_mul_coe (Real.exp_pos _) _

/-- The coordinate is a local diffeomorphism which preserves orientation. -/
theorem endCoord_localDiffeo {R : Manifold.Orientation (𝓡 1) Circle}
    {oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
    (hR : ∀ q, (Manifold.lineOrientation.prod R).PreservesAt oC polarMap q) (p : ℝ × Circle) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ endCoord p ∧
      (Manifold.lineOrientation.prod R).PreservesAt oC endCoord p := by
  have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
  have hne : ∀ s : ℝ, (1 : ℝ) + Real.exp s ≠ 0 := fun s => by positivity
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ endLogRadius p.1 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun s =>
        (((contDiffAt_id.sub (((contDiffAt_const.add Real.contDiff_exp.contDiffAt).log
          (hne s)))).sub contDiffAt_const)).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, (hasDerivAt_endLogRadius p.1).hasFDerivAt.fderiv]
    have hb : Bijective fun u : ℝ => u * (1 / (1 + Real.exp p.1)) :=
      ⟨fun _ _ h => mul_right_cancel₀ (by positivity) h,
        fun u => ⟨u / (1 / (1 + Real.exp p.1)), div_mul_cancel₀ u (by positivity)⟩⟩
    exact hb
  have hm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map endLogRadius id) p :=
    hd.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)
  refine ⟨IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ hm (isLocalDiffeomorph_polarMap _),
    Manifold.Orientation.PreservesAt.comp (g := polarMap) (f := Prod.map endLogRadius id) (hR _)
      ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        (hasDerivAt_endLogRadius p.1) (by positivity) _).prodMap
          (Manifold.Orientation.preservesAt_id R p.2) (hd.mdifferentiableAt (by simp))
          mdifferentiableAt_id)
      ((isLocalDiffeomorph_polarMap _).mdifferentiableAt (by simp))
      (hm.mdifferentiableAt (by simp))⟩

/-- The coordinate is injective. -/
theorem injective_endCoord : Injective endCoord := fun p q h => by
  have h1 := congrArg (‖·‖) h
  simp only [endCoord, norm_polarMap] at h1
  exact Prod.ext (strictMono_endLogRadius.injective (Real.exp_injective h1))
    (by rw [← circleArg_endCoord p, h, circleArg_endCoord])

/-- The coordinates of the times up to `s₀`. -/
theorem exists_endCoord_eq {s₀ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hs : ‖z‖ ≤ Real.exp (endLogRadius s₀)) : ∃ p : ℝ × Circle, p.1 ≤ s₀ ∧ endCoord p = z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb : 2 * ‖z‖ < 1 := by
    have h := norm_endCoord_lt (s₀, 1)
    rw [endCoord, norm_polarMap] at h
    linarith
  have he : Real.exp (endLogRadius (Real.log (2 * ‖z‖ / (1 - 2 * ‖z‖)))) = ‖z‖ := by
    rw [exp_endLogRadius, Real.exp_log (div_pos (by linarith) (by linarith))]
    have h1 : 1 - 2 * ‖z‖ ≠ 0 := by linarith
    rw [show 1 + 2 * ‖z‖ / (1 - 2 * ‖z‖) = 1 / (1 - 2 * ‖z‖) by
      rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring]
    rw [div_div_div_cancel_right₀ h1, div_one, mul_div_cancel_left₀ _ two_ne_zero]
  refine ⟨(Real.log (2 * ‖z‖ / (1 - 2 * ‖z‖)), circleArg z), ?_, ?_⟩
  · exact strictMono_endLogRadius.le_iff_le.1 (Real.exp_le_exp.1 (he.le.trans hs))
  · rw [endCoord, polarMap, he, norm_mul_circleArg]

variable (d : ℕ)

/-- The ends of the plane punctured at the `d`-th roots of unity, as functions of the coordinate:
`0` is the end at infinity, the others are the ends at the roots. -/
def punctureBranch (j : Fin (d + 1)) (w : ℂ) : ℂ :=
  Fin.cases (w⁻¹ * (1 + w ^ d) ^ ((d : ℂ)⁻¹))
    (fun i => cexp (2 * Real.pi * I / d) ^ (i : ℕ) * (1 + w) ^ ((d : ℂ)⁻¹)) j

/-- The exponent of an end. -/
def punctureExponent (j : Fin (d + 1)) : ℤ := Fin.cases (-(d : ℤ)) (fun _ => 1) j

variable {d}

/-- The value of `q ^ d - 1` on an end. -/
theorem punctureBranch_pow_sub_one (hd : 0 < d) (j : Fin (d + 1)) (w : ℂ) :
    punctureBranch d j w ^ d - 1 = if j = 0 then
      (w⁻¹) ^ d * (1 + w ^ d) - 1 else w := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [punctureBranch, mul_pow, cpow_nat_inv_pow _ hd.ne']
  · have hζ : cexp (2 * Real.pi * I / d) ^ d = 1 :=
      (isPrimitiveRoot_exp d hd.ne').pow_eq_one
    simp [punctureBranch, mul_pow, cpow_nat_inv_pow _ hd.ne', Fin.succ_ne_zero,
      pow_right_comm _ (i : ℕ) d, hζ]

/-- The value of `q ^ d - 1` on an end is a power of the coordinate. -/
theorem punctureBranch_pow (hd : 0 < d) (j : Fin (d + 1)) {w : ℂ} (hw : w ≠ 0) :
    punctureBranch d j w ^ d - 1 = w ^ punctureExponent d j := by
  rw [punctureBranch_pow_sub_one hd]
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [if_pos rfl]
    simp only [punctureExponent, Fin.cases_zero, zpow_neg, zpow_natCast, inv_pow]
    field_simp
    ring
  · simp [punctureExponent, Fin.succ_ne_zero]

/-- The ends are smooth local diffeomorphisms which preserve orientation. -/
theorem punctureBranch_localDiffeo (hd : 0 < d) (j : Fin (d + 1)) {w : ℂ} (hw : w ≠ 0)
    (hw1 : ‖w‖ < 1) (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (punctureBranch d j) w ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) (punctureBranch d j) w := by
  have hslit : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ∈ slitPlane := fun z hz => Or.inl (by
    have := (abs_le.1 (abs_re_le_norm z)).1
    simp only [add_re, one_re]
    linarith)
  have hs : ∀ᶠ z in 𝓝 w, ContDiffAt ℂ ∞ (punctureBranch d j) z := by
    filter_upwards [isOpen_ne.mem_nhds hw,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hw1] with z hz hz1
    refine Fin.cases ?_ (fun i => ?_) j
    · have h1 : ‖z ^ d‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hz1 hd.ne'
      exact ((analyticAt_inv hz).mul
        ((analyticAt_const.add (analyticAt_id.pow d)).cpow analyticAt_const
          (hslit _ h1))).contDiffAt
    · exact (analyticAt_const.mul
        ((analyticAt_const.add analyticAt_id).cpow analyticAt_const (hslit _ hz1))).contDiffAt
  have h := (hs.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hne : deriv (punctureBranch d j) w ≠ 0 := fun h0 => by
    have h1 := ((h.pow d).sub_const 1).congr_of_eventuallyEq (f₁ := fun z => z ^ punctureExponent d j)
      (by filter_upwards [isOpen_ne.mem_nhds hw] with z hz using (punctureBranch_pow hd j hz).symm)
    have h2 := h1.unique (hasDerivAt_zpow (punctureExponent d j) w (Or.inl hw))
    rw [h0, mul_zero] at h2
    refine mul_ne_zero (Int.cast_ne_zero.2 ?_) (zpow_ne_zero _ hw) h2.symm
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [punctureExponent, hd.ne']
  exact ⟨isLocalDiffeomorphAt_of_hasDerivAt_complex hs h hne,
    preservesAt_of_hasDerivAt_complex h hne o⟩

/-- The ends do not meet and are injective. -/
theorem punctureBranch_injective (hd : 0 < d) {j j' : Fin (d + 1)} {w w' : ℂ} (hw : w ≠ 0)
    (hw' : w' ≠ 0) (h1 : ‖w‖ < 1) (h1' : ‖w'‖ < 1)
    (h : punctureBranch d j w = punctureBranch d j' w') : j = j' ∧ w = w' := by
  have he : w ^ punctureExponent d j = w' ^ punctureExponent d j' := by
    rw [← punctureBranch_pow hd j hw, ← punctureBranch_pow hd j' hw', h]
  have hlarge : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → 1 < ‖z ^ (-(d : ℤ))‖ := fun z hz hz1 => by
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow]
    exact (one_lt_inv₀ (pow_pos (norm_pos_iff.2 hz) d)).2 (pow_lt_one₀ (norm_nonneg _) hz1 hd.ne')
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨i', rfl⟩ <;>
    simp only [punctureExponent, Fin.cases_zero, Fin.cases_succ, zpow_one] at he
  · have hp : w ^ d = w' ^ d := by
      rwa [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_inj] at he
    simp only [punctureBranch, Fin.cases_zero, hp] at h
    have hne : (1 + w' ^ d) ^ ((d : ℂ)⁻¹) ≠ 0 := fun h0 => by
      have h3 := cpow_nat_inv_pow (1 + w' ^ d) hd.ne'
      rw [h0, zero_pow hd.ne'] at h3
      have : ‖w' ^ d‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h3.symm]; simp
      rw [norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg _) h1' hd.ne').ne this
    exact ⟨rfl, inv_inj.1 (mul_right_cancel₀ hne h)⟩
  · have := congrArg (‖·‖) he
    linarith [hlarge w hw h1]
  · have := congrArg (‖·‖) he
    linarith [hlarge w' hw' h1']
  · subst he
    simp only [punctureBranch, Fin.cases_succ] at h
    have hne : (1 + w) ^ ((d : ℂ)⁻¹) ≠ 0 := fun h0 => by
      have h3 := cpow_nat_inv_pow (1 + w) hd.ne'
      rw [h0, zero_pow hd.ne'] at h3
      rw [eq_neg_of_add_eq_zero_right h3.symm] at h1
      simp at h1
    exact ⟨congrArg Fin.succ (Fin.ext ((isPrimitiveRoot_exp d hd.ne').pow_inj i.2 i'.2
      (mul_right_cancel₀ hne h))), rfl⟩

/-- Every point at which `q ^ d - 1` is a power of small norm lies on an end. -/
theorem exists_punctureBranch_eq (hd : 0 < d) {q : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hq : q ^ d ≠ 1) (h : ‖q ^ d - 1‖ ≤ r ∨ (r ^ d)⁻¹ ≤ ‖q ^ d - 1‖) :
    ∃ (j : Fin (d + 1)) (w : ℂ), w ≠ 0 ∧ ‖w‖ ≤ r ∧ punctureBranch d j w = q := by
  have : NeZero d := ⟨hd.ne'⟩
  have hne : ∀ {z : ℂ}, (1 + z) ≠ 0 → (1 + z) ^ ((d : ℂ)⁻¹) ≠ 0 := fun {z} hz h0 => hz (by
    rw [← cpow_nat_inv_pow (1 + z) hd.ne', h0, zero_pow hd.ne'])
  set w := q ^ d - 1 with hw
  rcases h with h | h
  · have hq0 : 1 + w ≠ 0 := fun h0 => by
      rw [eq_neg_of_add_eq_zero_right h0] at h
      simp at h
      linarith
    obtain ⟨i, hi, hiζ⟩ := (isPrimitiveRoot_exp d hd.ne').eq_pow_of_pow_eq_one
      (ξ := q / (1 + w) ^ ((d : ℂ)⁻¹)) (by
        rw [div_pow, cpow_nat_inv_pow _ hd.ne', div_eq_one_iff_eq hq0, hw]
        ring)
    refine ⟨Fin.succ ⟨i, hi⟩, w, sub_ne_zero.2 hq, h, ?_⟩
    simp only [punctureBranch, Fin.cases_succ]
    rw [hiζ, div_mul_cancel₀ _ (hne hq0)]
  · have hlarge : 1 < ‖w‖ :=
      ((one_lt_inv₀ (pow_pos hr d)).2 (pow_lt_one₀ hr.le hr1 hd.ne')).trans_le h
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have hq0 : 1 + w⁻¹ ≠ 0 := fun h0 => by
      have : ‖w⁻¹‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0]; simp
      rw [norm_inv, inv_eq_one] at this
      linarith
    -- the coordinate at infinity
    set u := q / (1 + w⁻¹) ^ ((d : ℂ)⁻¹) with hu
    have hud : u ^ d = w := by
      rw [hu, div_pow, cpow_nat_inv_pow _ hd.ne', div_eq_iff hq0, hw, mul_add,
        mul_inv_cancel₀ hw0]
      ring
    have hu0 : u ≠ 0 := fun h0 => hw0 (by rw [← hud, h0, zero_pow hd.ne'])
    refine ⟨0, u⁻¹, inv_ne_zero hu0, ?_, ?_⟩
    · rw [norm_inv]
      refine inv_le_of_inv_le₀ hr ((pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hd.ne').1 ?_)
      rwa [inv_pow, ← norm_pow, hud]
    · simp only [punctureBranch, Fin.cases_zero, inv_inv, inv_pow, hud]
      rw [hu, div_mul_cancel₀ _ (hne hq0)]

/-- **The ends of the plane punctured at the roots of unity.**  They are disjoint, closed in the
punctured plane towards the punctures, with compact complements, and `q ^ d - 1` has the
direction of a power of the coordinate on each. -/
theorem exists_puncturedPlaneEnds (hd : 0 < d) (o : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))
    {R : Manifold.Orientation (𝓡 1) Circle} (hR : ∀ q, (Manifold.lineOrientation.prod R).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) polarMap q) :
    ∃ e : Fin (d + 1) → ℝ × Circle → ℂ,
      (∀ j j' p p', e j p = e j' p' → j = j' ∧ p = p') ∧
      (∀ j p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (e j) p ∧
        (Manifold.lineOrientation.prod R).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) o) (e j) p) ∧
      (∀ j p, e j p ^ d ≠ 1 ∧
        circleArg (e j p ^ d - 1) = p.2 ^ punctureExponent d j) ∧
      (∀ s₀, ∃ C : Set ℂ, IsClosed C ∧
        ∀ q : ℂ, q ^ d ≠ 1 → (q ∈ C ↔ ∃ j p, p.1 ≤ s₀ ∧ e j p = q)) ∧
      ∀ s₀, ∃ K : Set ℂ, IsCompact K ∧ (∀ q ∈ K, q ^ d ≠ 1) ∧
        ∀ q : ℂ, q ^ d ≠ 1 → (∀ j p, p.1 < s₀ → e j p ≠ q) → q ∈ K := by
  have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
  have hlt : ∀ p, ‖endCoord p‖ < 1 := fun p => by linarith [norm_endCoord_lt p]
  have hne : ∀ p : ℝ × Circle, endCoord p ≠ 0 := fun p => polarMap_ne_zero _
  have hpow : ∀ j p, punctureBranch d j (endCoord p) ^ d - 1 =
      endCoord p ^ punctureExponent d j := fun j p => punctureBranch_pow hd j (hne p)
  refine ⟨fun j p => punctureBranch d j (endCoord p), fun j j' p p' h => ?_, fun j p => ?_,
    fun j p => ?_, fun s₀ => ?_, fun s₀ => ?_⟩
  · obtain ⟨h1, h2⟩ := punctureBranch_injective hd (hne p) (hne p') (hlt p) (hlt p') h
    exact ⟨h1, injective_endCoord h2⟩
  · have h1 := endCoord_localDiffeo hR p
    have h2 := punctureBranch_localDiffeo hd j (hne p) (hlt p) o
    exact ⟨IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ h1.1 h2.1,
      Manifold.Orientation.PreservesAt.comp (g := punctureBranch d j) h2.2 h1.2
        (h2.1.mdifferentiableAt (by simp)) (h1.1.mdifferentiableAt (by simp))⟩
  · refine ⟨fun h => zpow_ne_zero (punctureExponent d j) (hne p) ?_, ?_⟩
    · rw [← hpow j p, h, sub_self]
    · rw [hpow, circleArg_zpow (hne p), circleArg_endCoord]
  all_goals
    set r := Real.exp (endLogRadius s₀) with hr
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := by
      have h := hlt (s₀, 1)
      rwa [endCoord, norm_polarMap] at h
  · refine ⟨{q | ‖q ^ d - 1‖ ≤ r} ∪ {q | (r ^ d)⁻¹ ≤ ‖q ^ d - 1‖},
      (isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le continuous_const (by fun_prop)), fun q hq => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨j, w, hw, hwr, hjw⟩ := exists_punctureBranch_eq hd hr0 hr1 hq h
      obtain ⟨p, hp, rfl⟩ := exists_endCoord_eq hw hwr
      exact ⟨j, p, hp, hjw⟩
    · rintro ⟨j, p, hp, rfl⟩
      have hle : ‖endCoord p‖ ≤ r := by
        rw [endCoord, norm_polarMap]
        exact Real.exp_le_exp.2 (strictMono_endLogRadius.monotone hp)
      show ‖punctureBranch d j (endCoord p) ^ d - 1‖ ≤ r ∨
        (r ^ d)⁻¹ ≤ ‖punctureBranch d j (endCoord p) ^ d - 1‖
      rw [hpow, norm_zpow]
      refine Fin.cases (Or.inr ?_) (fun i => Or.inl ?_) j
      · simp only [punctureExponent, Fin.cases_zero, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos (norm_pos_iff.2 (hne p)) d)
          (pow_le_pow_left₀ (norm_nonneg _) hle d)
      · simpa [punctureExponent] using hle
  · refine ⟨{q | r ≤ ‖q ^ d - 1‖ ∧ ‖q ^ d - 1‖ ≤ (r ^ d)⁻¹}, ?_, fun q hq h => ?_,
      fun q hq h => ?_⟩
    · have hc : Continuous fun q : ℂ => ‖q ^ d - 1‖ := by fun_prop
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
        ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (r ^ d)⁻¹ + 1)).subset fun q hq => ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases le_total ‖q‖ 1 with h | h
      · linarith [inv_nonneg.2 (pow_nonneg hr0.le d)]
      · have h3 : ‖q ^ d‖ ≤ ‖q ^ d - 1‖ + 1 := by
          simpa using norm_add_le (q ^ d - 1) 1
        rw [norm_pow] at h3
        linarith [le_self_pow₀ h hd.ne', hq.2]
    · simp only [mem_ofPred_eq, h, sub_self, norm_zero] at hq
      linarith [hq.1]
    · by_contra hq'
      simp only [mem_ofPred_eq, not_and_or, not_le] at hq'
      -- move to a slightly earlier time
      obtain ⟨s₁, hs₁, h1⟩ : ∃ s₁ < s₀, ‖q ^ d - 1‖ ≤ Real.exp (endLogRadius s₁) ∨
          ((Real.exp (endLogRadius s₁)) ^ d)⁻¹ ≤ ‖q ^ d - 1‖ := by
        have hc : Continuous endLogRadius :=
          continuous_iff_continuousAt.2 fun s => (hasDerivAt_endLogRadius s).continuousAt
        rcases hq' with h1 | h1
        · obtain ⟨s₁, hs, hss⟩ := (((Real.continuous_exp.comp hc).continuousAt.eventually
            (isOpen_Ioi.mem_nhds h1)).filter_mono nhdsWithin_le_nhds |>.and
              (self_mem_nhdsWithin (s := Iio s₀))).exists
          exact ⟨s₁, hss, Or.inl (le_of_lt hs)⟩
        · obtain ⟨s₁, hs, hss⟩ := ((((((Real.continuous_exp.comp hc).pow d).inv₀ fun s =>
            pow_ne_zero _ (Real.exp_ne_zero _))).continuousAt.eventually
              (isOpen_Iio.mem_nhds h1)).filter_mono nhdsWithin_le_nhds |>.and
                (self_mem_nhdsWithin (s := Iio s₀))).exists
          exact ⟨s₁, hss, Or.inr (le_of_lt hs)⟩
      have hr2 : Real.exp (endLogRadius s₁) < 1 :=
        (Real.exp_lt_exp.2 (strictMono_endLogRadius hs₁)).trans hr1
      obtain ⟨j, w, hw, hwr, hjw⟩ :=
        exists_punctureBranch_eq hd (Real.exp_pos _) hr2 hq h1
      obtain ⟨p, hp, rfl⟩ := exists_endCoord_eq hw hwr
      exact h j p (lt_of_le_of_lt hp hs₁) hjw

end BordismB

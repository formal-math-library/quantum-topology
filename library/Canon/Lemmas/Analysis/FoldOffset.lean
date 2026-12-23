/-
Where the image of the axis under a plane map with a fold meets the image of a nearby offset curve,
the two cross transversally.
-/
import Canon.Lemmas.Analysis.PlaneJacobian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Offsets of a curve across a fold

Let `P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)` be a map of class `C²` near a point `(σ₁, 0)` of the
axis at which its Jacobian determinant `Skein.paramJac P` vanishes while the axis curve
`σ ↦ P (σ, 0)` is immersed.  If the Jacobian has a simple zero along the axis there (a *fold* of
`P` over the axis), then the axis curve may meet the image of a curve running at a small positive
height `h` above the axis, but only transversally, as long as the slope of that curve is at most a
fixed multiple of its height.  This is the local computation behind the regularity of the thin
closed bands in a band over a rectangle: their centre lines run along the axis and come back at
an exponentially flat positive height.

## Main results

* `Skein.planeDet_ne_zero_of_fold_aux`: the estimate, for vectors that satisfy the first order
  expansions at a fold.
* `Skein.exists_forall_planeDet_ne_zero_of_fold`: the fold lemma.
-/

open Diagram (planeDet)
open Reidemeister Reidemeister.Smooth
open scoped Topology

namespace Skein

/-- The estimate behind the fold lemma.  Let `v ≠ 0`, `Aσ`, `At` be plane vectors and `lam` a
number with `N = lam * planeDet Aσ v + planeDet v At ≠ 0`.  There is `ε > 0` such that for all
vectors `g`, `g'` within `ε` of `v` and `k` within `ε` of `lam • v`, and all numbers `u` and
`h > 0` with `‖(u - lam * h) • v‖` and `‖g - g' - (u • Aσ - h • At)‖` at most `ε * max |u| h`, the
vector `g` is not parallel to any `a • g' + c • k` with `a ≠ 0` and `|c| ≤ K * h * |a|`.  (Here
`g`, `g'` stand for the derivatives along the axis at `(σ, 0)`, `(σ', h)`, with `u = σ - σ'`, and
`k` for the transversal derivative at `(σ', h)`.) -/
theorem planeDet_ne_zero_of_fold_aux {v Aσ At : EuclideanSpace ℝ (Fin 2)} {lam N : ℝ}
    (hv : v ≠ 0) (hN : N ≠ 0) (hNeq : N = lam * planeDet Aσ v + planeDet v At) (K : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g g' k : EuclideanSpace ℝ (Fin 2)) (u h a c : ℝ), 0 < h → a ≠ 0 →
      |c| ≤ K * h * |a| → ‖(u - lam * h) • v‖ ≤ ε * max |u| h →
      ‖g - g' - (u • Aσ - h • At)‖ ≤ ε * max |u| h → ‖g - v‖ ≤ ε → ‖g' - v‖ ≤ ε →
      ‖k - lam • v‖ ≤ ε → planeDet g (a • g' + c • k) ≠ 0 := by
  have hn0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖v‖ := ⟨_, rfl⟩
  rw [← hn] at hn0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * |lam| + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg lam]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖Aσ‖ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ‖At‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ norm_nonneg _
  have hT0 : 0 ≤ T := hT ▸ norm_nonneg _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * n ^ 2 * M + 2 * n * M * B + n * (|lam| * B + T) :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = n ^ 2 * (|lam| + 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = C₁ + |K| * C₂ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 2) (|N| / (2 * (C + 1))) := ⟨_, rfl⟩
  have hN0 : 0 < |N| := abs_pos.mpr hN
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη2 : η ≤ 1 / 2 := hη ▸ min_le_left _ _
  have hηC : η * C < |N| := by
    have h2C : 0 < 2 * (C + 1) := by positivity
    have h1 : η * (2 * (C + 1)) ≤ |N| := by
      rw [← le_div_iff₀ h2C]
      exact hη ▸ min_le_right _ _
    linarith [mul_nonneg hη0.le hC0]
  refine ⟨n * η, by positivity, ?_⟩
  intro g g' k u h a c hh ha hc h1 h2 h3 h4 h5
  have e1 : |u - lam * h| ≤ η * max |u| h := by
    rw [norm_smul, Real.norm_eq_abs, ← hn] at h1
    refine le_of_mul_le_mul_right ?_ hn0
    calc |u - lam * h| * n ≤ n * η * max |u| h := h1
      _ = η * max |u| h * n := by ring
  have hmax0 : 0 ≤ max |u| h := le_max_of_le_right hh.le
  have e2 : max |u| h ≤ M * h := by
    have hu : |u| ≤ |lam| * h + |u - lam * h| := by
      have := abs_add_le (lam * h) (u - lam * h)
      rwa [show lam * h + (u - lam * h) = u by ring, abs_mul, abs_of_pos hh] at this
    have hh' : h ≤ M * h := le_mul_of_one_le_left hh.le hM1
    refine max_le ?_ hh'
    rcases le_total |u| h with hle | hle
    · exact hle.trans hh'
    · rw [max_eq_left hle] at e1
      have e0 : η * |u| ≤ 1 / 2 * |u| := mul_le_mul_of_nonneg_right hη2 (abs_nonneg u)
      have e5 : (2 * |lam| + 1) * h = 2 * |lam| * h + h := by ring
      rw [hM, e5]; linarith
  have e3 : |u - lam * h| ≤ η * (M * h) := e1.trans (by gcongr)
  have e4 : ‖g - g' - (u • Aσ - h • At)‖ ≤ n * η * (M * h) := h2.trans (by gcongr)
  have hg' : ‖g'‖ ≤ 2 * n := by
    have e0 := norm_le_insert' g' v
    have e5 : n * η ≤ n * (1 / 2) := mul_le_mul_of_nonneg_left hη2 hn0.le
    rw [← hn] at e0
    linarith
  have hk : ‖k‖ ≤ |lam| * n + n := by
    have e0 := norm_le_insert' k (lam • v)
    have e5 : n * η ≤ n := mul_le_of_le_one_right hn0.le (hη2.trans (by norm_num))
    rw [norm_smul, Real.norm_eq_abs, ← hn] at e0
    linarith
  have id1 : planeDet g g' - h * N = planeDet (g - g' - (u • Aσ - h • At)) g' +
      (u - lam * h) * planeDet Aσ g' +
      h * (lam * planeDet Aσ (g' - v) - planeDet At (g' - v)) := by
    rw [hNeq]; simp [planeDet]; ring
  have b1 : |planeDet g g' - h * N| ≤ η * h * C₁ := by
    rw [id1]
    have t1 : |planeDet (g - g' - (u • Aσ - h • At)) g'| ≤ n * η * (M * h) * (2 * n) :=
      (abs_planeDet_le _ _).trans (mul_le_mul e4 hg' (norm_nonneg _) (by positivity))
    have t2 : |(u - lam * h) * planeDet Aσ g'| ≤ η * (M * h) * (B * (2 * n)) := by
      rw [abs_mul]
      refine mul_le_mul e3 ((abs_planeDet_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [← hB]; gcongr
    have t3 : |h * (lam * planeDet Aσ (g' - v) - planeDet At (g' - v))| ≤
        h * (|lam| * (B * (n * η)) + T * (n * η)) := by
      rw [abs_mul, abs_of_pos hh]
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_planeDet_le _ _).trans ?_) (abs_nonneg _)
        rw [← hB]; gcongr
      · refine (abs_planeDet_le _ _).trans ?_
        rw [← hT]; gcongr
    calc |planeDet (g - g' - (u • Aσ - h • At)) g' + (u - lam * h) * planeDet Aσ g' +
          h * (lam * planeDet Aσ (g' - v) - planeDet At (g' - v))|
        ≤ |planeDet (g - g' - (u • Aσ - h • At)) g'| + |(u - lam * h) * planeDet Aσ g'| +
          |h * (lam * planeDet Aσ (g' - v) - planeDet At (g' - v))| := abs_add_three _ _ _
      _ ≤ n * η * (M * h) * (2 * n) + η * (M * h) * (B * (2 * n)) +
          h * (|lam| * (B * (n * η)) + T * (n * η)) := add_le_add (add_le_add t1 t2) t3
      _ = η * h * C₁ := by rw [hC₁]; ring
  have id2 : planeDet g k = planeDet (g - v) k + planeDet v (k - lam • v) := by
    simp [planeDet]; ring
  have b2 : |planeDet g k| ≤ η * C₂ := by
    rw [id2]
    have t1 : |planeDet (g - v) k| ≤ n * η * (|lam| * n + n) :=
      (abs_planeDet_le _ _).trans (mul_le_mul h3 hk (norm_nonneg _) (by positivity))
    have t2 : |planeDet v (k - lam • v)| ≤ n * (n * η) := by
      refine (abs_planeDet_le _ _).trans ?_
      rw [← hn]; gcongr
    calc |planeDet (g - v) k + planeDet v (k - lam • v)|
        ≤ |planeDet (g - v) k| + |planeDet v (k - lam • v)| := abs_add_le _ _
      _ ≤ n * η * (|lam| * n + n) + n * (n * η) := add_le_add t1 t2
      _ = η * C₂ := by rw [hC₂]; ring
  intro h0
  rw [planeDet_add_right, planeDet_smul_right, planeDet_smul_right] at h0
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hK : K * h * |a| ≤ |K| * h * |a| := by
    gcongr
    exact le_abs_self K
  have k1 : |a| * |planeDet g g'| = |c| * |planeDet g k| := by
    rw [← abs_mul, ← abs_mul, show a * planeDet g g' = -(c * planeDet g k) by linarith, abs_neg]
  have k2 : |a| * |planeDet g g'| ≤ |a| * (|K| * h * (η * C₂)) := by
    rw [k1]
    calc |c| * |planeDet g k| ≤ (|K| * h * |a|) * (η * C₂) :=
          mul_le_mul (hc.trans hK) b2 (abs_nonneg _) (by positivity)
      _ = |a| * (|K| * h * (η * C₂)) := by ring
  have k3 : |planeDet g g'| ≤ |K| * h * (η * C₂) := le_of_mul_le_mul_left k2 ha0
  have k4 : h * |N| - η * h * C₁ ≤ |planeDet g g'| := by
    have := abs_sub_abs_le_abs_sub (h * N) (planeDet g g')
    rw [abs_mul, abs_of_pos hh, abs_sub_comm] at this
    linarith
  have k5 : h * |N| ≤ h * (η * C) := by
    have e0 : h * (η * (C₁ + |K| * C₂)) = η * h * C₁ + |K| * h * (η * C₂) := by ring
    rw [hC, e0]; linarith
  exact absurd (le_of_mul_le_mul_left k5 hh) (not_le.mpr hηC)

/-- **The fold lemma.**  Let `P` be a map of class `C²` at the point `(σ₁, 0)` of the axis, with
nonzero derivative along the axis there, whose Jacobian determinant vanishes at the point and has
nonzero derivative along the axis.  Then for every `K` there is `ρ > 0` such that, whenever a
point `P (σ, 0)` of the axis curve equals a point `P (σ', h)` at a height `0 < h < ρ`, with `σ`,
`σ'` within `ρ` of `σ₁`, the velocity of the axis curve at `σ` is not parallel to the image, under
the derivative of `P` at `(σ', h)`, of any vector `(a, c)` with `a ≠ 0` and
`|c| ≤ K * h * |a|`. -/
theorem exists_forall_planeDet_ne_zero_of_fold {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ : ℝ}
    (hP : ContDiffAt ℝ 2 P (σ₁, 0)) (hv : fderiv ℝ P (σ₁, 0) (1, 0) ≠ 0)
    (h0 : paramJac P (σ₁, 0) = 0) (h1 : fderiv ℝ (paramJac P) (σ₁, 0) (1, 0) ≠ 0)
    (K : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ σ' h a c : ℝ, |σ - σ₁| < ρ → |σ' - σ₁| < ρ → 0 < h → h < ρ → a ≠ 0 →
      |c| ≤ K * h * |a| → P (σ, 0) = P (σ', h) →
      planeDet (fderiv ℝ P (σ, 0) (1, 0)) (fderiv ℝ P (σ', h) (a, c)) ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ × ℝ, z₀ = (σ₁, 0) := ⟨_, rfl⟩
  rw [← hz₀] at hP hv h0 h1
  -- the derivative of `P` is of class `C¹` at the point, with symmetric derivative
  have hD : ContDiffAt ℝ 1 (fderiv ℝ P) z₀ := hP.fderiv_right (by norm_num)
  have hDd : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) z₀) z₀ :=
    (hD.differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ P z₀ := hP.isSymmSndFDerivAt (by simp)
  have hGc : ∀ e : ℝ × ℝ, ContDiffAt ℝ 1 (fun z => fderiv ℝ P z e) z₀ := fun e =>
    hD.clm_apply contDiffAt_const
  have hGd : ∀ e : ℝ × ℝ, HasFDerivAt (fun z => fderiv ℝ P z e)
      ((fderiv ℝ (fderiv ℝ P) z₀).flip e) z₀ := fun e => by
    simpa using hDd.clm_apply (hasFDerivAt_const e z₀)
  -- the second partial derivative at the point is a multiple of the first
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, fderiv ℝ P z₀ (0, 1) = lam • fderiv ℝ P z₀ (1, 0) := by
    obtain ⟨v, hv'⟩ : ∃ v, v = fderiv ℝ P z₀ (1, 0) := ⟨_, rfl⟩
    obtain ⟨w, hw'⟩ : ∃ w, w = fderiv ℝ P z₀ (0, 1) := ⟨_, rfl⟩
    have h0' : v 0 * w 1 - v 1 * w 0 = 0 := by rw [hv', hw']; exact h0
    have hden : v 0 * v 0 + v 1 * v 1 ≠ 0 := by
      intro hden
      obtain ⟨e0, e1⟩ := mul_self_add_mul_self_eq_zero.mp hden
      apply hv
      rw [← hv']
      ext i
      fin_cases i <;> simp [e0, e1]
    rw [← hv', ← hw']
    refine ⟨(v 0 * w 0 + v 1 * w 1) / (v 0 * v 0 + v 1 * v 1), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination (-(v 1)) * h0'
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      linear_combination (v 0) * h0'
  -- the derivative of the Jacobian along the fold
  have hN : fderiv ℝ (paramJac P) z₀ (1, 0) =
      lam * planeDet (fderiv ℝ (fderiv ℝ P) z₀ (1, 0) (1, 0)) (fderiv ℝ P z₀ (1, 0)) +
        planeDet (fderiv ℝ P z₀ (1, 0)) (fderiv ℝ (fderiv ℝ P) z₀ (0, 1) (1, 0)) := by
    have hJ := planeDetL.hasFDerivAt_of_bilinear (hGd (1, 0)) (hGd (0, 1))
    have hfun : (fun z => planeDetL (fderiv ℝ P z (1, 0)) (fderiv ℝ P z (0, 1))) =
        paramJac P := by
      funext z
      simp [paramJac]
    rw [hfun] at hJ
    have e : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (f g : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (w : ℝ × ℝ), (((ContinuousLinearMap.precompR (ℝ × ℝ) planeDetL) x) g +
          ((ContinuousLinearMap.precompL (ℝ × ℝ) planeDetL) f) y) w =
          planeDet x (g w) + planeDet (f w) y := fun x y f g w => by simp
    rw [hJ.fderiv, e, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
      hsymm (1, 0) (0, 1), hlam, planeDet_smul_right]
    ring
  obtain ⟨ε, hε, haux⟩ := planeDet_ne_zero_of_fold_aux hv h1 hN K
  -- strict differentiability and continuity near the point
  have hPs : HasStrictFDerivAt P (fderiv ℝ P z₀) z₀ := hP.hasStrictFDerivAt (by norm_num)
  have hGs : HasStrictFDerivAt (fun z => fderiv ℝ P z (1, 0))
      ((fderiv ℝ (fderiv ℝ P) z₀).flip (1, 0)) z₀ := by
    have := (hGc (1, 0)).hasStrictFDerivAt one_ne_zero
    rwa [(hGd (1, 0)).fderiv] at this
  have hcont : ∀ e : ℝ × ℝ, ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ P z e - fderiv ℝ P z₀ e‖ ≤ ε := fun e => by
    have := (hGc e).continuousAt.eventually (Metric.closedBall_mem_nhds _ hε)
    filter_upwards [this] with z hz
    simpa [dist_eq_norm] using hz
  have hev : ∀ᶠ q : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (z₀, z₀),
      ‖P q.1 - P q.2 - fderiv ℝ P z₀ (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖ ∧
      ‖fderiv ℝ P q.1 (1, 0) - fderiv ℝ P q.2 (1, 0) -
        (fderiv ℝ (fderiv ℝ P) z₀).flip (1, 0) (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖ ∧
      ‖fderiv ℝ P q.1 (1, 0) - fderiv ℝ P z₀ (1, 0)‖ ≤ ε ∧
      ‖fderiv ℝ P q.2 (1, 0) - fderiv ℝ P z₀ (1, 0)‖ ≤ ε ∧
      ‖fderiv ℝ P q.2 (0, 1) - fderiv ℝ P z₀ (0, 1)‖ ≤ ε := by
    filter_upwards [hPs.isLittleO.def hε, hGs.isLittleO.def hε,
      continuousAt_fst.eventually (hcont (1, 0)), continuousAt_snd.eventually (hcont (1, 0)),
      continuousAt_snd.eventually (hcont (0, 1))] with q q1 q2 q3 q4 q5
    exact ⟨q1, q2, q3, q4, q5⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ρ, hρ, ?_⟩
  intro σ σ' h a c hσ hσ' hh hhρ ha hc hPeq
  have hq : dist (((σ, 0), (σ', h)) : (ℝ × ℝ) × (ℝ × ℝ)) (z₀, z₀) < ρ := by
    rw [hz₀]
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_zero, abs_of_pos hh]
    simp [hσ, hσ', hhρ]
  obtain ⟨q1, q2, q3, q4, q5⟩ := hball hq
  simp only [Prod.mk_sub_mk, zero_sub] at q1 q2
  have hnorm : ‖((σ - σ', -h) : ℝ × ℝ)‖ = max |σ - σ'| h := by
    simp [Prod.norm_def, abs_of_pos hh]
  rw [hnorm] at q1 q2
  rw [clm_prod_apply (fderiv ℝ P (σ', h)) a c]
  refine haux _ _ _ (σ - σ') h a c hh ha hc ?_ ?_ q3 q4 ?_
  · rw [hPeq, sub_self, clm_prod_apply, hlam] at q1
    have e : (σ - σ' - lam * h) • fderiv ℝ P z₀ (1, 0) =
        -(0 - ((σ - σ') • fderiv ℝ P z₀ (1, 0) + -h • lam • fderiv ℝ P z₀ (1, 0))) := by
      module
    rw [e, norm_neg]
    exact q1
  · rw [ContinuousLinearMap.flip_apply, clm_prod_apply (fderiv ℝ (fderiv ℝ P) z₀) (σ - σ') (-h),
      add_apply, smul_apply, smul_apply] at q2
    have e : (σ - σ') • fderiv ℝ (fderiv ℝ P) z₀ (1, 0) (1, 0) -
        h • fderiv ℝ (fderiv ℝ P) z₀ (0, 1) (1, 0) =
        (σ - σ') • fderiv ℝ (fderiv ℝ P) z₀ (1, 0) (1, 0) +
        -h • fderiv ℝ (fderiv ℝ P) z₀ (0, 1) (1, 0) := by
      module
    rw [e]
    exact q2
  · rw [← hlam]
    exact q5

end Skein

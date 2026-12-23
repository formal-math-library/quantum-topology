/-
A positive chart of space around an embedded square.
-/
import Canon.Bridge.Proofs.Kirby.FlatArcs
import Canon.Other.Proofs.Lemmas.Analysis.CoordinateShear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A chart around an embedded square

An embedded square `b` in space is, after an affine change of its parameters that may turn the
second one round, the flat square `[-1, 1] × [-2, 2] × {0}` of a positive band chart of the whole
space.  A band chart can be thinned so that the cube of a band slide meets a given closed set
only if the flat square does.

## Main results

* `Kirby.exists_bandFrame`: the chart around a square.
* `Kirby.exists_thinChart`: the thinned chart.
-/

noncomputable section

open Set Filter Function Canon
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An increasing function that is the identity up to `0` and stays bounded above. -/
def softCap (s : ℝ) : ℝ := s / (1 + s * expNegInvGlue s)

/-- The denominator of the soft cap is at least one. -/
theorem one_le_softCap_denom (s : ℝ) : 1 ≤ 1 + s * expNegInvGlue s := by
  rcases le_or_gt s 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · linarith [mul_nonneg h.le (expNegInvGlue.nonneg s)]

/-- The soft cap is the identity on nonpositive numbers. -/
theorem softCap_of_nonpos {s : ℝ} (h : s ≤ 0) : softCap s = s := by
  simp [softCap, expNegInvGlue.zero_of_nonpos h]

/-- The soft cap is below `3`. -/
theorem softCap_lt (s : ℝ) : softCap s < 3 := by
  have hd := one_le_softCap_denom s
  rw [softCap, div_lt_iff₀ (by linarith)]
  rcases le_or_gt s 1 with h | h
  · linarith
  · have he : 1 / 3 < expNegInvGlue s := by
      rw [expNegInvGlue, if_neg (by linarith)]
      calc (1 : ℝ) / 3 < Real.exp (-1) := by
            rw [Real.exp_neg, one_div]
            exact inv_strictAnti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
        _ ≤ Real.exp (-s⁻¹) := Real.exp_le_exp.2 (neg_le_neg (inv_le_one_of_one_le₀ h.le))
    nlinarith [mul_lt_mul_of_pos_left he (show (0 : ℝ) < s by linarith)]

/-- The soft cap is smooth. -/
theorem contDiff_softCap : ContDiff ℝ ∞ softCap :=
  contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun s => (lt_of_lt_of_le one_pos (one_le_softCap_denom s)).ne'

/-- The soft cap increases with nonzero slope. -/
theorem deriv_softCap_pos (s : ℝ) : 0 < deriv softCap s := by
  have hd := one_le_softCap_denom s
  have he : HasDerivAt expNegInvGlue (deriv expNegInvGlue s) s :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
  have hq : HasDerivAt softCap
      ((1 * (1 + s * expNegInvGlue s)
          - s * (0 + (1 * expNegInvGlue s + s * deriv expNegInvGlue s))) /
        (1 + s * expNegInvGlue s) ^ 2) s :=
    (hasDerivAt_id s).fun_div ((hasDerivAt_const s 1).fun_add ((hasDerivAt_id s).fun_mul he))
      (by linarith)
  rw [hq.deriv]
  refine div_pos ?_ (by positivity)
  have key : s * s * deriv expNegInvGlue s < 1 := by
    rcases le_or_gt s 0 with h | h
    · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => by
        rw [expNegInvGlue.zero_of_nonpos h]; exact expNegInvGlue.nonneg r)]
      simp
    · have hev : expNegInvGlue =ᶠ[𝓝 s] fun r => Real.exp (-r⁻¹) := by
        filter_upwards [eventually_gt_nhds h] with r hr
        simp only [expNegInvGlue, if_neg (not_le.2 hr)]
      rw [hev.deriv_eq, ((((hasDerivAt_inv h.ne').fun_neg)).exp).deriv]
      have : Real.exp (-s⁻¹) < 1 := Real.exp_lt_one_iff.2 (by simp [h])
      field_simp
      simpa [one_div] using this
  nlinarith

/-- An increasing function that is the identity on `[-M, M]` and has all its values within `ε`
of that interval. -/
theorem exists_clampMap {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, 0 < deriv h x) ∧ (∀ x, |x| ≤ M → h x = x) ∧
      (∀ x, |h x| < M + ε) ∧ deriv h 0 = 1 := by
  set g : ℝ → ℝ := fun s => ε / 3 * softCap (3 / ε * s)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
      (contDiff_softCap.comp (contDiff_const.mul contDiff_id))
  have hg0 : ∀ s ≤ 0, g s = s := fun s hs => by
    have : 3 / ε * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    simp only [g, softCap_of_nonpos this]
    field_simp
  have hgb : ∀ s, g s < ε := fun s => by
    have := mul_lt_mul_of_pos_left (softCap_lt (3 / ε * s)) (show 0 < ε / 3 by positivity)
    simp only [g]
    linarith
  have hgd : ∀ s, HasDerivAt g (deriv softCap (3 / ε * s)) s := fun s => by
    have h1 : HasDerivAt (fun r => softCap (3 / ε * r))
        (deriv softCap (3 / ε * s) * (3 / ε * 1)) s :=
      ((contDiff_softCap.differentiable (by simp) _).hasDerivAt).comp (h := fun r => 3 / ε * r) s
        ((hasDerivAt_id' s).const_mul (3 / ε))
    have h2 := h1.const_mul (ε / 3)
    rwa [show ε / 3 * (deriv softCap (3 / ε * s) * (3 / ε * 1)) = deriv softCap (3 / ε * s) by
      field_simp] at h2
  have hgm : StrictMono g := strictMono_of_deriv_pos fun s => by
    rw [(hgd s).deriv]; exact deriv_softCap_pos _
  set h₁ : ℝ → ℝ := fun x => M + g (x - M)
  set h : ℝ → ℝ := fun x => -M - g (-M - h₁ x)
  have hh₁ : ContDiff ℝ ∞ h₁ := contDiff_const.add (hg.comp (contDiff_id.sub contDiff_const))
  have hh : ContDiff ℝ ∞ h := contDiff_const.sub (hg.comp (contDiff_const.sub hh₁))
  have hd₁ : ∀ x, HasDerivAt h₁ (deriv softCap (3 / ε * (x - M)) * 1) x := fun x =>
    HasDerivAt.const_add M
      (HasDerivAt.comp (h₂ := g) (h := fun x => x - M) x (hgd (x - M))
        ((hasDerivAt_id' x).sub_const M))
  have hd : ∀ x, HasDerivAt h (-(deriv softCap (3 / ε * (-M - h₁ x)) *
      -(deriv softCap (3 / ε * (x - M)) * 1))) x := fun x =>
    HasDerivAt.const_sub (-M)
      (HasDerivAt.comp (h₂ := g) (h := fun x => -M - h₁ x) x (hgd (-M - h₁ x))
        ((hd₁ x).const_sub (-M)))
  have hid : ∀ x, |x| ≤ M → h x = x := fun x hx => by
    obtain ⟨h0, h1⟩ := abs_le.1 hx
    have e : h₁ x = x := by simp only [h₁, hg0 _ (sub_nonpos.2 h1)]; ring
    simp only [h, e, hg0 _ (show -M - x ≤ 0 by linarith)]
    ring
  refine ⟨h, hh, fun x => ?_, hid, fun x => abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · rw [(hd x).deriv]
    simp only [mul_one, mul_neg, neg_neg]
    exact mul_pos (deriv_softCap_pos _) (deriv_softCap_pos _)
  · simp only [h]; linarith [hgb (-M - h₁ x)]
  · have e₁ : h₁ x < M + ε := by simp only [h₁]; linarith [hgb (x - M)]
    rcases le_or_gt (-M) (h₁ x) with h' | h'
    · simp only [h, hg0 _ (sub_nonpos.2 h')]; linarith
    · have := hgm (show (0 : ℝ) < -M - h₁ x by linarith)
      rw [hg0 0 le_rfl] at this
      simp only [h]
      linarith
  · rw [(hd 0).deriv]
    have hs : ∀ r ≤ (0 : ℝ), deriv softCap r = 1 := fun r hr => by
      have huniq : UniqueDiffWithinAt ℝ (Iic r) r := uniqueDiffWithinAt_Iic r
      rw [← (contDiff_softCap.differentiable (by simp) r).derivWithin huniq]
      refine ((hasDerivWithinAt_id r (Iic r)).congr (fun s hs => ?_) ?_).derivWithin huniq
      · exact softCap_of_nonpos (le_trans hs hr)
      · exact softCap_of_nonpos hr
    have h3 : (0 : ℝ) ≤ 3 / ε := by positivity
    have e : h₁ 0 = 0 := by simp only [h₁, hg0 _ (show (0 : ℝ) - M ≤ 0 by linarith)]; ring
    rw [e, hs _ (mul_nonpos_of_nonneg_of_nonpos h3 (by linarith)),
      hs _ (mul_nonpos_of_nonneg_of_nonpos h3 (by linarith))]
    norm_num

/-- The change of each coordinate by its own function. -/
def coordMap (f₀ f₁ f₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[f₀ (q 0), f₁ (q 1), f₂ (q 2)]

variable {f₀ f₁ f₂ : ℝ → ℝ}

/-- A change of coordinates by smooth functions is smooth. -/
theorem contDiff_coordMap (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (coordMap f₀ f₁ f₂) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [h₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
    h₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff,
    h₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]

/-- A change of coordinates by increasing functions is injective. -/
theorem injective_coordMap (h₀ : ∀ x, 0 < deriv f₀ x) (h₁ : ∀ x, 0 < deriv f₁ x)
    (h₂ : ∀ x, 0 < deriv f₂ x) : Injective (coordMap f₀ f₁ f₂) := fun p q e => by
  ext k
  fin_cases k
  · exact (strictMono_of_deriv_pos h₀).injective (congrArg (fun v : E3 => v 0) e)
  · exact (strictMono_of_deriv_pos h₁).injective (congrArg (fun v : E3 => v 1) e)
  · exact (strictMono_of_deriv_pos h₂).injective (congrArg (fun v : E3 => v 2) e)

/-- The differential of a change of coordinates. -/
theorem fderiv_coordMap_apply (h₀ : Differentiable ℝ f₀) (h₁ : Differentiable ℝ f₁)
    (h₂ : Differentiable ℝ f₂) (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (coordMap f₀ f₁ f₂) q v =
      !₂[deriv f₀ (q 0) * v 0, deriv f₁ (q 1) * v 1, deriv f₂ (q 2) * v 2] := by
  have hd : DifferentiableAt ℝ (coordMap f₀ f₁ f₂) q := by
    refine differentiableAt_euclidean.2 fun k => ?_
    fin_cases k <;> simp only [coordMap, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact (h₀ _).comp q (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
      | exact (h₁ _).comp q (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
      | exact (h₂ _).comp q (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  have hk : ∀ (k : Fin 3) (f : ℝ → ℝ), Differentiable ℝ f →
      (fun p => coordMap f₀ f₁ f₂ p k) = (fun p : E3 => f (p k)) →
      fderiv ℝ (coordMap f₀ f₁ f₂) q v k = deriv f (q k) * v k := fun k f hf e => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hd.hasFDerivAt)
    have h' : HasFDerivAt (fun p : E3 => f (p k))
        (deriv f (q k) • EuclideanSpace.proj (𝕜 := ℝ) k) q :=
      (hf _).hasDerivAt.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have := DFunLike.congr_fun (h.unique (e ▸ h')) v
    simpa using this
  ext k
  fin_cases k
  · simpa using hk 0 f₀ h₀ (by funext p; simp [coordMap])
  · simpa using hk 1 f₁ h₁ (by funext p; simp [coordMap])
  · simpa using hk 2 f₂ h₂ (by funext p; simp [coordMap])

/-- A change of coordinates by increasing functions is positive. -/
theorem det_coordMatrix_coordMap_pos (h₀ : ∀ x, 0 < deriv f₀ x) (h₁ : ∀ x, 0 < deriv f₁ x)
    (h₂ : ∀ x, 0 < deriv f₂ x) (d₀ : Differentiable ℝ f₀) (d₁ : Differentiable ℝ f₁)
    (d₂ : Differentiable ℝ f₂) (q : EuclideanSpace ℝ (Fin 3)) :
    0 < (coordMatrix (fderiv ℝ (coordMap f₀ f₁ f₂) q)).det := by
  rw [Matrix.det_fin_three]
  simp only [coordMatrix, Matrix.of_apply, fderiv_coordMap_apply d₀ d₁ d₂]
  simp only [PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceEq, if_true, if_false, mul_one, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos (mul_pos (h₀ _) (h₁ _)) (h₂ _)

/-- An open set around the flat square `[-1, 1] × [-2, 2] × {0}` contains a box around it. -/
theorem exists_squareBox {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (h : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → !₂[x, y, 0] ∈ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : EuclideanSpace ℝ (Fin 3),
      |q 0| ≤ 1 + η → |q 1| ≤ 2 + η → |q 2| ≤ η → q ∈ U := by
  set K : Set E3 := (fun p : ℝ × ℝ => !₂[p.1, p.2, 0]) '' (Icc (-1) 1 ×ˢ Icc (-2) 2)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU (by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact h x y (abs_le.2 hx) (abs_le.2 hy))
  refine ⟨δ / 3, by positivity, fun q h0 h1 h2 => hsub ?_⟩
  set x := max (-1) (min 1 (q 0))
  set y := max (-2) (min 2 (q 1))
  refine Metric.mem_cthickening_of_dist_le q !₂[x, y, 0] δ K ⟨(x, y), ⟨⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩, le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩ ?_
  have hclamp : ∀ {m z : ℝ}, 0 ≤ m → |z| ≤ m + δ / 3 → |z - max (-m) (min m z)| ≤ δ / 3 :=
    fun {m z} hm hz => by
      obtain ⟨a, b⟩ := abs_le.1 hz
      rw [abs_le]
      rcases le_total m z with h | h
      · simp [h, max_eq_right (show -m ≤ m by linarith)]; constructor <;> linarith
      rcases le_total z (-m) with h' | h'
      · simp [h, h']; constructor <;> linarith
      · simp [h, h']; positivity
  have e : q - !₂[x, y, 0] = (q 0 - x) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (q 1 - y) • EuclideanSpace.single 1 1 + q 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> simp
  rw [dist_eq_norm, e]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
  simp only [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs]
  linarith [hclamp zero_le_one h0, hclamp (zero_le_two (α := ℝ)) h1]

/-- The normal vector to two vectors. -/
def normalVector (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Two independent vectors have a nonzero normal. -/
theorem sum_sq_normalVector_pos {u v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    0 < normalVector u v 0 ^ 2 + normalVector u v 1 ^ 2 + normalVector u v 2 ^ 2 := by
  by_contra hc
  have h0 := sq_nonneg (normalVector u v 0)
  have h1 := sq_nonneg (normalVector u v 1)
  have h2 := sq_nonneg (normalVector u v 2)
  have e : ∀ k, normalVector u v k = 0 := fun k => by
    have : normalVector u v k ^ 2 = 0 := by fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [normalVector] at e0 e1 e2
  -- every coordinate of `u` kills the vectors
  have key : ∀ k : Fin 3, v k • u + (-(u k)) • v = 0 := fun k => by
    ext l
    fin_cases k <;> fin_cases l <;> simp <;> linarith
  have hu : u = 0 := by
    ext k
    simpa using (h _ _ (key k)).2
  simpa using h 1 0 (by simp [hu])

/-- **A chart around an embedded square.** A smooth map of the plane that embeds the unit square
is, in either direction of its second parameter, the flat square `[-1, 1] × [-2, 2] × {0}` of a
positive band chart. -/
theorem exists_bandFrame {b : ℝ × ℝ → E3} (hb : ContDiff ℝ ∞ b) (hi : InjOn b (Icc 0 1))
    (hd : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ b p)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ φ : E3 → E3, IsBandChart φ ∧ (∀ q, 0 < (coordMatrix (fderiv ℝ φ q)).det) ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ !₂[x, y, 0] = b ((x + 1) / 2, (2 + σ * y) / 4) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set ρ : E3 → ℝ × ℝ := fun q => ((q 0 + 1) / 2, (2 + σ * q 1) / 4)
  set u : E3 → E3 := fun q => fderiv ℝ b (ρ q) (1, 0)
  set w : E3 → E3 := fun q => σ • fderiv ℝ b (ρ q) (0, 1)
  set Ψ : E3 → E3 := fun q => b (ρ q) + q 2 • normalVector (u q) (w q)
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hρ : ContDiff ℝ ∞ ρ := (((hp 0).add contDiff_const).div_const _).prodMk
    ((contDiff_const.add (contDiff_const.mul (hp 1))).div_const _)
  have hus : ContDiff ℝ ∞ u :=
    ((hb.fderiv_right (by norm_num)).comp hρ).clm_apply contDiff_const
  have hws : ContDiff ℝ ∞ w :=
    (((hb.fderiv_right (by norm_num)).comp hρ).clm_apply contDiff_const).const_smul σ
  have hns : ContDiff ℝ ∞ fun q => normalVector (u q) (w q) := by
    have hu : ∀ k, ContDiff ℝ ∞ fun q => u q k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hus
    have hw : ∀ k, ContDiff ℝ ∞ fun q => w q k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hws
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    exacts [((hu 1).mul (hw 2)).sub ((hu 2).mul (hw 1)),
      ((hu 2).mul (hw 0)).sub ((hu 0).mul (hw 2)), ((hu 0).mul (hw 1)).sub ((hu 1).mul (hw 0))]
  have hΨ : ContDiff ℝ ∞ Ψ := (hb.comp hρ).add ((hp 2).smul hns)
  set K : Set E3 := (fun p : ℝ × ℝ => !₂[p.1, p.2, 0]) '' (Icc (-1) 1 ×ˢ Icc (-2) 2)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKρ : ∀ q ∈ K, ρ q ∈ Icc (0 : ℝ × ℝ) 1 ∧ q 2 = 0 := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨x0, x1⟩, y0, y1⟩, rfl⟩
    refine ⟨?_, by simp⟩
    simp only [ρ, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  -- positive on the square
  have hdet : ∀ q ∈ K, 0 < (coordMatrix (fderiv ℝ Ψ q)).det := by
    intro q hq
    obtain ⟨hρq, hq2⟩ := hKρ q hq
    set Lρ : E3 →L[ℝ] ℝ × ℝ := ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
      ((σ / 4) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
    have hLρ : HasFDerivAt ρ Lρ q := by
      have e : ρ = fun x => Lρ x + ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
        funext x
        ext <;> simp [ρ, Lρ] <;> ring
      rw [e]
      exact Lρ.hasFDerivAt.add_const _
    have hL : HasFDerivAt Ψ ((fderiv ℝ b (ρ q)).comp Lρ +
        (q 2 • fderiv ℝ (fun x => normalVector (u x) (w x)) q +
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (normalVector (u q) (w q)))) q :=
      ((hb.differentiable (by simp) _).hasFDerivAt.comp q hLρ).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul
          (hns.differentiable (by simp) q).hasFDerivAt)
    have c0 : fderiv ℝ Ψ q (EuclideanSpace.single 0 1) = (1 / 2 : ℝ) • u q := by
      rw [hL.fderiv]
      simp [hq2, u, Lρ, ← map_smul]
    have c1 : fderiv ℝ Ψ q (EuclideanSpace.single 1 1) = (1 / 4 : ℝ) • w q := by
      rw [hL.fderiv]
      simp [hq2, w, Lρ, ← map_smul]
      congr 1
      ext <;> simp
      ring
    have c2 : fderiv ℝ Ψ q (EuclideanSpace.single 2 1) = normalVector (u q) (w q) := by
      rw [hL.fderiv]
      simp [hq2, Lρ, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    have hind : ∀ a c : ℝ, a • u q + c • w q = 0 → a = 0 ∧ c = 0 := fun a c e => by
      simp only [u, w, smul_smul, ← map_smul, ← map_add] at e
      have := hd _ hρq (e.trans (map_zero _).symm)
      simp at this
      exact ⟨this.1, this.2.resolve_right (by rcases hσ with rfl | rfl <;> norm_num)⟩
    have hpos := sum_sq_normalVector_pos hind
    rw [Matrix.det_fin_three]
    simp only [coordMatrix, Matrix.of_apply, c0, c1, c2, PiLp.smul_apply, smul_eq_mul]
    simp [normalVector] at hpos ⊢
    nlinarith
  -- injective and positive near the square
  have hinjK : InjOn Ψ K := fun p hp q hq e => by
    obtain ⟨hp1, hp2⟩ := hKρ p hp
    obtain ⟨hq1, hq2⟩ := hKρ q hq
    simp only [Ψ, hp2, hq2, zero_smul, add_zero] at e
    have e' := hi hp1 hq1 e
    simp only [ρ, Prod.mk.injEq] at e'
    ext k
    fin_cases k
    · simp only [Fin.zero_eta]; linarith [e'.1]
    · simp only [Fin.mk_one]
      have := e'.2
      rcases hσ with rfl | rfl <;> linarith
    · simp [hp2, hq2]
  obtain ⟨U, hU, hKU, hUi⟩ := hinjK.exists_isOpen_superset hK
    (fun q _ => hΨ.continuous.continuousAt) fun q hq => by
    have hinj := injective_of_det_coordMatrix_ne_zero (hdet q hq).ne'
    let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ Ψ q).toLinearMap hinj).toContinuousLinearEquiv
    have h : HasStrictFDerivAt Ψ (A : E3 →L[ℝ] E3) q :=
      (hΨ.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    exact ⟨_, (h.toOpenPartialHomeomorph Ψ).open_source.mem_nhds
      h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph Ψ).injOn⟩
  have hV : IsOpen {q | 0 < (coordMatrix (fderiv ℝ Ψ q)).det} := by
    refine isOpen_lt continuous_const (Continuous.matrix_det (continuous_matrix fun i k => ?_))
    simp only [coordMatrix, Matrix.of_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hΨ.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨η, hη, hbox⟩ := exists_squareBox (hU.inter hV) fun x y hx hy =>
    have hm : (!₂[x, y, 0] : E3) ∈ K := ⟨(x, y), ⟨abs_le.1 hx, abs_le.1 hy⟩, rfl⟩
    ⟨hKU hm, hdet _ hm⟩
  -- squash space into the box
  obtain ⟨g₀, s₀, p₀, i₀, r₀, -⟩ := exists_clampMap zero_le_one hη
  obtain ⟨g₁, s₁, p₁, i₁, r₁, -⟩ := exists_clampMap (zero_le_two (α := ℝ)) hη
  obtain ⟨g₂, s₂, p₂, i₂, r₂, -⟩ := exists_clampMap le_rfl hη
  set S := coordMap g₀ g₁ g₂
  have hS : ∀ q, S q ∈ U ∩ {q | 0 < (coordMatrix (fderiv ℝ Ψ q)).det} := fun q =>
    hbox _ (by simpa [S, coordMap] using (r₀ _).le) (by simpa [S, coordMap] using (r₁ _).le)
      (by simpa [S, coordMap] using (r₂ (q 2)).le)
  have hpos : ∀ q, 0 < (coordMatrix (fderiv ℝ (Ψ ∘ S) q)).det := fun q => by
    rw [fderiv_comp q (hΨ.differentiable (by simp) _)
      ((contDiff_coordMap s₀ s₁ s₂).differentiable (by simp) _), det_coordMatrix_comp]
    exact mul_pos (hS q).2 (det_coordMatrix_coordMap_pos p₀ p₁ p₂ (s₀.differentiable (by simp))
      (s₁.differentiable (by simp)) (s₂.differentiable (by simp)) q)
  refine ⟨Ψ ∘ S, ⟨hΨ.comp (contDiff_coordMap s₀ s₁ s₂),
    fun p q e => injective_coordMap p₀ p₁ p₂ (hUi (hS p).1 (hS q).1 e),
    fun q => injective_of_det_coordMatrix_ne_zero (hpos q).ne'⟩, hpos, fun x y hx hy => ?_⟩
  have e : S !₂[x, y, 0] = !₂[x, y, 0] := by
    ext k
    fin_cases k <;> simp [S, coordMap, i₀ x hx, i₁ y hy, i₂ 0 (by simp)]
  simp [comp_apply, e, Ψ, ρ]

/-- **Thinning a band chart.** A closed set that misses the flat square `[-1, 1] × [-2, 2] × {0}`
of a positive band chart misses the whole cube and a thin box of a positive band chart that has
the same square and the same vertical vectors on it. -/
theorem exists_thinChart {φ : E3 → E3} (hφ : IsBandChart φ)
    (hpos : ∀ q, 0 < (coordMatrix (fderiv ℝ φ q)).det) {C : Set E3} (hC : IsClosed C)
    (havoid : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → φ !₂[x, y, 0] ∉ C) :
    ∃ (ψ : E3 → E3) (η : ℝ), 0 < η ∧ IsBandChart ψ ∧
      (∀ q, 0 < (coordMatrix (fderiv ℝ ψ q)).det) ∧
      (∀ x y : ℝ, |x| ≤ 1 → ψ !₂[x, y, 0] = φ !₂[x, y, 0]) ∧
      (∀ x y : ℝ, |x| ≤ 1 → ∃ r : ℝ, 0 < r ∧ fderiv ℝ ψ !₂[x, y, 0] (EuclideanSpace.single 2 1) =
        r • fderiv ℝ φ !₂[x, y, 0] (EuclideanSpace.single 2 1)) ∧
      Disjoint C (ψ '' thinBandBox η) ∧ Disjoint C (ψ '' bandCube) := by
  obtain ⟨η, hη, hbox⟩ := exists_squareBox (hC.preimage hφ.smooth.continuous).isOpen_compl havoid
  obtain ⟨g₀, s₀, p₀, i₀, r₀, -⟩ := exists_clampMap zero_le_one hη
  obtain ⟨g₂, s₂, p₂, i₂, r₂, d₂⟩ := exists_clampMap le_rfl hη
  set S := coordMap g₀ id g₂
  have sS : ContDiff ℝ ∞ S := contDiff_coordMap s₀ contDiff_id s₂
  have p₁ : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  have e : ∀ x y : ℝ, |x| ≤ 1 → S !₂[x, y, 0] = !₂[x, y, 0] := fun x y hx => by
    ext k
    fin_cases k <;> simp [S, coordMap, i₀ x hx, i₂ 0 (by simp)]
  have hpos' : ∀ q, 0 < (coordMatrix (fderiv ℝ (φ ∘ S) q)).det := fun q => by
    rw [fderiv_comp q (hφ.smooth.differentiable (by simp) _) (sS.differentiable (by simp) _),
      det_coordMatrix_comp]
    exact mul_pos (hpos _) (det_coordMatrix_coordMap_pos p₀ p₁ p₂ (s₀.differentiable (by simp))
      differentiable_id (s₂.differentiable (by simp)) q)
  have hmiss : ∀ q : E3, |q 1| ≤ 2 + η → φ (S q) ∉ C := fun q h1 =>
    hbox _ (by simpa [S, coordMap] using (r₀ _).le) (by simpa [S, coordMap] using h1)
      (by simpa [S, coordMap] using (r₂ (q 2)).le)
  refine ⟨φ ∘ S, η, hη, ⟨hφ.smooth.comp sS, hφ.injective.comp (injective_coordMap p₀ p₁ p₂),
    fun q => injective_of_det_coordMatrix_ne_zero (hpos' q).ne'⟩, hpos',
    fun x y hx => congrArg φ (e x y hx), fun x y hx => ⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · rw [fderiv_comp _ (hφ.smooth.differentiable (by simp) _) (sS.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, e x y hx, one_smul, fderiv_coordMap_apply
        (s₀.differentiable (by simp)) differentiable_id (s₂.differentiable (by simp))]
    congr 1
    ext k
    fin_cases k <;> simp [d₂]
  · refine disjoint_left.2 ?_
    rintro _ hxC ⟨q, hq, rfl⟩
    exact hmiss q hq.2.1 hxC
  · refine disjoint_left.2 ?_
    rintro _ hxC ⟨q, hq, rfl⟩
    exact hmiss q ((hq 1).trans (by linarith)) hxC

end Kirby

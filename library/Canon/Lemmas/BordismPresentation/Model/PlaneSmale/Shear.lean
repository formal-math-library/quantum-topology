/-
Two shears of the plane between the identity and a map commuting with horizontal translations.
-/
import Canon.Lemmas.BordismPresentation.Model.InverseFamily
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extensions of scattering maps

A diffeomorphism `S` of the plane commuting with horizontal translations, the identity off a
horizontal strip, is `x + iy ↦ (x + a y) + i h y` with `h` an increasing diffeomorphism of the
line. It agrees far to the right with a composite of two shears which is the identity far to the
left: the first moves `y` to `h y` as `x` passes a cut-off of unit length, the second adds the
shift `a` along a cut-off so long that its slope stays below the reciprocal of the largest shift.

## Main results

* `BordismPresentation.PlaneSmale.exists_scatteringExtension`: the extension, smooth in a
  parameter, with its inverse.
-/

open Complex Function Set
open scoped ContDiff

noncomputable section

namespace BordismPresentation.PlaneSmale

/-- A shear `z ↦ z + u z • e` with bounded height, along whose lines `t + u (z + t • e)` has
positive slope, is smoothly invertible in families. -/
theorem exists_shearInverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {e : P} {u : ℝ → P → ℝ}
    (hu : ContDiff ℝ ∞ fun p : ℝ × P => u p.1 p.2) {B : ℝ} (hB : ∀ s z, |u s z| ≤ B)
    (hd : ∀ s z, -1 < lineDeriv ℝ (u s) z e) :
    ∃ ψ : ℝ → P → P, ContDiff ℝ ∞ (fun p : ℝ × P => ψ p.1 p.2) ∧
      (∀ s z, ψ s (z + u s z • e) = z) ∧ ∀ s z, ψ s z + u s (ψ s z) • e = z := by
  have hus : ∀ s, ContDiff ℝ ∞ (u s) := fun s =>
    hu.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have hline : ∀ s z (t : ℝ), HasDerivAt (fun t : ℝ => t + u s (z + t • e))
      (1 + fderiv ℝ (u s) (z + t • e) e) t := by
    intro s z t
    have hl : HasDerivAt (fun t : ℝ => z + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add z
    exact (hasDerivAt_id t).add
      (((hus s).differentiable (by simp) (z + t • e)).hasFDerivAt.comp_hasDerivAt t hl)
  have hpos : ∀ s z, 0 < 1 + fderiv ℝ (u s) z e := fun s z => by
    have h := hd s z
    rw [((hus s).differentiable (by simp) z).lineDeriv_eq_fderiv] at h
    linarith
  refine exists_smoothInverseFamily (φ := fun s z => z + u s z • e)
    (contDiff_snd.add (hu.smul contDiff_const)) (fun s => ⟨fun z z' h => ?_, fun w => ?_⟩) ?_
  · -- two points with one image lie on one line, which is moved strictly monotonically
    have hz : z' = z + (u s z - u s z') • e := by
      rw [sub_smul, add_sub, eq_sub_iff_add_eq]
      exact h.symm
    have hm := strictMono_of_hasDerivAt_pos (hline s z) fun t => hpos s _
    have h0 : u s z - u s z' = 0 := hm.injective <| by simp [← hz]
    rw [hz, h0, zero_smul, add_zero]
  · have hc : Continuous fun t : ℝ => t + u s (w + t • e) :=
      continuous_iff_continuousAt.2 fun t => (hline s w t).continuousAt
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s w)
    obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ (fun t : ℝ => t + u s (w + t • e)) '' Icc (-B) B :=
      intermediate_value_Icc (by linarith) hc.continuousOn
        ⟨by linarith [(abs_le.1 (hB s (w + (-B) • e))).2],
          by linarith [(abs_le.1 (hB s (w + B • e))).1]⟩
    refine ⟨w + t • e, ?_⟩
    change w + t • e + u s (w + t • e) • e = w
    rw [add_assoc, ← add_smul]
    exact (congrArg (fun r : ℝ => w + r • e) ht).trans (by simp)
  · intro s z
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hf : HasFDerivAt (fun z => z + u s z • e)
        (ContinuousLinearMap.id ℝ P + (fderiv ℝ (u s) z).smulRight e) z :=
      (hasFDerivAt_id z).add
        (((hus s).differentiable (by simp) z).hasFDerivAt.smul_const e)
    rw [hf.fderiv] at hv
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply] at hv
    have hv' : v = -(fderiv ℝ (u s) z v • e) := eq_neg_of_add_eq_zero_left hv
    have hc : fderiv ℝ (u s) z v * (1 + fderiv ℝ (u s) z e) = 0 := by
      have h := congrArg (fderiv ℝ (u s) z) hv'
      rw [map_neg, map_smul, smul_eq_mul] at h
      linarith
    rw [hv', (mul_eq_zero.1 hc).resolve_right (hpos s z).ne', zero_smul, neg_zero]

/-- A differentiable function with a differentiable left inverse which fixes the points far out
has positive derivative. -/
theorem deriv_pos_of_leftInverse {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hgf : LeftInverse g f) {R : ℝ} (hR : ∀ v, R ≤ |v| → f v = v) (y : ℝ) : 0 < deriv f y := by
  have hmono : StrictMono f := by
    refine (hf.continuous.strictMono_of_inj hgf.injective).resolve_right fun ha => ?_
    have h1 := ha (show |R| < |R| + 1 by linarith)
    rw [hR |R| (by rw [abs_abs]; exact le_abs_self R),
      hR (|R| + 1) (by
        rw [abs_of_nonneg (by positivity)]
        linarith [le_abs_self R])] at h1
    linarith
  refine lt_of_le_of_ne hmono.monotone.deriv_nonneg fun e0 => ?_
  have e := ((hg (f y)).hasDerivAt.comp y (hf y).hasDerivAt).congr_of_eventuallyEq
    (.of_forall fun v => (hgf v).symm)
  rw [← e0, mul_zero] at e
  exact zero_ne_one (e.unique (hasDerivAt_id y))

/-- **A map commuting with horizontal translations extends across the plane from the identity.**
For a smooth family `S` of diffeomorphisms commuting with real translations, the identity off a
horizontal strip and off a compact set of parameters, there is a smooth family of diffeomorphisms
which is the identity left of `N` and equal to `S` far to the right. -/
theorem exists_scatteringExtension {S Si : ℝ → ℂ → ℂ}
    (hS : ContDiff ℝ ∞ fun p : ℝ × ℂ => S p.1 p.2)
    (hSi : ContDiff ℝ ∞ fun p : ℝ × ℂ => Si p.1 p.2)
    (hinv : ∀ s z, Si s (S s z) = z ∧ S s (Si s z) = z)
    (htrans : ∀ (s t : ℝ) z, S s (z + t) = S s z + t) {R : ℝ}
    (hfix : ∀ s z, R ≤ |z.im| → S s z = z) {P : Set ℝ} (hP : IsCompact P)
    (hout : ∀ s, s ∉ P → ∀ z, S s z = z) (N : ℝ) :
    ∃ (C Ci : ℝ → ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ (fun p : ℝ × ℂ => C p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Ci p.1 p.2) ∧
      (∀ s z, Ci s (C s z) = z ∧ C s (Ci s z) = z) ∧
      (∀ s (z : ℂ), z.re ≤ N → C s z = z) ∧ (∀ s z, R ≤ |z.im| → C s z = z) ∧
      (∀ s, (∀ z, S s z = z) → ∀ z, C s z = z) ∧
      ∀ s (z : ℂ), M ≤ z.re → C s z = S s z ∧ N ≤ (S s z).re := by
  have hl : ∀ s z, Si s (S s z) = z := fun s z => (hinv s z).1
  have hr : ∀ s z, S s (Si s z) = z := fun s z => (hinv s z).2
  have htr : ∀ s z (t : ℝ), S s (z + t) = S s z + t := fun s z t => htrans s t z
  have hifix : ∀ {s z}, S s z = z → Si s z = z := fun {s z} h => by
    conv_lhs => rw [← h, hl]
  have htri : ∀ s z (t : ℝ), Si s (z + t) = Si s z + t := fun s z t => by
    conv_lhs => rw [← hr s z, ← htr, hl]
  have hdec : ∀ z : ℂ, z = (z.im : ℂ) * I + (z.re : ℂ) := fun z => by
    rw [add_comm, re_add_im]
  have hSy : ContDiff ℝ ∞ fun p : ℝ × ℝ => S p.1 (p.2 * I) :=
    hS.comp (contDiff_fst.prodMk ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  have hSiy : ContDiff ℝ ∞ fun p : ℝ × ℝ => Si p.1 (p.2 * I) :=
    hSi.comp (contDiff_fst.prodMk ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  set h : ℝ → ℝ → ℝ := fun s y => (S s (y * I)).im with h_def
  set b : ℝ → ℝ → ℝ := fun s y => (Si s (y * I)).re with b_def
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2 := imCLM.contDiff.comp hSy
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 p.2 := reCLM.contDiff.comp hSiy
  -- `S` sends the point at height `y` on the axis to `(-b (h y), h y)`
  have haxis : ∀ (s y : ℝ), S s (y * I) = (h s y : ℂ) * I + ((-b s (h s y) : ℝ) : ℂ) ∧
      (Si s (h s y * I)).im = y := fun s y => by
    have e := hl s (y * I)
    conv_lhs at e => rw [hdec (S s (y * I)), htri]
    have e₁ := congrArg Complex.re e
    have e₂ := congrArg Complex.im e
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_self, add_zero] at e₁ e₂
    refine ⟨(hdec _).trans ?_, by simpa [h_def] using e₂⟩
    rw [h_def, b_def]
    simp only
    congr 2
    linarith
  -- the height map increases
  have hslope : ∀ s y, 0 < deriv (h s) y := fun s y =>
    deriv_pos_of_leftInverse (R := R)
      ((hh.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp))
      (g := fun v : ℝ => (Si s (v * I)).im)
      ((imCLM.contDiff.comp (hSiy.comp
        ((contDiff_const (c := s)).prodMk contDiff_id))).differentiable (by simp))
      (fun v => (haxis s v).2)
      (fun v hv => by simp [h_def, hfix s ((v : ℂ) * I) (by simpa using hv)]) y
  -- all displacements are bounded
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ s z, ‖S s z - z‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hP.prod (isCompact_Icc (a := -|R|) (b := |R|))).exists_bound_of_continuousOn
      (hSy.sub ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun s z => ?_⟩
    by_cases hz : s ∈ P ∧ |z.im| ≤ |R|
    · have e : S s z - z = S s (z.im * I) - z.im * I := by
        conv_lhs => rw [hdec z, htr]
        ring
      rw [e]
      exact (hB (s, z.im) ⟨hz.1, abs_le.1 hz.2⟩).trans (le_max_left _ _)
    · have e : S s z = z := by
        rcases not_and_or.1 hz with hs | hz
        · exact hout s hs z
        · exact hfix s z ((le_abs_self R).trans (not_le.1 hz).le)
      simp [e]
  have hBi : ∀ s z, ‖Si s z - z‖ ≤ B := fun s z => by
    have := hB s (Si s z)
    rwa [hr, norm_sub_rev] at this
  -- the two cut-offs
  set σ := Real.smoothTransition with σ_def
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hK : ∀ x, |deriv σ x| ≤ 2 := fun x => abs_le.2
    ⟨by linarith [Real.deriv_smoothTransition_nonneg x], Real.deriv_smoothTransition_le_two x⟩
  set L := 2 * B + 1 with L_def
  have hL : 0 < L := by positivity
  set β : ℝ → ℝ := fun x => σ (x - N) with β_def
  set α : ℝ → ℝ := fun x => σ ((x - N) / L) with α_def
  have hβs : ContDiff ℝ ∞ β := hσ.comp (contDiff_id.sub contDiff_const)
  have hαs : ContDiff ℝ ∞ α := hσ.comp ((contDiff_id.sub contDiff_const).div_const L)
  -- the vertical shear
  obtain ⟨ψ₁, hψ₁, hψ₁l, hψ₁r⟩ := exists_shearInverse (e := I) (B := B)
    (u := fun s z => β z.re * (h s z.im - z.im))
    ((hβs.comp (reCLM.contDiff.comp contDiff_snd)).mul
      ((hh.comp (contDiff_fst.prodMk (imCLM.contDiff.comp contDiff_snd))).sub
        (imCLM.contDiff.comp contDiff_snd)))
    (fun s z => by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ β z.re from Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
      exact le_trans (by simpa [h_def] using abs_im_le_norm (S s (z.im * I) - z.im * I)) (hB s _))
    (fun s z => by
      have hd : HasDerivAt (h s) (deriv (h s) z.im) (z.im + 0) := by
        rw [add_zero]
        exact ((hh.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable
          (by simp) _).hasDerivAt
      have e : HasLineDerivAt ℝ (fun z : ℂ => β z.re * (h s z.im - z.im))
          (β z.re * (deriv (h s) z.im - 1)) z I := by
        have hi := (hasDerivAt_id (0 : ℝ)).const_add z.im
        have := ((hd.comp 0 hi).sub hi).const_mul (β z.re)
        simpa [HasLineDerivAt, Function.comp_def] using this
      rw [e.lineDeriv]
      have h0 : 0 ≤ β z.re := Real.smoothTransition.nonneg _
      have h1 : β z.re ≤ 1 := Real.smoothTransition.le_one _
      rcases h0.eq_or_lt with hz | hz
      · simp [← hz]
      · nlinarith [mul_pos hz (hslope s z.im)])
  -- the horizontal shear
  obtain ⟨ψ₂, hψ₂, hψ₂l, hψ₂r⟩ := exists_shearInverse (e := (1 : ℂ)) (B := B)
    (u := fun s z => -(α z.re * b s z.im))
    ((hαs.comp (reCLM.contDiff.comp contDiff_snd)).mul
      (hb.comp (contDiff_fst.prodMk (imCLM.contDiff.comp contDiff_snd)))).neg
    (fun s z => by
      rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ α z.re from Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
      exact le_trans (by simpa [b_def] using abs_re_le_norm (Si s (z.im * I) - z.im * I))
        (hBi s _))
    (fun s z => by
      have hg := (hasDerivAt_id (0 : ℝ)).const_add z.re |>.sub_const N |>.div_const L
      have hσd := (hσ.differentiable (by simp) ((z.re + 0 - N) / L)).hasDerivAt
      have e : HasLineDerivAt ℝ (fun z : ℂ => -(α z.re * b s z.im))
          (-(deriv σ ((z.re - N) / L) * (1 / L) * b s z.im)) z 1 := by
        have := ((hσd.comp (0 : ℝ) hg).mul_const (b s z.im)).fun_neg
        simpa [HasLineDerivAt, Function.comp_def, α_def] using this
      rw [e.lineDeriv]
      have hbb : |b s z.im| ≤ B :=
        le_trans (by simpa [b_def] using abs_re_le_norm (Si s (z.im * I) - z.im * I)) (hBi s _)
      have : |deriv σ ((z.re - N) / L) * (1 / L) * b s z.im| < 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hL), mul_comm _ (1 / L), mul_assoc,
          one_div_mul_eq_div, div_lt_one hL]
        exact (mul_le_mul (hK _) hbb (abs_nonneg _) zero_le_two).trans_lt (by rw [L_def]; linarith)
      linarith [(abs_lt.1 this).2])
  set F₁ : ℝ → ℂ → ℂ := fun s z => z + (β z.re * (h s z.im - z.im)) • I with F₁_def
  set F₂ : ℝ → ℂ → ℂ := fun s z => z + (-(α z.re * b s z.im)) • (1 : ℂ) with F₂_def
  refine ⟨fun s z => F₂ s (F₁ s z), fun s z => ψ₁ s (ψ₂ s z), max (N + L) (N + 1) + B, ?_,
    hψ₁.comp (contDiff_fst.prodMk hψ₂), fun s z => ⟨?_, ?_⟩, fun s z hz => ?_,
    fun s z hz => ?_, fun s hs z => ?_, fun s z hz => ?_⟩
  · have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℂ => F₁ p.1 p.2 :=
      contDiff_snd.add (((hβs.comp (reCLM.contDiff.comp contDiff_snd)).mul
        ((hh.comp (contDiff_fst.prodMk (imCLM.contDiff.comp contDiff_snd))).sub
          (imCLM.contDiff.comp contDiff_snd))).smul contDiff_const)
    have h₂ : ContDiff ℝ ∞ fun p : ℝ × ℂ => F₂ p.1 p.2 :=
      contDiff_snd.add (((hαs.comp (reCLM.contDiff.comp contDiff_snd)).mul
        (hb.comp (contDiff_fst.prodMk (imCLM.contDiff.comp contDiff_snd)))).neg.smul
          contDiff_const)
    exact h₂.comp (contDiff_fst.prodMk h₁)
  · exact (congrArg (ψ₁ s) (hψ₂l s (F₁ s z))).trans (hψ₁l s z)
  · exact (congrArg (F₂ s) (hψ₁r s (ψ₂ s z))).trans (hψ₂r s z)
  · have hβ0 : β z.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hα0 : α z.re = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
    simp [F₁_def, F₂_def, hβ0, hα0]
  · have hh0 : h s z.im = z.im := by simp [h_def, hfix s (z.im * I) (by simpa using hz)]
    have hb0 : b s z.im = 0 := by simp [b_def, hifix (hfix s (z.im * I) (by simpa using hz))]
    simp [F₁_def, F₂_def, hh0, hb0]
  · have hh0 : h s z.im = z.im := by simp [h_def, hs]
    have hb0 : b s z.im = 0 := by simp [b_def, hifix (hs (z.im * I))]
    simp [F₁_def, F₂_def, hh0, hb0]
  · have hM₁ : N + L + B ≤ z.re := le_trans (by gcongr; exact le_max_left _ _) hz
    have hM₂ : N + 1 + B ≤ z.re := le_trans (by gcongr; exact le_max_right _ _) hz
    have hβ1 : β z.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hα1 : α z.re = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hL).2 (by linarith))
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [hdec z, htr, (haxis s z.im).1]
      apply Complex.ext <;> simp [F₁_def, F₂_def, hβ1, hα1]
      ring
    · linarith [(abs_le.1 ((abs_re_le_norm _).trans (hB s z))).1, sub_re (S s z) z]

end BordismPresentation.PlaneSmale

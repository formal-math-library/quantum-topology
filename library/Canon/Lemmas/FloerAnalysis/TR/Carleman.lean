/-
An L² Carleman inequality for the Cauchy–Riemann operator in the plane.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# A Carleman inequality

For a real vector space `V` with an endomorphism `j` of square `-1` and a `j`-invariant
positive semidefinite form `B`, a compactly supported map `v` of the plane into `V` and a real
weight `φ` satisfy `2 λ ∫ Δφ e^{2λφ} B(v, v) ≤ ∫ e^{2λφ} B(Lv, Lv)`, with `L = ∂_s + j ∂_t`.
-/

open MeasureTheory
open scoped ContDiff

namespace FloerAnalysis

/-- The integral over the plane of a directional derivative of a compactly supported `C¹`
function vanishes. -/
theorem integral_fderiv_apply_eq_zero {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (v : ℂ) : ∫ z : ℂ, fderiv ℝ h z v = 0 := by
  have hcont : Continuous fun z => fderiv ℝ h z v :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable fun z => fderiv ℝ h z v :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := h) (v := v) (by simp) (by simpa using hint)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => (hh.differentiable one_ne_zero) z)
  simpa using this

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The completed square behind the Carleman inequality: `B(T, T) ≥ 4 B(A, A')` for
`T = A + A'`, written out for the two halves of the conjugated operator. -/
theorem carleman_pointwise (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ a b, B a b = B b a)
    (hpos : ∀ a, 0 ≤ B a a) (j : V →L[ℝ] V) (hjB : ∀ a b, B (j a) (j b) = B a b)
    (hj : ∀ a, j (j a) = -a) (g X Y : V) (a b : ℝ) :
    4 * B X (j Y) - 4 * a * B g X - 4 * b * B g Y ≤
      B (X + j Y - a • g - b • j g) (X + j Y - a • g - b • j g) := by
  have horth : B (j g) g = 0 := by
    have h := hjB (j g) g
    rw [hj, map_neg, neg_apply, hsymm g] at h
    linarith
  have h1 := hpos ((X - b • j g) - (j Y - a • g))
  have h2 : X + j Y - a • g - b • j g = (X - b • j g) + (j Y - a • g) := by abel
  rw [h2]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul] at h1 ⊢
  have e1 := hjB g Y
  have e2 := hsymm (j Y) X
  have e3 := hsymm g (j g)
  have e4 := hsymm X g
  have e5 := hsymm (j Y) g
  have e6 := hsymm (j Y) (j g)
  have e7 := hsymm X (j g)
  simp only [e1, e2, e3, e4, e5, e6, e7, horth] at h1 ⊢
  linarith

/-- The Carleman inequality for `∂_s + j ∂_t` with weight `e^{2λφ}`. -/
theorem carleman_estimate (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ a b, B a b = B b a)
    (hpos : ∀ a, 0 ≤ B a a) (j : V →L[ℝ] V) (hjB : ∀ a b, B (j a) (j b) = B a b)
    (hj : ∀ a, j (j a) = -a) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {v : ℂ → V}
    (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) (lam : ℝ) :
    2 * lam * ∫ z : ℂ, (fderiv ℝ (fun w => fderiv ℝ φ w 1) z 1 +
        fderiv ℝ (fun w => fderiv ℝ φ w Complex.I) z Complex.I) *
        (Real.exp (2 * lam * φ z) * B (v z) (v z)) ≤
      ∫ z : ℂ, Real.exp (2 * lam * φ z) * B (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I))
        (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I)) := by
  set e : ℂ → ℝ := fun z => Real.exp (lam * φ z) with he
  set g : ℂ → V := fun z => e z • v z with hg
  set p : ℂ → ℝ := fun z => fderiv ℝ φ z 1 with hp
  set r : ℂ → ℝ := fun z => fderiv ℝ φ z Complex.I with hr
  set X : ℂ → V := fun z => fderiv ℝ g z 1 with hX
  set Y : ℂ → V := fun z => fderiv ℝ g z Complex.I with hY
  have hge : ContDiff ℝ 2 g := ((contDiff_const.mul hφ).exp).smul hv
  have hgc : HasCompactSupport g := hc.smul_left
  have hp1 : ContDiff ℝ 1 p := (hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hr1 : ContDiff ℝ 1 r := (hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hX1 : ContDiff ℝ 1 X := (hge.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hY1 : ContDiff ℝ 1 Y := (hge.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hg1 : ContDiff ℝ 1 g := hge.of_le one_le_two
  set qs : ℂ → ℝ := fun z => 2 * B (g z) (j (Y z)) - 2 * lam * (p z * B (g z) (g z)) with hqs
  set qt : ℂ → ℝ := fun z => 2 * B (g z) (j (X z)) + 2 * lam * (r z * B (g z) (g z)) with hqt
  have hgg : ContDiff ℝ 1 fun z => B (g z) (g z) :=
    (B.contDiff.comp hg1).clm_apply hg1
  have hqs1 : ContDiff ℝ 1 qs :=
    (contDiff_const.mul ((B.contDiff.comp hg1).clm_apply (j.contDiff.comp hY1))).sub
      (contDiff_const.mul (hp1.mul hgg))
  have hqt1 : ContDiff ℝ 1 qt :=
    (contDiff_const.mul ((B.contDiff.comp hg1).clm_apply (j.contDiff.comp hX1))).add
      (contDiff_const.mul (hr1.mul hgg))
  have hzero : ∀ z, z ∉ tsupport g → g z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hqsc : HasCompactSupport qs := HasCompactSupport.intro hgc fun z hz => by
    simp [hqs, hzero z hz]
  have hqtc : HasCompactSupport qt := HasCompactSupport.intro hgc fun z hz => by
    simp [hqt, hzero z hz]
  -- the second derivatives commute
  have hsym : ∀ z, fderiv ℝ X z Complex.I = fderiv ℝ Y z 1 := fun z => by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
      ((hge.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) z
    rw [hX, hY, fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using
      ContDiffAt.isSymmSndFDerivAt (hge.contDiffAt (x := z)) (by simp) Complex.I (1 : ℂ)
  have hq : ∀ (z u : ℂ) (F : ℂ → V), ContDiff ℝ 1 F →
      fderiv ℝ (fun w => B (g w) (F w)) z u =
        B (fderiv ℝ g z u) (F z) + B (g z) (fderiv ℝ F z u) := fun z u F hF => by
    have h1 : HasFDerivAt (fun w => B (g w)) (B.comp (fderiv ℝ g z)) z :=
      B.hasFDerivAt.comp z ((hg1.differentiable one_ne_zero) z).hasFDerivAt
    rw [(h1.clm_apply ((hF.differentiable one_ne_zero) z).hasFDerivAt).fderiv]
    simp [add_comm]
  have hT : ∀ z, X z + j (Y z) - (lam * p z) • g z - (lam * r z) • j (g z) =
      e z • (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I)) := fun z => by
    have hee : HasFDerivAt e (e z • (lam • fderiv ℝ φ z)) z := by
      simpa [he] using (((hφ.differentiable two_ne_zero) z).hasFDerivAt.const_mul lam).exp
    have hgd : ∀ u, fderiv ℝ g z u =
        e z • fderiv ℝ v z u + (e z * (lam * fderiv ℝ φ z u)) • v z := fun u => by
      rw [hg, (hee.fun_smul ((hv.differentiable two_ne_zero) z).hasFDerivAt).fderiv]
      simp [mul_smul]
    rw [show X z = _ from hgd 1, show Y z = _ from hgd Complex.I]
    simp only [hp, hr, hg, map_add, map_smul]
    module
  have hee2 : ∀ z, e z * e z = Real.exp (2 * lam * φ z) := fun z => by
    simp only [he, ← Real.exp_add]
    ring_nf
  -- the pointwise inequality, with two exact derivatives
  have hpt : ∀ z, fderiv ℝ qs z 1 - fderiv ℝ qt z Complex.I +
      2 * lam * ((fderiv ℝ p z 1 + fderiv ℝ r z Complex.I) *
        (Real.exp (2 * lam * φ z) * B (v z) (v z))) ≤
      Real.exp (2 * lam * φ z) * B (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I))
        (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I)) := fun z => by
    have key := carleman_pointwise B hsymm hpos j hjB hj (g z) (X z) (Y z)
      (lam * p z) (lam * r z)
    rw [hT] at key
    simp only [map_smul, smul_apply, smul_eq_mul] at key
    have hgz : B (g z) (g z) = Real.exp (2 * lam * φ z) * B (v z) (v z) := by
      simp only [hg, map_smul, smul_apply, smul_eq_mul, ← hee2 z]
      ring
    have dY : DifferentiableAt ℝ (fun w => B (g w) (j (Y w))) z :=
      (((B.contDiff.comp hg1).clm_apply (j.contDiff.comp hY1)).differentiable one_ne_zero) z
    have dX : DifferentiableAt ℝ (fun w => B (g w) (j (X w))) z :=
      (((B.contDiff.comp hg1).clm_apply (j.contDiff.comp hX1)).differentiable one_ne_zero) z
    have dp := (hp1.differentiable one_ne_zero) z
    have dr := (hr1.differentiable one_ne_zero) z
    have dg := (hgg.differentiable one_ne_zero) z
    have dqs : fderiv ℝ qs z 1 = 2 * fderiv ℝ (fun w => B (g w) (j (Y w))) z 1 -
        2 * lam * (p z * fderiv ℝ (fun w => B (g w) (g w)) z 1 +
          B (g z) (g z) * fderiv ℝ p z 1) := by
      rw [hqs, ((dY.hasFDerivAt.const_mul 2).fun_sub
        ((dp.hasFDerivAt.fun_mul dg.hasFDerivAt).const_mul (2 * lam))).fderiv]
      simp [mul_add]
    have dqt : fderiv ℝ qt z Complex.I = 2 * fderiv ℝ (fun w => B (g w) (j (X w))) z Complex.I +
        2 * lam * (r z * fderiv ℝ (fun w => B (g w) (g w)) z Complex.I +
          B (g z) (g z) * fderiv ℝ r z Complex.I) := by
      rw [hqt, ((dX.hasFDerivAt.const_mul 2).fun_add
        ((dr.hasFDerivAt.fun_mul dg.hasFDerivAt).const_mul (2 * lam))).fderiv]
      simp [mul_add]
    have hjd : ∀ (F : ℂ → V) (u : ℂ), DifferentiableAt ℝ F z →
        fderiv ℝ (fun w => j (F w)) z u = j (fderiv ℝ F z u) := fun F u hF => by
      have h : HasFDerivAt (fun w => j (F w)) (j.comp (fderiv ℝ F z)) z :=
        j.hasFDerivAt.comp z hF.hasFDerivAt
      rw [h.fderiv]
      rfl
    rw [hq z 1 (fun w => j (Y w)) (j.contDiff.comp hY1), hq z 1 g hg1,
      hjd Y 1 ((hY1.differentiable one_ne_zero) z)] at dqs
    rw [hq z Complex.I (fun w => j (X w)) (j.contDiff.comp hX1), hq z Complex.I g hg1,
      hjd X Complex.I ((hX1.differentiable one_ne_zero) z)] at dqt
    rw [hsym z] at dqt
    have hswap : B (Y z) (j (X z)) = -B (X z) (j (Y z)) := by
      rw [← hjB (Y z), hj, map_neg, hsymm]
    simp only [show fderiv ℝ g z 1 = X z from rfl] at dqs
    simp only [show fderiv ℝ g z Complex.I = Y z from rfl, hswap] at dqt
    rw [hsymm (g z) (X z)] at key
    rw [hsymm (g z) (Y z)] at key
    rw [hsymm (g z) (X z)] at dqs
    rw [hsymm (g z) (Y z)] at dqt
    rw [dqs, dqt, ← hgz, ← hee2 z]
    linarith
  have hIs : Integrable fun z => fderiv ℝ qs z 1 :=
    ((hqs1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport
      (hqsc.fderiv_apply ℝ 1)
  have hIt : Integrable fun z => fderiv ℝ qt z Complex.I :=
    ((hqt1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport
      (hqtc.fderiv_apply ℝ Complex.I)
  have hexp : Continuous fun z => Real.exp (2 * lam * φ z) :=
    Real.continuous_exp.comp (continuous_const.mul hφ.continuous)
  have hvv : Continuous fun z => B (v z) (v z) :=
    (B.continuous.comp hv.continuous).clm_apply hv.continuous
  have hIl : Integrable fun z => 2 * lam * ((fderiv ℝ p z 1 + fderiv ℝ r z Complex.I) *
      (Real.exp (2 * lam * φ z) * B (v z) (v z))) := by
    refine (continuous_const.mul (Continuous.mul (Continuous.add ?_ ?_)
      (hexp.mul hvv))).integrable_of_hasCompactSupport ?_
    · exact (hp1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact (hr1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact HasCompactSupport.intro hc fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport hz]
  have hdv : ∀ u, Continuous fun z => fderiv ℝ v z u := fun u =>
    (hv.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hD : Continuous fun z => fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I) :=
    (hdv 1).add (j.continuous.comp (hdv Complex.I))
  have hIr : Integrable fun z => Real.exp (2 * lam * φ z) *
      B (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I))
        (fderiv ℝ v z 1 + j (fderiv ℝ v z Complex.I)) := by
    refine (hexp.mul ((B.continuous.comp hD).clm_apply hD)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun z hz => ?_)
    simp [fderiv_of_notMem_tsupport ℝ hz]
  have hIst : Integrable fun z => fderiv ℝ qs z 1 - fderiv ℝ qt z Complex.I := hIs.sub hIt
  calc 2 * lam * ∫ z : ℂ, (fderiv ℝ p z 1 + fderiv ℝ r z Complex.I) *
        (Real.exp (2 * lam * φ z) * B (v z) (v z))
      = ∫ z : ℂ, (fderiv ℝ qs z 1 - fderiv ℝ qt z Complex.I + 2 * lam *
          ((fderiv ℝ p z 1 + fderiv ℝ r z Complex.I) *
            (Real.exp (2 * lam * φ z) * B (v z) (v z)))) := by
        rw [integral_add hIst hIl, integral_sub hIs hIt,
          integral_fderiv_apply_eq_zero hqs1 hqsc, integral_fderiv_apply_eq_zero hqt1 hqtc,
          integral_const_mul]
        simp
    _ ≤ _ := integral_mono (hIst.add hIl) hIr hpt

end FloerAnalysis

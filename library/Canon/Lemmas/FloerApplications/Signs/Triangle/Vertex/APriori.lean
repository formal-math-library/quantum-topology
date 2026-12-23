/-
Small zeros near an approximate one are near it in norm.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedKernel
import Canon.Lemmas.FloerApplications.Signs.Triangle.GluedSlice
import Canon.Lemmas.FloerAnalysis.GLUA.LinearisationClose
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# A priori bound of a small zero

Where the linearisation at an approximate zero, completed by a functional, has a bounded inverse,
an increment with small values that gives a zero is small in the norm, as the Taylor remainder is
absorbed: its norm is at most twice the bound times the defect or the value of the functional.  So
along the segment to that zero the completed linearisations are bijective.  With an evaluation at
a point as the functional only the supremum of the increment enters.

## Main results

* `FarFloer.Signs.norm_le_two_mul_of_zero`: the bound.
* `FarFloer.Signs.exists_bijective_segment_of_inverse`: bijectivity along the segment.
-/

open scoped Topology ENNReal
open Set Metric Filter MeasureTheory FloerAnalysis
open FloerAnalysis.Punctured

noncomputable section

namespace FarFloer.Signs

section Quasilinear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V) {ξ ζ : W} (F : W →L[ℝ] K)
  {C A M L m : ℝ} (hC : c.bound ≤ C) (hA : ‖J.dt ξ‖ ≤ A)
  (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hξ : c.InBall J ξ)
  (hζ : c.InBall J (ξ + ζ)) (e : W ≃L[ℝ] Lp V p μ × K) (he : ∀ w, e w = (c.deriv J hξ w, F w))
  (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W)‖ ≤ M)

include hC hA hL hξ hζ e he hM

/-- A zero with values at most `m` from an approximate one is within `2 M` times the defect or
the value of the functional. -/
theorem norm_le_two_mul_of_zero (hm : 0 ≤ m)
    (hsmall : 2 * M * C * (2 + A) * L * (1 + L) * m ≤ 1) (hz : c.op J (ξ + ζ) = 0)
    (hv : ∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) :
    ‖ζ‖ ≤ 2 * M * max ‖c.op J ξ‖ ‖F ζ‖ := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hS₀ := J.supConst_nonneg
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  refine (GLUB.norm_le_of_absorption (N := fun w => (c.op J (ξ + w), F w - F ζ))
    (δ := C * (m * ((2 + A) * L * (1 + L)))) hM (by simp [hz]) ?_ ?_).trans_eq ?_
  · rw [he]
    simp only [add_zero, map_zero, zero_sub, sub_self, Prod.mk_sub_mk, sub_neg_eq_add, zero_add,
      Prod.norm_mk, norm_zero]
    refine max_le ((c.norm_op_add_sub_deriv_le J hm hξ hζ hv).trans ?_) (by positivity)
    gcongr ?_ * _
    calc c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖))
        ≤ C * (m * L + m * (L * A + L)) := by gcongr
      _ = C * (m * ((2 + A) * L * 1)) := by ring
      _ ≤ C * (m * ((2 + A) * L * (1 + L))) := by
        gcongr
        linarith
  · linear_combination hsmall / 2
  · simp [Prod.norm_mk, norm_neg]

/-- The completed linearisation is bijective at sections near in norm. -/
theorem bijective_deriv_add [CompleteSpace W]
    (hsmall : M * C * (3 + A) * L * (1 + L) * ‖ζ‖ < 1) :
    Function.Bijective fun w => (c.deriv J hζ w, F w) := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hS₀ := J.supConst_nonneg
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hdiff : ∀ w, ‖c.deriv J hξ w - c.deriv J hζ w‖ ≤
      C * (3 + A) * L * (1 + L) * ‖ζ‖ * ‖w‖ := fun w => by
    refine (GLUA.norm_deriv_sub_deriv_le (c := c) (c' := c) (J := J) hξ hζ le_rfl (A := univ)
      (Eventually.of_forall fun _ _ => ⟨rfl, rfl, rfl⟩) (mul_nonneg hS₀ (norm_nonneg ζ)) ?_
      (e := J.dt ζ) ?_ w ?_).trans ?_
    · filter_upwards [(J.val.map_add ξ ζ) ▸ Lp.coeFn_add (J.val ξ) (J.val ζ),
        J.ae_norm_val_le ζ] with x hx hb _
      rw [hx, Pi.add_apply, sub_add_cancel_left, norm_neg]
      exact hb
    · filter_upwards [(J.dt.map_add ξ ζ) ▸ Lp.coeFn_add (J.dt ξ) (J.dt ζ)] with x hx _
      rw [hx, Pi.add_apply, sub_add_cancel_left, norm_neg]
    · filter_upwards [Lp.coeFn_sub (c.deriv J hξ w) (c.deriv J hζ w)] with x hx
      rw [indicator_of_mem (mem_univ x), hx, Pi.sub_apply]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      calc c.bound * (J.supConst * ‖ζ‖ * ‖J.dt‖ + J.supConst * ‖ζ‖ * J.supConst * ‖J.dt ξ‖ +
              J.supConst * ‖ζ‖ * ‖J.val‖ + J.supConst * ‖J.dt ζ‖)
          ≤ C * (L * ‖ζ‖ * L + L * ‖ζ‖ * L * A + L * ‖ζ‖ * L + L * (L * ‖ζ‖)) := by
            gcongr
            exact (J.dt.le_opNorm ζ).trans (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg ζ))
        _ = C * ((3 + A) * L * L * ‖ζ‖) := by ring
        _ ≤ C * ((3 + A) * L * (1 + L) * ‖ζ‖) := by
          gcongr
          linarith
        _ = _ := by ring
  refine bijective_of_norm_symm_lt e hM (g := (c.deriv J hζ).prod F) (fun w => ?_)
    (D := C * (3 + A) * L * (1 + L) * ‖ζ‖) (by linarith)
  rw [he, ContinuousLinearMap.prod_apply, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _)]
  exact hdiff w

omit hζ in
/-- The completed linearisations are bijective along the segment to a zero with values at most
`m`, when the defect and the value of the functional are at most `t` and both are small. -/
theorem bijective_deriv_smul_of_zero [CompleteSpace W] (hm : 0 ≤ m) {t : ℝ}
    (hsmall : 2 * M * C * (2 + A) * L * (1 + L) * m ≤ 1)
    (hsmall' : M * C * (3 + A) * L * (1 + L) * (2 * M * t) < 1) (hζ : c.InBall J (ξ + ζ))
    (hz : c.op J (ξ + ζ) = 0) (hv : ∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) (ht : ‖c.op J ξ‖ ≤ t)
    (ht' : ‖F ζ‖ ≤ t) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h : c.InBall J (ξ + τ • ζ)) :
    Function.Bijective fun w => (c.deriv J h w, F w) := by
  refine bijective_deriv_add J c F hC hA hL hξ h e he hM (lt_of_le_of_lt ?_ hsmall')
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hL₀ : 0 ≤ L := J.supConst_nonneg.trans hL.2.2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans
    ((norm_le_two_mul_of_zero J c F hC hA hL hξ hζ e he hM hm hsmall hz hv).trans
      (mul_le_mul_of_nonneg_left (max_le ht ht') (by positivity)))

end Quasilinear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A size that makes both conditions of smallness hold, with `t` a fixed multiple of it. -/
theorem exists_pos_small {k₁ k₂ r : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hr : 0 < r) :
    ∃ m > 0, m ≤ r ∧ k₁ * m ≤ 1 ∧ k₂ * m < 1 := by
  refine ⟨min r (1 / (k₁ + k₂ + 1)), lt_min hr (by positivity), min_le_left _ _, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hk₁).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hk₂).trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith

/-- Within half the spare radius of a section the derivative of the equation is the
linearisation. -/
theorem exists_fderiv_eq_deriv_add (hp : 2 < p) (hp' : p ≠ ⊤)
    {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0))} {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0))}
    {ρ R r₀ : ℝ} (hab : IsPuncturedCoeff {(0 : ℝ)} univ ρ R a b)
    {J : GLUB.Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
      (PuncturedSections d isSpaced_zero p)} (hJ : IsStoredJets J)
    {c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)}
    (hcρ : c.radius < ρ) (ha : ∀ x v, c.a x v = a x (0, v))
    (hb : ∀ x v, c.b x v = scaledZero {(0 : ℝ)} b x (0, v)) (hr₀ : 0 < r₀)
    {g η : PuncturedSections d isSpaced_zero p} (hg : ∀ q, ‖rep g q‖ + r₀ ≤ c.radius)
    (hη : ∀ q, ‖rep η q‖ ≤ r₀ / 2) :
    ∃ h : c.InBall J (g + η),
      fderiv ℝ (fun ζ => puncturedMap a b (0, ζ)) (g + η) = c.deriv J h := by
  have hb' : ∀ q, ‖rep (g + η) q‖ ≤ c.radius - r₀ / 2 := fun q => by
    rw [map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith [hg q, hη q])
  have hin : c.InBall J (g + η) := by
    filter_upwards [hJ (g + η), rep_ae_eq (g + η)] with q hq hq'
    rw [mem_closedBall_zero_iff, hq.1, hq']
    linarith [hb' q]
  exact ⟨hin, (hasStrictFDerivAt_slice hp hp' rfl hab hJ ha hb hcρ (by linarith) hb'
    hin).hasFDerivAt.fderiv⟩

/-- The segment to a small zero, for given jets and constants small enough. -/
theorem bijective_fderiv_segment_of_small (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : GLUB.Jets (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)
      (PuncturedSections d isSpaced_zero p)}
    (hJ : ∀ ξ : PuncturedSections d isSpaced_zero p, ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
      J.val ξ x = rep ξ x ∧
      J.ds ξ x = ((ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.1 ∧
      J.dt ξ x = ((ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) x).2.2)
    (hst : IsStoredJets J) {M C A L r₀ m : ℝ}
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hr₀ : 0 < r₀) (hm : 0 ≤ m)
    (hmr : m ≤ r₀ / 2) (hm₁ : 2 * M * C * (2 + A * (1 + L)) * L * (1 + L) * m ≤ 1)
    (hm₂ : M * C * (3 + A * (1 + L)) * L * (1 + L) * (2 * M * (1 + A)) * m < 1)
    {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0))} {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0))}
    {ρ R : ℝ} (hab : IsPuncturedCoeff {(0 : ℝ)} univ ρ R a b)
    {c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)} (hcC : c.bound ≤ C)
    (hcρ : c.radius < ρ) (hca : ∀ x v, c.a x v = a x (0, v))
    (hcb : ∀ x v, c.b x v = scaledZero {(0 : ℝ)} b x (0, v))
    {g : PuncturedSections d isSpaced_zero p} {q₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    {E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ}
    (hgA : ‖g‖ ≤ A) (hℓA : ‖ℓ‖ ≤ A) (hgr : ∀ q, ‖rep g q‖ + r₀ ≤ c.radius)
    (hE : ∀ w, E w = (fderiv ℝ (fun η => puncturedMap a b (0, η)) g w, ℓ (rep w q₀)))
    (hEn : ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
      PuncturedSections d isSpaced_zero p)‖ ≤ M)
    (hg : ‖puncturedMap (p := p) (hC := isSpaced_zero) a b (0, g)‖ ≤ m)
    {z : PuncturedSections d isSpaced_zero p}
    (hz : puncturedMap (p := p) (hC := isSpaced_zero) a b (0, g + z) = 0)
    (hzm : ∀ q, ‖rep z q‖ ≤ m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Function.Bijective fun w : PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (fun η => puncturedMap a b (0, η)) (g + τ • z) w, ℓ (rep w q₀)) := by
  have := completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨F, hF⟩ := exists_pointForm (hC := isSpaced_zero) hp hp' q₀ ℓ
  have hrad : ∀ η : PuncturedSections d isSpaced_zero p, (∀ q, ‖rep η q‖ ≤ r₀ / 2) →
      ∃ h : c.InBall J (g + η),
        fderiv ℝ (fun ζ => puncturedMap a b (0, ζ)) (g + η) = c.deriv J h := fun η hη =>
    exists_fderiv_eq_deriv_add hp hp' hab hst hcρ hca hcb hr₀ hgr hη
  obtain ⟨hin, hd⟩ : ∃ h : c.InBall J g,
      fderiv ℝ (fun ζ => puncturedMap a b (0, ζ)) g = c.deriv J h := by
    simpa using hrad 0 fun q => by simp [(half_pos hr₀).le]
  obtain ⟨hinz, -⟩ := hrad z fun q => (hzm q).trans hmr
  obtain ⟨hinτ, hdτ⟩ := hrad (τ • z) fun q => by
    rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans ((hzm q).trans hmr)
  have he : ∀ w, E w = (c.deriv J hin w, F w) := fun w => by rw [hE, hd, hF]
  have hA₀ : 0 ≤ A := (norm_nonneg g).trans hgA
  have hL₀ : 0 ≤ L := J.supConst_nonneg.trans hL.2.2
  have hA' : ‖J.dt g‖ ≤ A * (1 + L) := (J.dt.le_opNorm g).trans <| by
    rw [mul_comm A]
    exact mul_le_mul (hL.1.trans (by linarith)) hgA (norm_nonneg _) (by positivity)
  have hv : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ‖J.val z q‖ ≤ m := by
    filter_upwards [hJ z] with q hq
    rw [hq.1]
    exact hzm q
  have hdef : ‖c.op J g‖ ≤ (1 + A) * m := by
    rw [op_eq_puncturedMap hJ hca hcb hin]
    exact hg.trans (le_mul_of_one_le_left hm (le_add_of_nonneg_right hA₀))
  have hform : ‖F z‖ ≤ (1 + A) * m := by
    rw [hF]
    exact (ℓ.le_opNorm _).trans (mul_le_mul (hℓA.trans (le_add_of_nonneg_left zero_le_one))
      (hzm q₀) (norm_nonneg _) (by positivity))
  have hb := bijective_deriv_smul_of_zero J c F hcC hA' hL hin E he hEn hm hm₁ (t := (1 + A) * m)
    (lt_of_eq_of_lt (by ring) hm₂) hinz ((op_eq_puncturedMap hJ hca hcb hinz).trans hz) hv hdef
    hform hτ hinτ
  convert hb using 2 with w
  rw [hdτ, hF]

/-- **Bijectivity along the segment to a small zero.**  There is a size `m`, depending on the
bounds alone, such that from an approximate zero with defect at most `m`, where the linearisation
completed by a form at a point has an inverse bounded by `M`, the linearisation stays completed
along the segment to every zero uniformly within `m` of it. -/
theorem exists_bijective_segment_of_inverse (hp : 2 < p) (hp' : p ≠ ⊤) (M C A : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ m > 0, m < r₀ ∧ ∀ {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0))}
      {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0))} {ρ R : ℝ}
      (_hab : IsPuncturedCoeff {(0 : ℝ)} univ ρ R a b)
      (c : GLUB.Coefficients (puncturedMeasure ({0} : Finset ℝ)) p (Fin d → ℂ)),
      c.bound ≤ C → c.radius < ρ → (∀ x v, c.a x v = a x (0, v)) →
      (∀ x v, c.b x v = scaledZero {(0 : ℝ)} b x (0, v)) →
      ∀ (g : PuncturedSections d isSpaced_zero p) (q₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
        (E : PuncturedSections d isSpaced_zero p ≃L[ℝ]
          Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ),
      ‖g‖ ≤ A → ‖ℓ‖ ≤ A → (∀ q, ‖rep g q‖ + r₀ ≤ c.radius) →
      (∀ w, E w = (fderiv ℝ (fun η => puncturedMap a b (0, η)) g w, ℓ (rep w q₀))) →
      ‖(E.symm : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) × ℝ →L[ℝ]
        PuncturedSections d isSpaced_zero p)‖ ≤ M →
      ‖puncturedMap (p := p) (hC := isSpaced_zero) a b (0, g)‖ ≤ m →
      ∀ z : PuncturedSections d isSpaced_zero p,
        puncturedMap (p := p) (hC := isSpaced_zero) a b (0, g + z) = 0 →
        (∀ q, ‖rep z q‖ ≤ m) → ∀ τ ∈ Icc (0 : ℝ) 1, Function.Bijective
          fun w : PuncturedSections d isSpaced_zero p =>
            (fderiv ℝ (fun η => puncturedMap a b (0, η)) (g + τ • z) w, ℓ (rep w q₀)) := by
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := isSpaced_zero) hp hp'
  have hst : IsStoredJets J := fun η => by
    filter_upwards [hJ η, rep_ae_eq η] with q h₁ h₂
    exact ⟨h₁.1.trans h₂.symm, h₁.2⟩
  set L : ℝ := ‖J.dt‖ + ‖J.val‖ + J.supConst with hLd
  have hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L := by
    have := J.supConst_nonneg
    refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg J.dt, norm_nonneg J.val]
  have hL₀ : 0 ≤ L := J.supConst_nonneg.trans hL.2.2
  obtain ⟨m, hm, hmr, hm₁, hm₂⟩ := exists_pos_small
    (k₁ := 2 * |M| * |C| * (2 + |A| * (1 + L)) * L * (1 + L))
    (k₂ := |M| * |C| * (3 + |A| * (1 + L)) * L * (1 + L) * (2 * |M| * (1 + |A|))) (by positivity)
    (by positivity) (half_pos hr₀)
  exact ⟨m, hm, by linarith, fun {a b ρ R} hab c hcC hcρ hca hcb g q₀ ℓ E hgA hℓA hgr hE hEn hg z
    hz hzm τ hτ => bijective_fderiv_segment_of_small hp hp' hJ hst hL hr₀ hm.le hmr hm₁ hm₂ hab
      (hcC.trans (le_abs_self C)) hcρ hca hcb (hgA.trans (le_abs_self A))
      (hℓA.trans (le_abs_self A)) hgr hE (hEn.trans (le_abs_self M)) hg hz hzm hτ⟩

end FarFloer.Signs

end

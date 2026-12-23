/-
Zeros of equations with a band term whose values converge uniformly converge in the norm.
-/
import Canon.Lemmas.FloerAnalysis.TR.CloseInW
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCompactChange
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandPiece

/-!
# Zeros of equations with a band term converge

Let equations on the strip without punctures with a band term agree outside a core and converge on
it, and let their parameters converge.  At a zero of the limit where the derivative in the section
has finite-dimensional kernel and closed range, zeros of these equations whose values converge
uniformly converge in the norm: the derivative at the limit sends their differences to terms that
are small with the sup norm and the change of the coefficients, and so bounds them with that norm.

## Main results

* `FloerAnalysis.Punctured.norm_puncturedMap_sub_le`: equations that agree outside a set of finite
  measure differ by their difference on it.
* `FloerAnalysis.Punctured.norm_puncturedMap_shift_le`: the change in the parameter.
* `FloerAnalysis.Punctured.exists_norm_fderiv_heightMap_sub_le`: the derivative at the limit on
  the difference of two zeros.
* `FloerAnalysis.Punctured.tendsto_section_of_heightMap_eq_zero`: zeros converge in the norm.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C}

section Change

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {ρ R R' r : ℝ} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}

/-- Two equations whose coefficients agree outside a set of finite measure and are close on it
differ little. -/
theorem norm_puncturedMap_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPuncturedCoeff C U ρ R a b)
    (hn : IsPuncturedCoeff C U ρ R' a' b') {K : Set (ℝ × ℝ)} (hK : MeasurableSet K)
    (hμ : puncturedMeasure C K ≠ ⊤)
    (hagree : ∀ x ∈ puncturedStrip C, x ∉ K → ∀ q ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      a' x q = a x q ∧ b' x q = b x q)
    {c : P} (hc : c ∈ U) (hr : r < ρ) {ε : ℝ} (hε : 0 ≤ ε) {ξ : PuncturedSections d hC p}
    (hξ : ∀ x, ‖rep ξ x‖ ≤ r)
    (hclose : ∀ x ∈ K ∩ openStrip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖a' x (c, v) - a x (c, v)‖ ≤ ε ∧ ‖b' x (c, v) - b x (c, v)‖ ≤ ε) :
    ‖puncturedMap a' b' (c, ξ) - puncturedMap a b (c, ξ)‖ ≤
      ε * ‖timeDeriv ξ‖ + ε * ‖indicatorConstLp p hK hμ (1 : ℝ)‖ := by
  set χ := indicatorConstLp p hK hμ (1 : ℝ)
  have hz : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ := ⟨hc, r, hr, hξ⟩
  refine (norm_le_of_ae_norm_le_combination _ (timeDeriv ξ) χ χ hε hε le_rfl ?_).trans_eq
    (by ring)
  filter_upwards [Lp.coeFn_sub (puncturedMap a' b' (c, ξ)) (puncturedMap a b (c, ξ)),
    puncturedMap_ae hp hp' hn hz, puncturedMap_ae hp hp' h hz, rep_ae_eq ξ, coeFn_timeDeriv ξ,
    indicatorConstLp_coeFn (p := p) (hs := hK) (hμs := hμ) (c := (1 : ℝ)),
    ae_mem_interior C] with x hsub hfn hf hrep hΛ hχ hxi
  have hx : x ∈ openStrip := interior_strip_eq_openStrip ▸ hxi
  rw [hsub, Pi.sub_apply, hfn, hf, zero_mul, add_zero, hΛ]
  set j : TR.Jet d := (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x
  have hj : j.1 ∈ closedBall (0 : Fin d → ℂ) r :=
    mem_closedBall_zero_iff.2 ((congrArg norm hrep).trans_le (hξ x))
  by_cases hxK : x ∈ K
  · obtain ⟨c₀, c₁⟩ := hclose x ⟨hxK, hx⟩ j.1 hj
    have hχ1 : ‖χ x‖ = 1 := by
      rw [hχ, indicator_of_mem hxK]
      simp
    rw [hχ1, mul_one]
    calc ‖TR.jetExpr a' (scaledZero C b') x (c, j) - TR.jetExpr a (scaledZero C b) x (c, j)‖
        = ‖(a' x (c, j.1) - a x (c, j.1)) j.2.2 +
            scale C x • (b' x (c, j.1) - b x (c, j.1))‖ := by
          simp only [TR.jetExpr, scaledZero, sub_apply, smul_sub]
          congr 1
          abel
      _ ≤ ε * ‖j.2.2‖ + ε := by
          refine (norm_add_le _ _).trans (add_le_add
            (ContinuousLinearMap.le_of_opNorm_le _ c₀ _) ?_)
          rw [norm_smul, Real.norm_of_nonneg (scale_spec C x).1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) (scale_spec C x).2.1).trans c₁
  · obtain ⟨ea, eb⟩ := hagree x (openStrip_subset_puncturedStrip hx) hxK (c, j.1)
      ⟨hc, closedBall_subset_ball hr hj⟩
    simp only [TR.jetExpr, scaledZero, ea, eb, sub_self, norm_zero]
    exact add_nonneg (mul_nonneg hε (norm_nonneg _)) (mul_nonneg hε (norm_nonneg _))

end Change

variable {U : Set ℝ} {ρ R r c : ℝ} {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ} {w : ℝ → ℝ}

/-- The change of the equation between two parameters. -/
theorem norm_puncturedMap_shift_le (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hc : c ∈ U) {t : ℝ} (ht : c + t ∈ U) (hr : r < ρ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x ∈ puncturedStrip C, ∀ j : TR.Jet d, ‖j.1‖ ≤ r →
      ‖coreChange C a b c t x j‖ ≤ B * |t| * (‖j‖ + (core C R).indicator (fun _ => 1) x))
    {ξ : PuncturedSections d hC p} (hξ : ∀ x, ‖rep ξ x‖ ≤ r) :
    ‖puncturedMap a b (c + t, ξ) - puncturedMap a b (c, ξ)‖ ≤ B * |t| * ‖ξ‖ +
      B * |t| * ‖indicatorConstLp p (isCompact_core C R).measurableSet
        (measure_core_lt_top C R).ne (1 : ℝ)‖ := by
  set χ := indicatorConstLp p (isCompact_core C R).measurableSet
    (measure_core_lt_top C R).ne (1 : ℝ)
  refine (norm_le_of_ae_norm_le_combination _ (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) χ χ
    (mul_nonneg hB (abs_nonneg t)) (mul_nonneg hB (abs_nonneg t)) le_rfl ?_).trans_eq (by
      rw [zero_mul, add_zero]
      rfl)
  filter_upwards [Lp.coeFn_sub (puncturedMap a b (c + t, ξ)) (puncturedMap a b (c, ξ)),
    puncturedMap_ae hp hp' hab (z := (c + t, ξ)) ⟨ht, r, hr, hξ⟩,
    puncturedMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, r, hr, hξ⟩, rep_ae_eq ξ,
    indicatorConstLp_coeFn (p := p) (hs := (isCompact_core C R).measurableSet)
      (hμs := (measure_core_lt_top C R).ne) (c := (1 : ℝ)),
    ae_mem_puncturedStrip C] with x hsub h₁ h₂ hrep hχ hx
  rw [hsub, Pi.sub_apply, h₁, h₂, zero_mul, add_zero, hχ, ← mul_add]
  refine (hbound x hx _ ((congrArg norm hrep).trans_le (hξ x))).trans_eq ?_
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)]

/-- A bound that is affine in `w` is one by a multiple of `1 + w`. -/
private theorem add_le_mul_one_add {x w a c y : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hy : y ≤ a * (x + w)) : y + c ≤ (a * (x + 1) + c) * (1 + w) := by
  have h : 0 ≤ a + a * x * w + c * w := by positivity
  linear_combination hy + h

/-- The estimate from those of the three changes, at zeros of maps with a linear band term. -/
private theorem norm_linearisation_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D L T : E →L[ℝ] F) {pn pa pc p₀ : F} {ξ ζ : E}
    {c c' γ B m K X Y : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hm : 0 ≤ m) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (ht : |c' - c| ≤ γ) (hn : pn + c' • L ζ = 0) (h₀ : p₀ + c • L ξ = 0)
    (h₁ : ‖pn - pa‖ ≤ γ * ‖T ζ‖ + γ * X)
    (h₂ : ‖pa - pc‖ ≤ B * |c' - c| * ‖ζ‖ + B * |c' - c| * Y)
    (h₃ : ‖pc - p₀ - D (ζ - ξ)‖ ≤ m * K * ‖ζ - ξ‖) :
    ‖D (ζ - ξ) + c • L (ζ - ξ)‖ ≤
      max K (‖T‖ * (‖ξ‖ + 1) + X + (B * (‖ξ‖ + 1) + B * Y + (‖L‖ * (‖ξ‖ + 1) + 0))) *
          (m * ‖ζ - ξ‖) +
        max K (‖T‖ * (‖ξ‖ + 1) + X + (B * (‖ξ‖ + 1) + B * Y + (‖L‖ * (‖ξ‖ + 1) + 0))) *
          (γ * (1 + ‖ζ - ξ‖)) := by
  have hw₀ := norm_nonneg (ζ - ξ)
  have key : D (ζ - ξ) + c • L (ζ - ξ) =
      -((pn - pa) + (pa - pc) + (pc - p₀ - D (ζ - ξ)) + (c' - c) • L ζ) := by
    rw [eq_neg_of_add_eq_zero_left hn, eq_neg_of_add_eq_zero_left h₀, map_sub L]
    module
  rw [key, norm_neg]
  refine ((norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)).trans ?_
  have hnorm : ‖ζ‖ ≤ ‖ξ‖ + ‖ζ - ξ‖ := norm_le_norm_add_norm_sub' _ _
  have hT₀ : 0 ≤ ‖T‖ := norm_nonneg T
  have hL₀ : 0 ≤ ‖L‖ := norm_nonneg L
  have hLη : ‖(c' - c) • L ζ‖ ≤ |c' - c| * (‖L‖ * (‖ξ‖ + ‖ζ - ξ‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm hL₀)) (abs_nonneg _)
  have g₁ : γ * (‖T ζ‖ + X) ≤ γ * ((‖T‖ * (‖ξ‖ + 1) + X) * (1 + ‖ζ - ξ‖)) :=
    mul_le_mul_of_nonneg_left (add_le_mul_one_add (norm_nonneg ξ) hw₀ hT₀ hX
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm hT₀))) hγ
  have g₂ : B * ‖ζ‖ + B * Y + (‖L‖ * (‖ξ‖ + ‖ζ - ξ‖) + 0) ≤
      (B * (‖ξ‖ + 1) + B * Y + (‖L‖ * (‖ξ‖ + 1) + 0)) * (1 + ‖ζ - ξ‖) :=
    (add_le_add (add_le_mul_one_add (norm_nonneg ξ) hw₀ hB (mul_nonneg hB hY)
      (mul_le_mul_of_nonneg_left hnorm hB))
      (add_le_mul_one_add (norm_nonneg ξ) hw₀ hL₀ le_rfl le_rfl)).trans_eq (add_mul ..).symm
  have g₃ := mul_le_mul ht g₂ (by positivity) hγ
  have g₄ := mul_le_mul_of_nonneg_right
    (le_max_left K (‖T‖ * (‖ξ‖ + 1) + X + (B * (‖ξ‖ + 1) + B * Y + (‖L‖ * (‖ξ‖ + 1) + 0))))
    (mul_nonneg hm hw₀)
  have g₅ := mul_le_mul_of_nonneg_right
    (le_max_right K (‖T‖ * (‖ξ‖ + 1) + X + (B * (‖ξ‖ + 1) + B * Y + (‖L‖ * (‖ξ‖ + 1) + 0))))
    (mul_nonneg hγ (add_nonneg zero_le_one hw₀))
  linarith

/-- Where the values of a zero of an equation close to that at the limit are within `m` of those of
the zero there, the derivative at the limit sends the difference to a term of the order of `m`
times the difference and of the change of the coefficients. -/
theorem exists_norm_fderiv_heightMap_sub_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hrρ : r < ρ)
    {ξ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀) (hξr : ∀ x, ‖rep ξ x‖ + r₀ ≤ r)
    (hzero : heightMap a b w (c, ξ) = 0) (Rc : ℝ) :
    ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ ∀ (a' : TR.LeadCoeff d ℝ) (b' : TR.ZeroCoeff d ℝ) (R' : ℝ),
      IsPuncturedCoeff C U ρ R' a' b' →
      (∀ x ∈ puncturedStrip C, x ∉ core C Rc → ∀ q ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
        a' x q = a x q ∧ b' x q = b x q) →
      ∀ (c' γ m : ℝ), 0 < γ → 0 < m → m ≤ r₀ → |c' - c| ≤ min γ δ →
      (∀ x ∈ core C Rc ∩ openStrip, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        ‖a' x (c', v) - a x (c', v)‖ ≤ γ ∧ ‖b' x (c', v) - b x (c', v)‖ ≤ γ) →
      ∀ ζ : PuncturedSections d hC p, (∀ x, ‖rep ζ x - rep ξ x‖ ≤ m) →
        heightMap a' b' w (c', ζ) = 0 →
        ‖fderiv ℝ (fun η => heightMap a b w (c, η)) ξ (ζ - ξ)‖ ≤
          A * (m * ‖ζ - ξ‖) + A * (γ * (1 + ‖ζ - ξ‖)) := by
  have hr : 0 < r := by linarith [hξr 0, norm_nonneg (rep ξ 0)]
  obtain ⟨J, -, hJ⟩ := exists_jets_injective (d := d) (hC := hC) hp hp'
  obtain ⟨K, hKr, hKa, hKb, -⟩ := exists_coefficients p hab hc hr hrρ
  have hmargin : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ + r₀ ≤ r :=
    (hJ ξ).mono fun x hx => by rw [hx.1]; exact hξr x
  have hball : ∀ ζ : PuncturedSections d hC p, (∀ x, ‖rep ζ x‖ ≤ r) → K.InBall J ζ := fun ζ hζ =>
    (hJ ζ).mono fun x hx => by rw [mem_closedBall_zero_iff, hx.1, hKr]; exact hζ x
  have hin : K.InBall J ξ := hball ξ fun x => by linarith [hξr x]
  set L := bandTerm (hC := hC) (p := p) (d := d) w with hL
  set D := fderiv ℝ (fun η => heightMap a b w (c, η)) ξ with hDdef
  have hD : ∀ ζ, D ζ = K.deriv J hin ζ + c • L ζ := fun ζ => by
    have h : HasFDerivAt (fun η => heightMap a b w (c, η)) (K.deriv J hin + c • L) ξ :=
      (hasFDerivAt_puncturedMap_slice hJ hKa hKb hin hr₀
        (hmargin.mono fun x hx => hKr.symm ▸ hx)).fun_add (c • L).hasFDerivAt
    rw [hDdef, h.fderiv]
    rfl
  obtain ⟨B, δ, hB, hδ, hδU, hBd⟩ := exists_coreChange_bound_uniform hab hc hrρ
  let T : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) := timeDeriv
  let X := ‖indicatorConstLp p (isCompact_core C Rc).measurableSet
    (measure_core_lt_top C Rc).ne (1 : ℝ)‖
  let Y := ‖indicatorConstLp p (isCompact_core C R).measurableSet
    (measure_core_lt_top C R).ne (1 : ℝ)‖
  refine ⟨max (K.bound * (‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖)))
    (‖T‖ * (‖ξ‖ + 1) + X + (B * (‖ξ‖ + 1) + B * Y + (‖L‖ * (‖ξ‖ + 1) + 0))), δ,
    le_max_of_le_left (mul_nonneg K.bound_nonneg (add_nonneg (ContinuousLinearMap.opNorm_nonneg _)
      (add_nonneg (mul_nonneg J.supConst_nonneg (norm_nonneg _))
        (ContinuousLinearMap.opNorm_nonneg _)))),
    hδ, fun a' b' R' hni hagree c' γ m hγ hm hm₂ hti hci ζ hi hzi => ?_⟩
  obtain ⟨htγ, htδ⟩ := le_min_iff.1 hti
  have htU : c' ∈ U := hδU (by rw [mem_closedBall, Real.dist_eq]; exact htδ)
  have hηr : ∀ x, ‖rep ζ x‖ ≤ r := fun x => by
    linarith [norm_le_norm_add_norm_sub' (rep ζ x) (rep ξ x), hi x, hξr x]
  have h₁ := norm_puncturedMap_sub_le (hC := hC) hp hp' hab hni
    (isCompact_core C Rc).measurableSet (measure_core_lt_top C Rc).ne hagree htU hrρ hγ.le
    hηr hci
  have h₂ := norm_puncturedMap_shift_le (hC := hC) hp hp' hab hc (t := c' - c)
    (by rw [add_sub_cancel]; exact htU) hrρ hB (fun x hx j hj => hBd x hx _ htδ j hj) hηr
  rw [add_sub_cancel c c'] at h₂
  have hv : ∀ᵐ x ∂puncturedMeasure C, ‖J.val (ζ - ξ) x‖ ≤ m := by
    filter_upwards [hJ (ζ - ξ)] with x hx
    rw [hx.1, map_sub]
    exact hi x
  have h₃ := K.norm_op_add_sub_deriv_le J hm.le hin (e := ζ - ξ)
    (by rw [add_sub_cancel]; exact hball _ hηr) hv
  rw [add_sub_cancel, op_eq_puncturedMap hJ hKa hKb (hball _ hηr),
    op_eq_puncturedMap hJ hKa hKb hin] at h₃
  rw [hD]
  exact norm_linearisation_le (K.deriv J hin) L T hγ.le hB hm.le (norm_nonneg _) (norm_nonneg _)
    htγ hzi hzero h₁ h₂ (h₃.trans_eq (by ring))

variable {ι : Type*} {l : Filter ι} {an : ι → TR.LeadCoeff d ℝ} {bn : ι → TR.ZeroCoeff d ℝ}

/-- **Zeros with converging values converge in the norm.**  Equations with a band term that agree
outside a core and converge on it have, at converging parameters, zeros that converge in the norm
when their values converge uniformly to those of a zero of the limit whose derivative in the
section has finite-dimensional kernel and closed range. -/
theorem tendsto_section_of_heightMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b)
    (hn : ∀ i, ∃ R', IsPuncturedCoeff C U ρ R' (an i) (bn i)) {Rc : ℝ}
    (hagree : ∀ i, ∀ x ∈ puncturedStrip C, x ∉ core C Rc → ∀ q ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      an i x q = a x q ∧ bn i x q = b x q)
    (hc : c ∈ U) (hrρ : r < ρ) {ξ : PuncturedSections d hC p} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hξr : ∀ x, ‖rep ξ x‖ + r₀ ≤ r) (hzero : heightMap a b w (c, ξ) = 0)
    [FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ (fun η => heightMap a b w (c, η)) ξ :
      PuncturedSections d hC p →ₗ[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)))]
    (hrange : IsClosed (range (fderiv ℝ (fun η => heightMap a b w (c, η)) ξ)))
    {cs : ι → ℝ} (hcs : Tendsto cs l (𝓝 c))
    (hclose : ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ core C Rc ∩ openStrip,
      ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        ‖an i x (cs i, v) - a x (cs i, v)‖ ≤ ε ∧ ‖bn i x (cs i, v) - b x (cs i, v)‖ ≤ ε)
    {η : ι → PuncturedSections d hC p}
    (hsup : ∀ m > 0, ∀ᶠ i in l, ∀ x, ‖rep (η i) x - rep ξ x‖ ≤ m)
    (hη : ∀ᶠ i in l, heightMap (an i) (bn i) w (cs i, η i) = 0) : Tendsto η l (𝓝 ξ) := by
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  have : SigmaFinite (puncturedMeasure C) := by
    unfold puncturedMeasure; infer_instance
  obtain ⟨J, hinj, hJ⟩ := exists_jets_injective (d := d) (hC := hC) hp hp'
  obtain ⟨M, L, hM, -, hest⟩ := exists_norm_le_add_sup J hinj
    (fderiv ℝ (fun η => heightMap a b w (c, η)) ξ) hrange
  obtain ⟨A, δ, hA, hδ, hbound⟩ :=
    exists_norm_fderiv_heightMap_sub_le (hC := hC) hp hp' hab hc hrρ hr₀ hξr hzero Rc
  rw [Metric.tendsto_nhds]
  intro e he
  have hκ : Tendsto (fun m : ℝ => M * (A * m) ⊔ M * (L * m)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun m : ℝ => M * (A * m) ⊔ M * (L * m) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨m, ⟨hm₁, hm₂⟩, hm : 0 < m⟩ := (((hκ.eventually_le_const
    (show (0 : ℝ) < min (1 / 4) (e / 16) by positivity)).and (eventually_le_nhds hr₀)).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨hm₁, hm₁'⟩ := max_le_iff.1 hm₁
  have hκ' : Tendsto (fun γ : ℝ => M * (A * γ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun γ : ℝ => M * (A * γ) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨γ, hγ', hγ : 0 < γ⟩ := (((hκ'.eventually_le_const
    (show (0 : ℝ) < min (1 / 8) (e / 32) by positivity)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hcsmall : ∀ᶠ i in l, |cs i - c| ≤ min γ δ := by
    have : Tendsto (fun i => |cs i - c|) l (𝓝 0) := by
      simpa using (hcs.sub_const c).abs
    exact this.eventually_le_const (lt_min hγ hδ)
  filter_upwards [hsup m hm, hη, hclose γ hγ, hcsmall] with i hi hzi hci hti
  obtain ⟨R', hni⟩ := hn i
  have hv : ∀ᵐ x ∂puncturedMeasure C, ‖J.val (η i - ξ) x‖ ≤ m := by
    filter_upwards [hJ (η i - ξ)] with x hx
    rw [hx.1, map_sub]
    exact hi x
  have h₄ := (hest (η i - ξ) m hm.le hv).trans (mul_le_mul_of_nonneg_left (add_le_add
    (hbound _ _ R' hni (hagree i) (cs i) γ m hγ hm hm₂ hti hci (η i) hi hzi) le_rfl) hM)
  rw [dist_eq_norm]
  have hw₀ := norm_nonneg (η i - ξ)
  have := mul_le_mul_of_nonneg_right (hm₁.trans (min_le_left _ _)) hw₀
  have := mul_le_mul_of_nonneg_right (hγ'.trans (min_le_left _ _)) hw₀
  have := hγ'.trans (min_le_right _ _)
  have := hm₁'.trans (min_le_right _ _)
  linarith

end FloerAnalysis.Punctured

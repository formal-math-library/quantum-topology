/-
The type of a closed Reeb orbit and the normal form of its linearised flow.
-/
import Canon.Lemmas.Analysis.LinearEquationParameter
import Canon.Lemmas.EmbeddedContact.Flat.Loop
import Canon.Lemmas.EmbeddedContact.Flat.NearLinear
import Canon.Lemmas.EmbeddedContact.Flat.NormalForm
import Canon.Lemmas.Manifold3.ReebReturn

/-!
# The type of a closed orbit

A closed orbit is hyperbolic if its linearised return map has a real eigenvalue other than `1` and
`-1`.  This does not change along a path of linear flows without periodic solutions.

## Main result

* `EmbeddedContact.Flat.IsContactTube.isHyperbolicOrbit_iff`: the type of an orbit is that of the
  normal form of its linearised flow.
-/

open Complex Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

section Eigenvalues

variable {L : ℂ →L[ℝ] ℂ} (hd : L.det = 1)
include hd

/-- Eigenvalues are roots of the characteristic polynomial. -/
theorem sq_sub_trace_mul_add_one {v : ℂ} (hv : v ≠ 0) {r : ℝ} (h : L v = r • v) :
    r ^ 2 - ((L 1).re + (L I).im) * r + 1 = 0 := by
  have h1 : v.re • L 1 + v.im • L I = r • v := by
    rw [← h, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [re_add_im]
  have h2 := congrArg re h1
  have h3 := congrArg im h1
  rw [det_eq_inner] at hd
  simp [Complex.inner] at hd h2 h3
  have h4 : (r ^ 2 - ((L 1).re + (L I).im) * r + 1) * v.re = 0 := by
    linear_combination ((L I).im - r) * h2 - (L I).re * h3 - v.re * hd
  have h5 : (r ^ 2 - ((L 1).re + (L I).im) * r + 1) * v.im = 0 := by
    linear_combination ((L 1).re - r) * h3 - (L 1).im * h2 - v.im * hd
  by_contra h6
  exact hv (Complex.ext ((mul_eq_zero.1 h4).resolve_left h6) ((mul_eq_zero.1 h5).resolve_left h6))

/-- A map of determinant one has a real eigenvalue other than `1` and `-1` if its trace is large. -/
theorem exists_eigenvalue_iff : (∃ (v : ℂ) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧ L v = r • v) ↔
    4 < ((L 1).re + (L I).im) ^ 2 := by
  set t := (L 1).re + (L I).im
  constructor
  · rintro ⟨v, r, hv, hr, hr', h⟩
    have h1 : r ^ 2 - t * r + 1 = 0 := sq_sub_trace_mul_add_one hd hv h
    have h2 : 0 < (r - 1) ^ 2 * (r - -1) ^ 2 := mul_pos
      (pow_two_pos_of_ne_zero (sub_ne_zero.2 hr)) (pow_two_pos_of_ne_zero (sub_ne_zero.2 hr'))
    by_contra! h3
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg r), congrArg (· ^ 2) h1]
  · intro h
    have h1 : ((t + √(t ^ 2 - 4)) / 2) ^ 2 - t * ((t + √(t ^ 2 - 4)) / 2) + 1 = 0 := by
      linear_combination Real.sq_sqrt (x := t ^ 2 - 4) (by linarith) / 4
    obtain ⟨v, hv, h2⟩ := exists_eigenvector hd h1
    refine ⟨v, _, hv, fun h3 => ?_, fun h3 => ?_, h2.trans Complex.real_smul.symm⟩
    · rw [h3] at h1
      nlinarith
    · rw [h3] at h1
      nlinarith

/-- The trace is not `2` or `-2` if the square has no fixed vectors. -/
theorem sq_trace_ne (hn : ∀ v, L (L v) = v → v = 0) : ((L 1).re + (L I).im) ^ 2 ≠ 4 := by
  intro h
  set t := (L 1).re + (L I).im
  obtain ⟨v, hv, h1⟩ := exists_eigenvector hd (m := t / 2) (by linear_combination -h / 4)
  have h2 : (t / 2) * (t / 2) = 1 := by linear_combination h / 4
  refine hv (hn v ?_)
  rw [h1, ← Complex.real_smul, map_smul, h1, Complex.real_smul, ← mul_assoc, ← ofReal_mul, h2,
    ofReal_one, one_mul]

end Eigenvalues

/-- The linear field `z ↦ i B(t) z` has a solution that is stretched in the time `T`. -/
def IsHyperbolicLoop (T : ℝ) (B : ℝ → ℂ →L[ℝ] ℂ) : Prop :=
  ∃ (w : ℝ → ℂ) (r : ℝ), (∀ t, HasDerivAt w (I * B t (w t)) t) ∧ w 0 ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
    w T = r • w 0

section Flow

variable {T : ℝ} {B : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- The stretched solutions are eigenvectors of the flow. -/
theorem isHyperbolicLoop_iff_exists (hT : T ≠ 0) (hB : Continuous B) (hp : Function.Periodic B T)
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v) (I * B t (Φ t v)) t) : IsHyperbolicLoop T B ↔
      ∃ (v : ℂ) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧ Φ T v = r • v := by
  constructor
  · rintro ⟨w, r, hw, h0, hr, hr', h⟩
    exact ⟨w 0, r, h0, hr, hr', (eq_linearFlow hT hB hp hΦ0 hΦ hw T).symm.trans h⟩
  · rintro ⟨v, r, hv, hr, hr', h⟩
    exact ⟨fun t => Φ t v, r, fun t => hΦ t v, by simpa [hΦ0] using hv, hr, hr', by simpa [hΦ0]⟩

/-- The square of the return map of a loop without periodic solutions has no fixed vectors. -/
theorem IsNondegenerateLoop.eq_zero_of_apply_apply (hT : 0 < T) (hB : IsNondegenerateLoop T B)
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v) (I * B t (Φ t v)) t) {v : ℂ} (h : Φ T (Φ T v) = v) :
    v = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => Φ (t + T) v) (I * B t (Φ (t + T) v)) t := by
    rw [← hB.periodic t]
    exact (hΦ (t + T) v).comp_add_const t T
  have h2 (t : ℝ) : Φ (t + T) v = Φ t (Φ T v) := by
    simpa using eq_linearFlow hT.ne' hB.contDiff.continuous hB.periodic hΦ0 hΦ h1 t
  simpa [hΦ0] using hB.eq_zero_of_apply_eq hT (hΦ · v) two_pos
    (by simpa [two_mul, hΦ0, h2] using h)

end Flow

/-- **The type of a loop** does not change along paths. -/
theorem isHyperbolicLoop_congr {T : ℝ} (hT : 0 < T) {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B)
    (h : ∀ τ, IsNondegenerateLoop T fun t => B (τ, t)) :
    IsHyperbolicLoop T (fun t => B (0, t)) ↔ IsHyperbolicLoop T fun t => B (1, t) := by
  obtain ⟨G, hGc, hG⟩ := LinearEquationLine.exists_continuous_solution
    (K := Icc (0 : ℝ) 1) (A := fun p t => I • B (p, t))
    ((hB.continuous.comp (by fun_prop)).const_smul I)
  have h1 (p) (t v) : HasDerivAt (fun s => G p s v) (I * B (p, t) (G p t v)) t :=
    (((hG p).2 t).clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)
  have h2 (p : Icc (0 : ℝ) 1) : IsHyperbolicLoop T (fun t => B (p, t)) ↔
      4 < ((G p T 1).re + (G p T I).im) ^ 2 :=
    (isHyperbolicLoop_iff_exists hT.ne' (h p).contDiff.continuous (h p).periodic (hG p).1
      (h1 p)).trans (exists_eigenvalue_iff (det_flow (h p).inner_right (hG p).1 (hG p).2 T))
  have h3 : Continuous fun p : Icc (0 : ℝ) 1 => ((G p T 1).re + (G p T I).im) ^ 2 := by
    have h4 : Continuous fun p => G p T := hGc.comp (continuous_id.prodMk continuous_const)
    fun_prop
  have h4 : ¬ (4 : ℝ) ∈ range fun p : Icc (0 : ℝ) 1 => ((G p T 1).re + (G p T I).im) ^ 2 := by
    rintro ⟨p, hp⟩
    exact sq_trace_ne (det_flow (h p).inner_right (hG p).1 (hG p).2 T)
      (fun v => (h p).eq_zero_of_apply_apply hT (hG p).1 (h1 p)) hp
  have h5 (p q : Icc (0 : ℝ) 1) (hp : IsHyperbolicLoop T fun t => B (p, t)) :
      IsHyperbolicLoop T fun t => B (q, t) := by
    rw [h2] at hp ⊢
    by_contra! hq
    exact h4 (mem_range_of_exists_le_of_exists_ge h3 ⟨q, hq⟩ ⟨p, hp.le⟩)
  exact ⟨h5 0 1, h5 1 0⟩

/-- Normal forms are hyperbolic if they are not rotations. -/
theorem IsNormalForm.isHyperbolicLoop_iff {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNormalForm T B) : IsHyperbolicLoop T B ↔ ¬∃ ν : ℝ, ∀ t z, B t z = ν * z := by
  have he (c : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => exp (c * t)) (exp (c * t) * c) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp.congr_deriv (by simp)
  obtain ⟨ν, hν⟩ | ⟨k, l, hl, h⟩ := hB
  · refine iff_of_false ?_ (not_not.2 ⟨ν, hν⟩)
    rintro ⟨w, r, hw, h0, hr, hr', h⟩
    have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(I * ν) * t) * w t) 0 t :=
      ((he _ t).mul (hw t)).congr_deriv (by rw [hν]; ring)
    have h2 := congrArg norm (is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) T 0)
    have h3 : |r| = 1 := by
      simpa [h, norm_exp, norm_ne_zero_iff.2 h0] using h2
    exact (eq_or_eq_neg_of_abs_eq h3).elim hr hr'
  · refine iff_of_true ?_ ?_
    · have h1 : (1 : ℝ) < |Real.cos (k * Real.pi) * Real.exp (l * T)| := by
        rw [abs_mul, Real.abs_cos_int_mul_pi, one_mul, Real.abs_exp]
        exact Real.one_lt_exp_iff.2 (mul_pos hl hT)
      have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
      refine ⟨fun t => exp ((I * (Real.pi * k / T : ℝ) + l) * t),
        Real.cos (k * Real.pi) * Real.exp (l * T), fun t => (he _ t).congr_deriv ?_, exp_ne_zero _,
        fun h2 => ?_, fun h2 => ?_, ?_⟩
      · have h2 : exp (2 * Real.pi * k * t / T * I) * starRingEnd ℂ
            (exp ((I * (Real.pi * k / T : ℝ) + l) * t)) =
              exp ((I * (Real.pi * k / T : ℝ) + l) * t) := by
          rw [← exp_conj, ← exp_add]
          congr 1
          simp
          ring
        rw [h, mul_assoc (l : ℂ), h2]
        ring
      · rw [h2, abs_one] at h1
        exact lt_irrefl _ h1
      · rw [h2, abs_neg, abs_one] at h1
        exact lt_irrefl _ h1
      · have h2 : (I * (Real.pi * k / T : ℝ) + l) * T = k * Real.pi * I + l * T := by
          push_cast
          field_simp
        have h3 : exp (k * Real.pi * I) = Real.cos (k * Real.pi) := by
          rw [exp_mul_I, ← ofReal_intCast, ← ofReal_mul, ← ofReal_cos, ← ofReal_sin,
            Real.sin_int_mul_pi, ofReal_zero, zero_mul, add_zero]
        beta_reduce
        rw [h2, exp_add, h3]
        simp
    · rintro ⟨ν, hν⟩
      have h1 := h 0 1
      rw [hν] at h1
      have h2 := congrArg re h1
      simp at h2
      exact hl.ne h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The type of an orbit** is that of its normal form. -/
theorem IsContactTube.isHyperbolicOrbit_iff [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (hΨ : IsReebOrbit α (fun t => Ψ (t, 0)) T)
    {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B) (hB0 : ∀ t, B (0, t) = hessian H t)
    (hB' : ∀ τ, IsNondegenerateLoop T fun t => B (τ, t)) (hN : IsNormalForm T fun t => B (1, t)) :
    IsHyperbolicOrbit α (range fun t => Ψ (t, 0)) ↔ ¬∃ ν : ℝ, ∀ t z, B (1, t) z = ν * z := by
  rw [← hN.isHyperbolicLoop_iff hΨ.1, ← isHyperbolicLoop_congr hΨ.1 hB hB', funext hB0]
  obtain ⟨φ, hφ, -⟩ := hn
  obtain ⟨Φ, hΦ0, hΦ⟩ := exists_linearFlow h.contDiff
  rw [Reeb.isHyperbolicOrbit_range_iff hα hφ hΨ, isHyperbolicLoop_iff_exists hΨ.1.ne'
    (contDiff_hessian h.contDiff).continuous (periodic_hessian h.periodic) hΦ0
    (fun t v => by simpa only [gradient_quadraticPart h.contDiff] using hΦ t v)]
  have h1 (v : ℂ) : flowDifferential φ T (Ψ (0, 0)) (Ends.modelDeriv Ψ (0, 0) (0, v)) =
      Ends.modelDeriv Ψ (0, 0) (0, Φ T v) := by
    rw [h.flowDifferential_eq hα hφ hΨ.1.ne' hΦ0 hΦ]
    have h2 := h.modelDeriv_add_mul (t := 0) (z := 0) (by simpa using h.radius_pos) 1
    rw [Int.cast_one, one_mul, zero_add] at h2
    rw [h2]
  constructor
  · rintro ⟨v, r, hv, hr, hr', hαv, hvr⟩
    obtain ⟨⟨a, w⟩, rfl⟩ := (h.bijective_modelDeriv hα 0).2 v
    have h2 := (h.form_apply (0, 0) (a, w) (h.norm_axis_lt 0)).symm.trans hαv
    obtain rfl : a = 0 := by simpa [h.apply_zero] using h2
    rw [h1, ← map_smul] at hvr
    refine ⟨w, r, fun h0 => hv ?_, hr, hr', ?_⟩
    · rw [h0]
      exact map_zero _
    · exact congrArg Prod.snd ((h.bijective_modelDeriv hα 0).1 hvr)
  · rintro ⟨w, r, hw, hr, hr', hwr⟩
    refine ⟨Ends.modelDeriv Ψ (0, 0) (0, w), r, fun h0 => hw ?_, hr, hr', ?_, ?_⟩
    · exact congrArg Prod.snd ((h.bijective_modelDeriv hα 0).1 (h0.trans (map_zero _).symm))
    · exact (h.form_apply (0, 0) (0, w) (h.norm_axis_lt 0)).trans (by simp)
    · rw [h1, hwr, ← map_smul]
      congr 1
      simp

end EmbeddedContact.Flat

/-
Half-cylinders over closed Reeb orbits.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Standardise
import Canon.Lemmas.EmbeddedContact.Reparametrisation.Sign

/-!
# Half-cylinders over closed orbits

## Main results

* `EmbeddedContact.exists_halfCylinder_eq_iff`: half-cylinders over one orbit differ by a rotation.
* `EmbeddedContact.sign_volume_of_halfCylinder`: intersections with a half-cylinder.
* `EmbeddedContact.hasLogOn_halfCylinder`: the winding of a function on the orbit.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] {γ γ' : ℝ → M} {T T' : ℝ} {σ : ℤˣ}

/-- A function without zeros on a closed orbit that turns `q` times along it winds `-σ n q` times
about the end of the half-cylinder after the `n`-th power. -/
theorem hasLogOn_halfCylinder (hγ : Function.Periodic γ T) (hγc : Continuous γ) {Θ : M → ℂ}
    (hΘ : Continuous Θ) (h0 : ∀ t, Θ (γ t) ≠ 0) {q : ℤ}
    (hq : Circle.HasTurns (fun t => Circle.exp (Θ (γ (T * t))).arg) q) (σ : ℤˣ) (n : ℕ) :
    ContinuousLog.HasLogOn (fun η => Θ (halfCylinder γ T σ (η ^ n)).2 *
      η ^ (-(-((σ : ℤ) * (n * q))))) (sphere 0 1) := by
  obtain ⟨D, hD, hDq⟩ := hq
  let t : ℝ → ℝ := fun θ => -((σ : ℤ) : ℝ) * n * θ / (2 * Real.pi)
  have ht : Continuous t := by fun_prop
  have hc : Continuous fun θ => Θ (γ (T * t θ)) := hΘ.comp (hγc.comp (continuous_const.mul ht))
  refine ContinuousLog.hasLogOn_sphere_of_periodic one_pos
    (φ := fun θ => Real.log ‖Θ (γ (T * t θ))‖ + D (t θ) * Complex.I +
      ((σ : ℤ) * (n * q) : ℤ) * (θ * Complex.I)) ?_ (fun θ => ?_) fun θ => ?_
  · have h1 : Continuous fun θ => Real.log ‖Θ (γ (T * t θ))‖ :=
      hc.norm.log fun θ => norm_ne_zero_iff.2 (h0 _)
    fun_prop
  · have h1 : t (θ + 2 * Real.pi) = t θ + (-((σ : ℤ) * n) : ℤ) := by
      simp only [t]
      push_cast
      field_simp
      ring
    have h2 : T * t (θ + 2 * Real.pi) = T * t θ + (-((σ : ℤ) * n) : ℤ) * T := by
      rw [h1]
      ring
    have h3 : D (t (θ + 2 * Real.pi)) = D (t θ) + (-((σ : ℤ) * n) : ℤ) * (q * (2 * Real.pi)) := by
      have h4 : Function.Periodic (fun t => D t - t * (q * (2 * Real.pi))) 1 := fun t => by
        dsimp only
        rw [hDq]
        ring
      have h5 := h4.int_mul (-((σ : ℤ) * n)) (t θ)
      rw [mul_one] at h5
      rw [h1]
      linarith
    simp only [h2, hγ.int_mul _ _, h3]
    push_cast
    ring
  · have h1 : (Circle.exp (D (t θ)) : ℂ) = _ := congrArg _ (hD (t θ))
    rw [Circle.coe_exp, Circle.coe_exp] at h1
    have h2 : ((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) = Complex.exp (θ * Complex.I) := by simp
    have h3 : (halfCylinder γ T σ (Complex.exp (θ * Complex.I) ^ n)).2 = γ (T * t θ) := by
      have h4 := halfCylinder_mul_exp hγ σ one_pos (n * θ)
      rw [Complex.ofReal_one, one_mul] at h4
      rw [← Complex.exp_nat_mul]
      push_cast at h4
      rw [← mul_assoc, h4]
      refine congrArg γ ?_
      simp only [t]
      ring
    rw [h2, h3, Complex.exp_add, Complex.exp_add, h1, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (h0 _)), Complex.norm_mul_exp_arg_mul_I, neg_neg,
      ← Complex.exp_int_mul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The half-cylinder over an orbit in logarithmic coordinates. -/
theorem halfCylinder_exp (hγ : Function.Periodic γ T) (L : ℂ) :
    halfCylinder γ T σ (Complex.exp L) =
      (-((σ : ℤ) : ℝ) * T * L.re / (2 * Real.pi),
        γ (-((σ : ℤ) : ℝ) * T * L.im / (2 * Real.pi))) := by
  have h := halfCylinder_mul_exp hγ σ (Real.exp_pos L.re) L.im
  rwa [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, Real.log_exp] at h

/-- A closed orbit is at one point only at times that differ by periods. -/
theorem _root_.Manifold3.IsReebOrbit.eq_iff (hγ : Manifold3.IsReebOrbit α γ T) {t t' : ℝ} :
    γ t = γ t' ↔ ∃ n : ℤ, t' - t = n * T := by
  have h1 : ∀ t, γ (toIcoMod hγ.1 0 t) = γ t := fun t => by
    rw [toIcoMod, hγ.2.2.1.sub_zsmul_eq]
  rw [← h1 t, ← h1 t', hγ.2.2.2.eq_iff (by simpa using toIcoMod_mem_Ico hγ.1 0 t)
    (by simpa using toIcoMod_mem_Ico hγ.1 0 t'), toIcoMod_eq_toIcoMod]
  simp

/-- Two half-cylinders over one orbit differ by a rotation. -/
theorem exists_halfCylinder_eq_iff [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hγ : Manifold3.IsReebOrbit α γ T) (hγ' : Manifold3.IsReebOrbit α γ' T')
    (he : range γ = range γ') (σ : ℤˣ) : ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
      (halfCylinder γ T σ z = halfCylinder γ' T' σ w ↔ z = κ * w) := by
  obtain ⟨rfl, a, ha⟩ := exists_eq_shift hα hγ hγ' he
  have hT := hγ.1.ne'
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine ⟨Complex.exp ((-((σ : ℤ) : ℝ) * (2 * Real.pi) * a / T' : ℝ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, fun z w hz hw => ?_⟩
  rw [← Complex.exp_log hz, ← Complex.exp_log hw, halfCylinder_exp hγ.2.2.1,
    halfCylinder_exp hγ'.2.2.1, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int,
    Prod.mk.injEq, ha, hγ.eq_iff]
  generalize Complex.log z = L
  generalize Complex.log w = K
  have hσ0 : ((σ : ℤ) : ℝ) ≠ 0 := fun h => by simp [h] at hσ
  have hre : -((σ : ℤ) : ℝ) * T' * L.re / (2 * Real.pi) =
      -((σ : ℤ) : ℝ) * T' * K.re / (2 * Real.pi) ↔ L.re = K.re := by
    simp [hσ0, hT]
  rw [hre]
  constructor
  · rintro ⟨h1, n, h2⟩
    refine ⟨σ * n, Complex.ext ?_ ?_⟩
    · simp [h1]
    · simp
      field_simp at h2 ⊢
      linear_combination ((σ : ℤ) : ℝ) * h2 - (T' * L.im - T' * K.im) * hσ
  · rintro ⟨n, h⟩
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    refine ⟨h1, σ * n, ?_⟩
    rw [h2]
    field_simp
    push_cast
    linear_combination -a * 2 * Real.pi * hσ

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- The differential of a map to a half-cylinder over a closed orbit. -/
theorem exists_pairDeriv_eq_of_halfCylinder (hγ : Manifold3.IsReebOrbit α γ T)
    {g : D → ℝ × M} {W : D → ℂ} {z₀ : D} {c : ℂ} (hc : c ≠ 0) (hW0 : W z₀ ≠ 0)
    (hW : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W z₀ (c • ContinuousLinearMap.id ℝ ℂ))
    (hg : ∀ᶠ z in 𝓝 z₀, g z = halfCylinder γ T σ (W z)) :
    ∃ (d : ℂ) (R : EuclideanSpace ℝ (Fin 3)), d ≠ 0 ∧ GaugeAnalysis.formAt α (g z₀).2 R = 1 ∧
      (∀ v, GaugeAnalysis.curvatureAt α (g z₀).2 R v = 0) ∧ ∀ h : ℂ, pairDeriv g z₀ h =
        (-((σ : ℤ) : ℝ) * T * (d * h).re / (2 * Real.pi),
          (-((σ : ℤ) : ℝ) * T * (d * h).im / (2 * Real.pi)) • R) := by
  let L : D → ℂ := fun z => Complex.log (W z / W z₀) + Complex.log (W z₀)
  have h1 : W z₀ / W z₀ ∈ Complex.slitPlane := by
    rw [div_self hW0]
    exact Complex.one_mem_slitPlane
  have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L z₀ ((c / W z₀) • ContinuousLinearMap.id ℝ ℂ) := by
    have h2 : HasDerivAt (fun w => Complex.log (w / W z₀) + Complex.log (W z₀)) (1 / W z₀)
        (W z₀) := by
      have h3 := ((hasDerivAt_id (W z₀)).div_const (W z₀)).clog h1
      simp only [id, div_self hW0, div_one] at h3
      exact h3.add_const _
    refine (h2.complexToReal_fderiv.hasMFDerivAt.comp z₀ hW).congr_mfderiv
      (ContinuousLinearMap.ext fun h => ?_)
    obtain ⟨h, rfl⟩ : ∃ h' : ℂ, h' = h := ⟨h, rfl⟩
    have h3 : 1 / W z₀ * (c * h) = c / W z₀ * h := by ring
    exact h3
  have hgL : ∀ᶠ z in 𝓝 z₀, g z = (-((σ : ℤ) : ℝ) * T * (L z).re / (2 * Real.pi),
      γ (-((σ : ℤ) : ℝ) * T * (L z).im / (2 * Real.pi))) := by
    filter_upwards [hg, hW.continuousAt.eventually_ne hW0] with z hz hz0
    rw [hz, ← halfCylinder_exp hγ.2.2.1, Complex.exp_add, Complex.exp_log (div_ne_zero hz0 hW0),
      Complex.exp_log hW0, div_mul_cancel₀ _ hW0]
  set t₀ := -((σ : ℤ) : ℝ) * T * (L z₀).im / (2 * Real.pi)
  let R : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ (1 : ℝ)
  have h2 : (g z₀).2 = γ t₀ := congrArg Prod.snd hgL.self_of_nhds
  have hR := hγ.2.1.2 t₀
  refine ⟨c / W z₀, R, div_ne_zero hc hW0, ?_, fun v => ?_, fun h => Prod.ext ?_ ?_⟩
  · rw [h2]
    exact (GaugeAnalysis.covector_apply _ _).trans hR.1
  · rw [h2]
    exact (GaugeAnalysis.bilinear_apply _ _ _).trans (hR.2 v)
  · have h3 := ((((-((σ : ℤ) : ℝ) * T / (2 * Real.pi)) • Complex.reCLM).hasFDerivAt
      (x := L z₀)).hasMFDerivAt.comp z₀ hL).congr_of_eventuallyEq (f₁ := fun z => (g z).1)
        (hgL.mono fun z hz => (congrArg Prod.fst hz).trans (mul_div_right_comm _ _ _))
    exact (congrArg (fun T : ℂ →L[ℝ] ℝ => T h) h3.mfderiv).trans (mul_div_right_comm _ _ _).symm
  · have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
        (fun z => -((σ : ℤ) : ℝ) * T * (L z).im / (2 * Real.pi)) z₀
        (((-((σ : ℤ) : ℝ) * T / (2 * Real.pi)) • Complex.imCLM).comp
          ((c / W z₀) • ContinuousLinearMap.id ℝ ℂ)) := by
      refine (((((-((σ : ℤ) : ℝ) * T / (2 * Real.pi)) • Complex.imCLM).hasFDerivAt
        (x := L z₀)).hasMFDerivAt.comp z₀ hL)).congr_of_eventuallyEq (.of_forall fun z => ?_)
      simp
      ring
    have h4 := ((hγ.2.1.1 t₀).hasMFDerivAt.comp z₀ h3).congr_of_eventuallyEq
      (f₁ := fun z => (g z).2) (hgL.mono fun z hz => congrArg Prod.snd hz)
    have h5 : ∀ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
        A (-((σ : ℤ) : ℝ) * T / (2 * Real.pi) * (c / W z₀ * h).im) =
          (-((σ : ℤ) : ℝ) * T * (c / W z₀ * h).im / (2 * Real.pi)) • A 1 := fun A => by
      rw [← map_smul, smul_eq_mul, mul_one]
      congr 1
      ring
    exact (congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T h) h4.mfderiv).trans (h5 _)

/-- A half-cylinder over a closed orbit meets a surface at a point with the sign that the second
surface has in the contact plane. -/
theorem sign_volume_of_halfCylinder (hγ : Manifold3.IsReebOrbit α γ T)
    {g : D → ℝ × M} {W : D → ℂ} {z₀ : D} {c : ℂ} (hc : c ≠ 0) (hW0 : W z₀ ≠ 0)
    (hW : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) W z₀ (c • ContinuousLinearMap.id ℝ ℂ))
    (hg : ∀ᶠ z in 𝓝 z₀, g z = halfCylinder γ T σ (W z)) (b b' : ℝ × EuclideanSpace ℝ (Fin 3)) :
    SignType.sign (volume α (g z₀).2 ![pairDeriv g z₀ 1, pairDeriv g z₀ Complex.I, b, b']) =
      SignType.sign (GaugeAnalysis.curvatureAt α (g z₀).2 b.2 b'.2) := by
  obtain ⟨d, R, hd, hR1, hR, h⟩ := exists_pairDeriv_eq_of_halfCylinder hγ hc hW0 hW hg
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h1 : volume α (g z₀).2 ![pairDeriv g z₀ 1, pairDeriv g z₀ Complex.I, b, b'] =
      (T / (2 * Real.pi)) ^ 2 * Complex.normSq d * GaugeAnalysis.curvatureAt α (g z₀).2 b.2 b'.2 := by
    rw [h, h, volume_eq]
    simp only [map_smul, _root_.smul_apply, hR1, hR, smul_eq_mul, mul_zero, mul_one,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    field_simp
    linear_combination T ^ 2 * GaugeAnalysis.curvatureAt α (g z₀).2 b.2 b'.2 *
      (d.re ^ 2 + d.im ^ 2) * hσ
  rw [h1, sign_mul, sign_pos (mul_pos (pow_pos (div_pos hγ.1 (by positivity)) 2)
    (Complex.normSq_pos.2 hd)), one_mul]

end EmbeddedContact

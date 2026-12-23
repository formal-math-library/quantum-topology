/-
The great circle of the three-sphere and the same circle bent at two points.
-/
import Canon.Topology.ThreeManifold.SphereOrientation
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# The great circle of the three-sphere, bent at two points

The homeomorphism `bend 1` of the three-sphere shears `ℝ⁴` by `x ↦ (x₀, x₁, x₂ + |x₁|, x₃)` and
divides by the norm.  It takes the great circle `(cos θ, sin θ, 0, 0)` to a circle with corners at
the two points `(±1, 0, 0, 0)`.

* `continuous_bend`: it is joined to the identity by the homeomorphisms `bend t`.
* `not_exists_smooth_bend`: no homeomorphism of the three-sphere under which the smooth oriented
  charts of source and target correspond takes the great circle to the bent one.
-/

noncomputable section

open Set Topology Metric unitInterval
open scoped Manifold ContDiff

namespace ComplementaryLemmas.BentCircle

open ThreeSphere

/-! ### The bending of the three-sphere -/

/-- The shear `x ↦ (x₀, x₁, x₂ + t |x₁|, x₃)` of `ℝ⁴`. -/
def shear (t : ℝ) (x : E4) : E4 := !₂[x 0, x 1, x 2 + t * |x 1|, x 3]

theorem shear_zero (x : E4) : shear 0 x = x := by
  ext i
  fin_cases i <;> simp [shear]

theorem shear_neg_shear (t : ℝ) (x : E4) : shear (-t) (shear t x) = x := by
  ext i
  fin_cases i <;> simp [shear]

theorem shear_smul (t : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : E4) : shear t (c • x) = c • shear t x := by
  ext i
  fin_cases i
  · simp [shear]
  · simp [shear]
  · simp only [shear, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    show c * x 2 + t * (c * |x 1|) = c * (x 2 + t * |x 1|)
    ring
  · simp [shear]

theorem shear_ne_zero (t : ℝ) {x : E4} (hx : x ≠ 0) : shear t x ≠ 0 := fun h => hx (by
  have h1 := shear_neg_shear t x
  rw [h] at h1
  rw [← h1]
  ext i
  fin_cases i <;> simp [shear])

theorem continuous_shear : Continuous fun p : ℝ × E4 => shear p.1 p.2 := by
  have h : ∀ i : Fin 4, Continuous fun p : ℝ × E4 => p.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (h 2).add (continuous_fst.mul (h 1).abs)
  · exact h 3

/-- The shear, divided by its norm, as a map of the three-sphere. -/
def bendFun (t : ℝ) (x : S3) : S3 :=
  ⟨‖shear t x‖⁻¹ • shear t x, normalize_mem _ (shear_ne_zero t (ne_zero_of_mem_unit_sphere x))⟩

theorem continuous_bendFun : Continuous fun p : ℝ × S3 => bendFun p.1 p.2 := by
  have h : Continuous fun p : ℝ × S3 => shear p.1 p.2 :=
    continuous_shear.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact ((h.norm.inv₀ fun p => norm_ne_zero_iff.2
    (shear_ne_zero p.1 (ne_zero_of_mem_unit_sphere p.2))).smul h).subtype_mk _

theorem continuous_bendFun_left (t : ℝ) : Continuous (bendFun t) :=
  Continuous.comp (g := fun p : ℝ × S3 => bendFun p.1 p.2) (f := fun x : S3 => (t, x))
    continuous_bendFun (Continuous.prodMk_right t)

theorem bendFun_neg_bendFun (t : ℝ) (x : S3) : bendFun (-t) (bendFun t x) = x := by
  have hx : shear t (x : E4) ≠ 0 := shear_ne_zero t (ne_zero_of_mem_unit_sphere x)
  have hn : 0 < ‖shear t (x : E4)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h1 : shear (-t) (bendFun t x : E4) = ‖shear t (x : E4)‖⁻¹ • (x : E4) := by
    show shear (-t) (‖shear t (x : E4)‖⁻¹ • shear t (x : E4)) = _
    rw [shear_smul _ hn.le, shear_neg_shear]
  apply Subtype.ext
  show ‖shear (-t) (bendFun t x : E4)‖⁻¹ • shear (-t) (bendFun t x : E4) = x
  rw [h1, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_of_nonneg hn.le, smul_smul,
    inv_mul_cancel₀ hn.ne', one_smul]

/-- The bending of the three-sphere: the shear `x ↦ (x₀, x₁, x₂ + t |x₁|, x₃)`, divided by its norm,
is a homeomorphism. -/
def bend (t : ℝ) : S3 ≃ₜ S3 where
  toFun := bendFun t
  invFun := bendFun (-t)
  left_inv := bendFun_neg_bendFun t
  right_inv x := by
    have h := bendFun_neg_bendFun (-t) x
    rwa [neg_neg] at h
  continuous_toFun := continuous_bendFun_left t
  continuous_invFun := continuous_bendFun_left (-t)

theorem coe_bend (t : ℝ) (x : S3) :
    (bend t x : E4) = ‖shear t (x : E4)‖⁻¹ • shear t (x : E4) := rfl

theorem bend_zero (x : S3) : bend 0 x = x := by
  apply Subtype.ext
  rw [coe_bend, shear_zero, norm_eq_of_mem_sphere x, inv_one, one_smul]

theorem continuous_bend : Continuous fun p : I × S3 => bend (p.1 : ℝ) p.2 :=
  Continuous.comp (g := fun p : ℝ × S3 => bendFun p.1 p.2)
    (f := fun p : I × S3 => ((p.1 : ℝ), p.2)) continuous_bendFun (by fun_prop)

/-! ### The corner -/

/-- The derivative of a smooth map into the three-sphere, seen in `ℝ⁴`, is the derivative read in a
chart followed by the inclusion of the tangent space. -/
theorem hasFDerivAt_coe {T : ℝ × ℝ × ℝ → S3} {p : ℝ × ℝ × ℝ}
    (hT : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ T p) :
    HasFDerivAt (fun q => (T q : E4))
      ((J (T p)).comp (fderiv ℝ (fun q => extChartAt (𝓡 3) (T p) (T q)) p)) p := by
  set x := T p with hx
  have hT' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) T p := hT.mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) (extChartAt (𝓡 3) x) (T p) :=
    mdifferentiableAt_extChartAt (mem_chart_source E3 x)
  have hd : DifferentiableAt ℝ (fun q => extChartAt (𝓡 3) x (T q)) p :=
    (hchart.comp p hT').differentiableAt
  have hG : HasFDerivAt (G x) (fderiv ℝ (G x) (extChartAt (𝓡 3) x (T p)))
      (extChartAt (𝓡 3) x (T p)) :=
    (((G_contDiff x).differentiable (by norm_num)) _).hasFDerivAt
  have h := hG.comp p hd.hasFDerivAt
  rw [J_eq]
  refine h.congr_of_eventuallyEq ?_
  have hmem : T ⁻¹' (extChartAt (𝓡 3) x).source ∈ 𝓝 p :=
    hT.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source x))
  filter_upwards [hmem] with q hq
  simp only [Function.comp, G]
  rw [(extChartAt (𝓡 3) x).left_inv hq]

/-- A function with a derivative at `0` that vanishes on `[0, ε]` has derivative `0` there. -/
theorem eq_zero_of_hasDerivAt {f : ℝ → ℝ} {f' ε : ℝ} (hε : 0 < ε) (hf : HasDerivAt f f' 0)
    (h : ∀ θ ∈ Icc 0 ε, f θ = 0) : f' = 0 := by
  have h1 : HasDerivWithinAt f f' (Icc 0 ε) 0 := hf.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Icc 0 ε) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 ε) (0 : ℝ)).congr h (h 0 ⟨le_rfl, hε.le⟩)
  exact (uniqueDiffOn_Icc hε 0 ⟨le_rfl, hε.le⟩).eq_deriv _ h1 h2

/-- The chart `cubeChart` takes the curve `(0, 2rθ, 4 sin θ)`, `0 ≤ θ ≤ 1/4`, to an arc of the bent
circle, for `r = 1` and for `r = -1`. -/
theorem Tf_eq_bend {K : Circle → S3}
    (hK : ∀ z : Circle, (K z : E4) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]) {r : ℝ}
    (hr : r = 1 ∨ r = -1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (1 / 4)) :
    Tf (0, 2 * (r * θ), 4 * Real.sin θ) = bend 1 (K (Circle.exp (r * θ))) := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith [hθ.2, Real.pi_gt_three])
  have habs : |Real.sin (r * θ)| = Real.sin θ := by
    rcases hr with rfl | rfl
    · rw [one_mul, abs_of_nonneg hs]
    · rw [neg_one_mul, Real.sin_neg, abs_neg, abs_of_nonneg hs]
  have hN : Nf (0, 2 * (r * θ), 4 * Real.sin θ) = shear 1 (K (Circle.exp (r * θ)) : E4) := by
    rw [hK, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ext i
    fin_cases i
    · show Real.cos (2 * (r * θ) / 2) = Real.cos (r * θ)
      rw [mul_div_cancel_left₀ _ two_ne_zero]
    · show Real.sin (2 * (r * θ) / 2) = Real.sin (r * θ)
      rw [mul_div_cancel_left₀ _ two_ne_zero]
    · show 4 * Real.sin θ / 4 = 0 + 1 * |Real.sin (r * θ)|
      rw [habs]
      ring
    · show (0 : ℝ) / 4 = 0
      exact zero_div 4
  apply Subtype.ext
  show ‖Nf _‖⁻¹ • Nf _ = _
  rw [hN, coe_bend]

/-- **Smooth maps see the corners.**  No homeomorphism of the three-sphere under which the smooth
oriented charts correspond takes the great circle `K` to the bent circle `bend 1 ∘ K`, whatever the
change of parameter.  At the corner `(1, 0, 0, 0)` the derivative of its inverse would take two
independent vectors to the tangent line of the great circle. -/
theorem not_exists_smooth_bend {K : Circle → S3}
    (hK : ∀ z : Circle, (K z : E4) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]) :
    ¬ ∃ h : S3 ≃ₜ S3, (∀ β : C(SkeinCube, S3), β ∈ SkeinCube.orientedCharts orientation ↔
        (h : C(S3, S3)).comp β ∈ SkeinCube.orientedCharts orientation) ∧
      ∃ ψ : Circle ≃ₜ Circle, ∀ z, h (K z) = bend 1 (K (ψ z)) := by
  rintro ⟨h, hsm, ψ, hψ⟩
  obtain ⟨-, U, T, hU, hmem, hTs, -, hder, hβT⟩ :=
    (hsm ((h.symm : C(S3, S3)).comp cubeChart)).2 (by
      have h1 : (h : C(S3, S3)).comp ((h.symm : C(S3, S3)).comp cubeChart) = cubeChart :=
        ContinuousMap.ext fun p => h.apply_symm_apply _
      rw [h1]
      exact cubeChart_mem_orientedCharts)
  have hT : ∀ p : SkeinCube, T p.1 = h.symm (Tf p.1) := fun p => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := p.2
    exact (hβT (⟨p.1.1, h1, h4⟩, ⟨p.1.2.1, h2, h5⟩, ⟨p.1.2.2, h3, h6⟩)).symm
  have h0U : (0 : ℝ × ℝ × ℝ) ∈ U :=
    hmem (⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩,
      ⟨0, by norm_num, by norm_num⟩)
  obtain ⟨e, he, -⟩ := hder 0 h0U
  have hF := hasFDerivAt_coe (hTs.contMDiffAt (hU.mem_nhds h0U))
  rw [← he] at hF
  set L : ℝ × ℝ × ℝ →L[ℝ] E4 := (J (T 0)).comp (e : (ℝ × ℝ × ℝ) →L[ℝ] E3) with hL
  have hLinj : ∀ v, L v = 0 → v = 0 := fun v hv =>
    e.injective (J_injective (T 0) (by rw [map_zero, map_zero]; exact hv))
  -- the points of the two arcs go to the great circle
  have hpt : ∀ r : ℝ, r = 1 ∨ r = -1 → ∀ θ ∈ Icc (0 : ℝ) (1 / 4),
      T (0, 2 * (r * θ), 4 * Real.sin θ) = K (ψ.symm (Circle.exp (r * θ))) := by
    intro r hr θ hθ
    have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (by linarith [hθ.2, Real.pi_gt_three])
    have hs1 : Real.sin θ ≤ θ := Real.sin_le hθ.1
    have hrθ : |r * θ| ≤ 1 / 4 := by
      rcases hr with rfl | rfl
      · rw [one_mul, abs_of_nonneg hθ.1]
        exact hθ.2
      · rw [neg_one_mul, abs_neg, abs_of_nonneg hθ.1]
        exact hθ.2
    obtain ⟨h1, h2⟩ := abs_le.1 hrθ
    have hc : ((0, 2 * (r * θ), 4 * Real.sin θ) : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_one, Prod.snd_one] <;>
        linarith [hθ.1, hθ.2]
    rw [hT ⟨_, hc⟩, Tf_eq_bend hK hr hθ, Homeomorph.symm_apply_eq, hψ, ψ.apply_symm_apply]
  -- so the derivative takes both tangent vectors into the plane of the great circle
  have hzero : ∀ r : ℝ, r = 1 ∨ r = -1 → ∀ i : Fin 4, i = 2 ∨ i = 3 →
      L (0, 2 * r, 4) i = 0 := by
    intro r hr i hi
    have hγ : HasDerivAt (fun θ : ℝ => ((0 : ℝ), 2 * (r * θ), 4 * Real.sin θ)) (0, 2 * r, 4) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ => 2 * (r * θ)) (2 * r) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_mul 2
      have h2 : HasDerivAt (fun θ : ℝ => 4 * Real.sin θ) 4 0 := by
        simpa using (Real.hasDerivAt_sin 0).const_mul 4
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (h1.prodMk h2)
    have hγ0 : ((0 : ℝ), 2 * (r * (0 : ℝ)), 4 * Real.sin 0) = (0 : ℝ × ℝ × ℝ) := by
      simp only [mul_zero, Real.sin_zero]
      rfl
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ0 ▸ hF) hγ
    have h4 := (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    refine eq_zero_of_hasDerivAt (ε := 1 / 4) (by norm_num) h4 fun θ hθ => ?_
    show (T (0, 2 * (r * θ), 4 * Real.sin θ) : E4) i = 0
    rw [hpt r hr θ hθ, hK]
    rcases hi with rfl | rfl <;> rfl
  -- the two images are tangent to the great circle at one point, hence proportional
  have hT0 : T 0 = K (ψ.symm 1) := by
    have h1 : T (0, 0, 0) = K (ψ.symm 1) := by
      simpa using hpt 1 (.inl rfl) 0 ⟨le_rfl, by norm_num⟩
    exact h1
  have horth : ∀ v, (T 0 : E4) 0 * L v 0 + (T 0 : E4) 1 * L v 1 = 0 := fun v => by
    have h1 : inner ℝ (T 0 : E4) (L v) = 0 := J_range (T 0) (e v)
    rw [PiLp.inner_apply, Fin.sum_univ_four] at h1
    have h2 : (T 0 : E4) 2 = 0 := by rw [hT0, hK]; rfl
    have h3 : (T 0 : E4) 3 = 0 := by rw [hT0, hK]; rfl
    simpa [h2, h3, mul_comm] using h1
  have hnorm : (T 0 : E4) 0 ^ 2 + (T 0 : E4) 1 ^ 2 = 1 := by
    rw [hT0, hK]
    have h1 := Circle.normSq_coe (ψ.symm 1)
    rw [Complex.normSq_apply] at h1
    show (((ψ.symm 1 : Circle) : ℂ).re) ^ 2 + (((ψ.symm 1 : Circle) : ℂ).im) ^ 2 = 1
    nlinarith [h1]
  generalize (T 0 : E4) 0 = a at horth hnorm
  generalize (T 0 : E4) 1 = b at horth hnorm
  have hspan : ∀ r : ℝ, r = 1 ∨ r = -1 → ∃ l : ℝ, L (0, 2 * r, 4) = l • (!₂[-b, a, 0, 0] : E4) := by
    intro r hr
    refine ⟨-b * L (0, 2 * r, 4) 0 + a * L (0, 2 * r, 4) 1, ?_⟩
    have h1 := horth (0, 2 * r, 4)
    ext i
    fin_cases i
    · show L (0, 2 * r, 4) 0 = (-b * L (0, 2 * r, 4) 0 + a * L (0, 2 * r, 4) 1) * -b
      linear_combination -L (0, 2 * r, 4) 0 * hnorm + a * h1
    · show L (0, 2 * r, 4) 1 = (-b * L (0, 2 * r, 4) 0 + a * L (0, 2 * r, 4) 1) * a
      linear_combination -L (0, 2 * r, 4) 1 * hnorm + b * h1
    · show L (0, 2 * r, 4) 2 = _ * 0
      rw [mul_zero, hzero r hr 2 (.inl rfl)]
    · show L (0, 2 * r, 4) 3 = _ * 0
      rw [mul_zero, hzero r hr 3 (.inr rfl)]
  obtain ⟨l, hl⟩ := hspan 1 (.inl rfl)
  obtain ⟨l', hl'⟩ := hspan (-1) (.inr rfl)
  have h1 := hLinj (l' • (0, 2 * 1, 4) - l • (0, 2 * -1, 4)) (by
    rw [map_sub, map_smul, map_smul, hl, hl', smul_smul, smul_smul, mul_comm, sub_self])
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h1
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h1
  simp at h2 h3
  have h4 : l = 0 := by linarith
  have h5 := hLinj (0, 2 * 1, 4) (by rw [hl, h4, zero_smul])
  have h6 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h5
  norm_num at h6

end ComplementaryLemmas.BentCircle

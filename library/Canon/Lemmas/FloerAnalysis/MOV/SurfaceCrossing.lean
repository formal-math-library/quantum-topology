/-
Two circles crossing at a point of a Heegaard surface.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceBall
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold3.Heegaard
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two circles crossing at a point of a Heegaard surface

In a ball of the three-manifold that meets the two handlebodies of a splitting in the two half
spaces, the circles of unit radius touching the two axes of the horizontal plane at its origin
give two circles of the surface that cross with sign one, and their velocities are the images of
`1` and `i`.

## Main results

* `FloerAnalysis.MOV.exists_planeLift`: the plane of the ball read on the surface.
* `FloerAnalysis.MOV.exists_isHeegaardCrossing_of_ball`: the two circles.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.MOV

/-- A point of the open interval of half width one half, increasing with the point of the line. -/
private def squeeze (x : ℝ) : ℝ := Real.arctan x / 4

/-- The rise of the unit circle over its tangent at the lowest point. -/
private def rise (s : ℝ) : ℝ := 1 - √(1 - s ^ 2)

/-- Space straightened along two circles touching the first two axes. -/
private def crossCoord (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[squeeze (v 0) + rise (squeeze (v 1)), rise (squeeze (v 0)) + squeeze (v 1), v 2]

private theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 / 2 := by
  rw [squeeze, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have h3 : |Real.arctan x| < π / 2 := abs_lt.2 ⟨by linarith, h1⟩
  linarith [Real.pi_lt_four]

private theorem squeeze_zero : squeeze 0 = 0 := by simp [squeeze]

private theorem four_fifths_lt_sqrt (x : ℝ) : 4 / 5 < √(1 - squeeze x ^ 2) := by
  rw [Real.lt_sqrt (by norm_num)]
  have h := abs_squeeze_lt x
  nlinarith [sq_abs (squeeze x), abs_nonneg (squeeze x)]

private theorem squeeze_injective : Injective squeeze := fun x y h =>
  Real.arctan_injective (by simp only [squeeze] at h; linarith)

private theorem mul_arcsin_squeeze_nonneg (x : ℝ) : 0 ≤ x * Real.arcsin (squeeze x) := by
  rcases le_total 0 x with hx | hx
  · refine mul_nonneg hx (Real.arcsin_nonneg.2 ?_)
    exact div_nonneg (Real.arctan_zero.symm.trans_le (Real.arctan_mono hx)) (by norm_num)
  · refine mul_nonneg_of_nonpos_of_nonpos hx (Real.arcsin_nonpos.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg
      ((Real.arctan_mono hx).trans_eq Real.arctan_zero) (by norm_num)

private theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := Real.contDiff_arctan.div_const 4

private theorem contDiff_rise_squeeze : ContDiff ℝ ∞ fun x => rise (squeeze x) :=
  contDiff_const.sub ((contDiff_const.sub (contDiff_squeeze.pow 2)).sqrt fun x h =>
    absurd (four_fifths_lt_sqrt x) (by rw [Real.sqrt_eq_zero'.2 h.le]; norm_num))

private theorem contDiff_crossCoord : ContDiff ℝ ∞ crossCoord := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (contDiff_squeeze.comp (h 0)).add (contDiff_rise_squeeze.comp (h 1))
  · exact (contDiff_rise_squeeze.comp (h 0)).add (contDiff_squeeze.comp (h 1))
  · exact h 2

private theorem abs_rise_sub_le (x y : ℝ) :
    |rise (squeeze x) - rise (squeeze y)| ≤ 5 / 8 * |squeeze x - squeeze y| := by
  set a := squeeze x
  set b := squeeze y
  have ha : 4 / 5 < √(1 - a ^ 2) := four_fifths_lt_sqrt x
  have hb : 4 / 5 < √(1 - b ^ 2) := four_fifths_lt_sqrt y
  have hA : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
    Real.sq_sqrt (by nlinarith [abs_squeeze_lt x, sq_abs a, abs_nonneg a])
  have hB : √(1 - b ^ 2) ^ 2 = 1 - b ^ 2 :=
    Real.sq_sqrt (by nlinarith [abs_squeeze_lt y, sq_abs b, abs_nonneg b])
  have key : (rise a - rise b) * (√(1 - a ^ 2) + √(1 - b ^ 2)) = (a - b) * (a + b) := by
    simp only [rise]
    linear_combination hB - hA
  have h1 : |rise a - rise b| * (√(1 - a ^ 2) + √(1 - b ^ 2)) = |a - b| * |a + b| := by
    rw [← abs_mul, ← key, abs_mul, abs_of_pos (by linarith : 0 < √(1 - a ^ 2) + √(1 - b ^ 2))]
  have h2 : |a + b| ≤ 1 := (abs_add_le a b).trans (by linarith [abs_squeeze_lt x, abs_squeeze_lt y])
  nlinarith [abs_nonneg (rise a - rise b), abs_nonneg (a - b), abs_nonneg (a + b)]

private theorem crossCoord_injective : Injective crossCoord := by
  intro v w h
  have h0 : squeeze (v 0) + rise (squeeze (v 1)) = squeeze (w 0) + rise (squeeze (w 1)) := by
    simpa [crossCoord] using congrArg (· 0) h
  have h1 : rise (squeeze (v 0)) + squeeze (v 1) = rise (squeeze (w 0)) + squeeze (w 1) := by
    simpa [crossCoord] using congrArg (· 1) h
  have h2 : v 2 = w 2 := by simpa [crossCoord] using congrArg (· 2) h
  have e1 := abs_rise_sub_le (v 1) (w 1)
  have e0 := abs_rise_sub_le (v 0) (w 0)
  rw [show rise (squeeze (v 1)) - rise (squeeze (w 1)) = -(squeeze (v 0) - squeeze (w 0)) by
    linarith, abs_neg] at e1
  rw [show rise (squeeze (v 0)) - rise (squeeze (w 0)) = -(squeeze (v 1) - squeeze (w 1)) by
    linarith, abs_neg] at e0
  have a0 : |squeeze (v 0) - squeeze (w 0)| = 0 :=
    le_antisymm (by linarith [abs_nonneg (squeeze (v 0) - squeeze (w 0))]) (abs_nonneg _)
  have a1 : |squeeze (v 1) - squeeze (w 1)| = 0 :=
    le_antisymm (by linarith [abs_nonneg (squeeze (v 1) - squeeze (w 1))]) (abs_nonneg _)
  ext i
  fin_cases i
  · exact squeeze_injective (sub_eq_zero.1 (abs_eq_zero.1 a0))
  · exact squeeze_injective (sub_eq_zero.1 (abs_eq_zero.1 a1))
  · exact h2

private theorem hasDerivAt_squeeze (x : ℝ) :
    HasDerivAt squeeze (1 / (1 + x ^ 2) / 4) x :=
  (Real.hasDerivAt_arctan x).div_const 4

private theorem exists_deriv_rise_squeeze (x : ℝ) :
    ∃ d : ℝ, |d| < 1 ∧ HasDerivAt (fun x => rise (squeeze x)) (d * (1 / (1 + x ^ 2) / 4)) x := by
  have hs : 4 / 5 < √(1 - squeeze x ^ 2) := four_fifths_lt_sqrt x
  refine ⟨squeeze x / √(1 - squeeze x ^ 2), ?_, ?_⟩
  · rw [abs_div, abs_of_pos (by linarith : 0 < √(1 - squeeze x ^ 2)), div_lt_one (by linarith)]
    linarith [abs_squeeze_lt x]
  · have hne : 1 - squeeze x ^ 2 ≠ 0 := fun h => by
      rw [h, Real.sqrt_zero] at hs; norm_num at hs
    refine (((hasDerivAt_squeeze x).pow 2).const_sub 1 |>.sqrt hne |>.const_sub 1).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring

private theorem preserves_crossCoord :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) crossCoord := by
  intro v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ crossCoord v with hD
  have hd : HasFDerivAt crossCoord D v :=
    (contDiff_crossCoord.differentiable (by simp) v).hasFDerivAt
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun w => crossCoord w i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp D) v := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp v hd
  obtain ⟨d0, hd0, hr0⟩ := exists_deriv_rise_squeeze (v 0)
  obtain ⟨d1, hd1, hr1⟩ := exists_deriv_rise_squeeze (v 1)
  have hp : ∀ i : Fin 3, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => w i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have c0 := (hproj 0).unique <| HasFDerivAt.congr_of_eventuallyEq
    (((hasDerivAt_squeeze (v 0)).comp_hasFDerivAt v (hp 0)).add (hr1.comp_hasFDerivAt v (hp 1)))
    (Eventually.of_forall fun w => by simp [crossCoord])
  have c1 := (hproj 1).unique <| HasFDerivAt.congr_of_eventuallyEq
    ((hr0.comp_hasFDerivAt v (hp 0)).add ((hasDerivAt_squeeze (v 1)).comp_hasFDerivAt v (hp 1)))
    (Eventually.of_forall fun w => by simp [crossCoord])
  have c2 := (hproj 2).unique <| (hp 2).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by simp [crossCoord])
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  have e : ∀ i j : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      (fun j => D (EuclideanSpace.single j (1 : ℝ))) i j = D (EuclideanSpace.single j 1) i :=
    fun i j => by simp [Module.Basis.toMatrix_apply]
  have f0 : ∀ u, D u 0 = _ := fun u => DFunLike.congr_fun c0 u
  have f1 : ∀ u, D u 1 = _ := fun u => DFunLike.congr_fun c1 u
  have f2 : ∀ u, D u 2 = _ := fun u => DFunLike.congr_fun c2 u
  simp only [e, f0, f1, f2]
  simp only [add_apply, smul_apply, PiLp.proj_apply,
    PiLp.single_apply, smul_eq_mul]
  simp only [if_true, Fin.reduceEq, if_false, mul_one, mul_zero, add_zero, zero_add, zero_mul,
    sub_zero]
  have hlt : d1 * d0 < 1 :=
    lt_of_le_of_lt (le_abs_self _) ((abs_mul d1 d0).trans_lt
      (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hd1 hd0.le))
  have p0 : 0 < 1 / (1 + v 0 ^ 2) / 4 := by positivity
  have p1 : 0 < 1 / (1 + v 1 ^ 2) / 4 := by positivity
  nlinarith [mul_pos (mul_pos p0 p1) (sub_pos.2 hlt)]

/-- The inclusion of the complex line as the horizontal plane. -/
def plane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

theorem plane_apply (w : ℂ) : plane w = !₂[w.re, w.im, 0] := by
  ext i
  fin_cases i <;> simp [plane]

theorem plane_injective : Injective plane := fun a b h => by
  rw [plane_apply, plane_apply] at h
  exact Complex.ext (by simpa using congrArg (· 0) h) (by simpa using congrArg (· 1) h)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of a closed curve that runs along a curve of the plane read in a map. -/
private theorem velocity_eq {κ : ℂ → S} (hκ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0)
    {c : Circle → S} {γ : ℝ → ℂ} {a : ℂ} (hγ : HasDerivAt γ a 0) (hγ0 : γ 0 = 0)
    (hc : ∀ θ, c (Circle.exp θ) = κ (γ θ)) :
    HeegaardFloer.velocity c 1 = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 a := by
  have h := hκ.hasMFDerivAt.2
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0
  simp only [writtenInExtChartAt, mfld_simps] at h
  have h2 : HasFDerivAt (chartAt ℂ (κ 0) ∘ κ) L 0 := hasFDerivWithinAt_univ.1 h
  rw [← hγ0] at h2
  have h' := h2.comp_hasDerivAt (0 : ℝ) hγ
  have h1 : c 1 = κ 0 := by rw [← Circle.exp_zero, hc, hγ0]
  rw [HeegaardFloer.velocity, h1]
  simp only [one_mul, hc]
  have h3 := h'.deriv
  rw [hγ0] at h3
  exact h3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
  {H₁ H₂ : Set M} {ι : S → M}

/-- A ball that meets the two handlebodies in the two half spaces has its plane on the surface,
as the image of a map that is regular at the origin. -/
theorem exists_planeLift (h : HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψ1 : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) (hψ2 : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) :
    ∃ κ : ℂ → S, ι ∘ κ = ψ ∘ plane ∧ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 ∧
      ∀ w : ℂ, w ≠ 0 → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ) w ≠ 0 := by
  have hex : ∀ w : ℂ, ∃ p, ι p = ψ (plane w) := fun w => h.range_eq.ge
    ⟨(hψ1 _).2 (by rw [plane_apply]; simp), (hψ2 _).2 (by rw [plane_apply]; simp)⟩
  choose κ hκ using hex
  have hκeq : ι ∘ κ = ψ ∘ plane := funext hκ
  have : CompactSpace S := ⟨by
    rw [h.isEmbedding.isCompact_iff, image_univ, h.range_eq]
    exact h.isHeegaardSplitting.isCompact_fst.inter_right h.isHeegaardSplitting.isClosed_snd⟩
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h.contMDiff h.isEmbedding.injective
      h.injective_mfderiv
  have hκs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ :=
    contMDiff_of_smoothEmbedding_comp hemb (hκeq ▸ hψ.contMDiff.comp plane.contDiff.contMDiff)
  refine ⟨κ, hκeq, hκs.mdifferentiable (by simp) 0, fun w hw h0 => ?_⟩
  have e1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (0 : ℂ) (h.contMDiff.mdifferentiable (by simp) (κ 0))
    (hκs.mdifferentiable (by simp) 0) w
  have e2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (g := ψ)
    (f := (plane : ℂ → EuclideanSpace ℝ (Fin 3))) (0 : ℂ) (hψ.contMDiff.mdifferentiable (by simp) _)
    plane.differentiableAt.mdifferentiableAt w
  rw [hκeq] at e1
  rw [e1, h0, map_zero] at e2
  have := (map_eq_zero_iff _ ((hψ _).mfderivToContinuousLinearEquiv (by simp)).injective).1 e2.symm
  rw [mfderiv_eq_fderiv, plane.fderiv] at this
  exact hw (plane_injective (this.trans plane.map_zero.symm))

/-- The two circles of unit radius touching the axes of the plane of a ball at its origin, read on
the surface: they cross there with sign one, and their velocities are the images of `1` and
`i`. -/
theorem exists_isHeegaardCrossing_of_ball
    (h : HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψi : Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    (hψ1 : ∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) (hψ2 : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2)
    {κ : ℂ → S} (hκeq : ι ∘ κ = ψ ∘ plane) (hκd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0) :
    ∃ c c' : Circle → S,
      HeegaardFloer.velocity c 1 = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ) (1 : ℂ) ∧
      HeegaardFloer.velocity c' 1 = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ) Complex.I ∧
      Manifold3.IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ c') 1 1 1 := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0
  have hκ : ∀ w, ι (κ w) = ψ (plane w) := congrFun hκeq
  have hκc : Continuous κ := h.isEmbedding.continuous_iff.2
    (hκeq ▸ hψ.contMDiff.continuous.comp plane.continuous)
  have hκinj : Injective κ := fun a b hab =>
    plane_injective (hψi (by rw [← hκ, ← hκ, hab]))
  -- two circles through the point
  set c : Circle → S := fun u => κ (((u : ℂ).im : ℂ) + ((1 - (u : ℂ).re : ℝ) : ℂ) * Complex.I)
    with hc
  set c' : Circle → S := fun u => κ (((1 - (u : ℂ).re : ℝ) : ℂ) + ((u : ℂ).im : ℂ) * Complex.I)
    with hc'
  have hcemb : ∀ φ : Circle → ℂ, Continuous φ → Injective φ →
      Topology.IsEmbedding (ι ∘ κ ∘ φ) := fun φ hφ hφi =>
    ((h.contMDiff.continuous.comp (hκc.comp hφ)).isClosedEmbedding
      (h.isEmbedding.injective.comp (hκinj.comp hφi))).isEmbedding
  have hsub : ∀ φ : Circle → S, range (ι ∘ φ) ⊆ H₁ ∩ H₂ := fun φ =>
    (range_comp_subset_range _ _).trans h.range_eq.le
  have hcos : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hsin : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hsign : Manifold3.IsHeegaardCrossing o H₁ H₂
      (ι ∘ c) (ι ∘ c') 1 1 1 := by
    refine ⟨⟨inferInstance, g, h.isHeegaardSplitting⟩,
      hcemb _ (by fun_prop) ?_, hcemb _ (by fun_prop) ?_, hsub c, hsub c', ψ ∘ crossCoord,
      hψ.contMDiff.comp contDiff_crossCoord.contMDiff, hψi.comp crossCoord_injective,
      hψo.comp preserves_crossCoord (hψ.contMDiff.mdifferentiable (by simp))
        (contDiff_crossCoord.contMDiff.mdifferentiable (n := ∞) (by simp)),
      ?_, ?_, fun u => ?_, fun u => ?_, fun t => ?_, fun t => ?_⟩
    · intro a b hab
      have := congrArg Complex.re hab
      have := congrArg Complex.im hab
      simp at *
      exact Circle.ext (Complex.ext (by linarith) (by linarith))
    · intro a b hab
      have := congrArg Complex.re hab
      have := congrArg Complex.im hab
      simp at *
      exact Circle.ext (Complex.ext (by linarith) (by linarith))
    · simp [hc, hκ, crossCoord, squeeze_zero, rise, plane_apply]
    · simp [hc', hκ, crossCoord, squeeze_zero, rise, plane_apply]
    · rw [comp_apply, hψ1]; simp [crossCoord]
    · rw [comp_apply, hψ2]; simp [crossCoord]
    · refine ⟨Real.arcsin (squeeze t), ?_, mul_arcsin_squeeze_nonneg t, ?_⟩
      · exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_le_arcsin (squeeze t), Real.pi_pos],
          by linarith [Real.arcsin_le_pi_div_two (squeeze t), Real.pi_pos]⟩
      · have hb := abs_lt.1 (abs_squeeze_lt t)
        simp only [hc, comp_apply, one_mul, hκ, hcos, hsin, Real.cos_arcsin,
          Real.sin_arcsin (by linarith : -1 ≤ squeeze t) (by linarith : squeeze t ≤ 1)]
        congr 1
        rw [plane_apply]
        ext i
        fin_cases i <;> simp [crossCoord, squeeze_zero, rise]
    · refine ⟨Real.arcsin (squeeze t), ?_, by simpa using mul_arcsin_squeeze_nonneg t, ?_⟩
      · exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_le_arcsin (squeeze t), Real.pi_pos],
          by linarith [Real.arcsin_le_pi_div_two (squeeze t), Real.pi_pos]⟩
      · have hb := abs_lt.1 (abs_squeeze_lt t)
        simp only [hc', comp_apply, one_mul, hκ, hcos, hsin, Real.cos_arcsin,
          Real.sin_arcsin (by linarith : -1 ≤ squeeze t) (by linarith : squeeze t ≤ 1)]
        congr 1
        rw [plane_apply]
        ext i
        fin_cases i <;> simp [crossCoord, squeeze_zero, rise]
  -- their velocities are a positive frame
  have hvel : HeegaardFloer.velocity c 1 = L 1 := by
    refine velocity_eq hκd (γ := fun θ => (Real.sin θ : ℂ) + ((1 - Real.cos θ : ℝ) : ℂ) * Complex.I)
      ?_ (by simp) fun θ => by simp only [hc, hcos, hsin]
    exact ((Real.hasDerivAt_sin 0).ofReal_comp.add
      (((Real.hasDerivAt_cos 0).const_sub 1).ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
  have hvel' : HeegaardFloer.velocity c' 1 = L Complex.I := by
    refine velocity_eq hκd (γ := fun θ => ((1 - Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I)
      ?_ (by simp) fun θ => by simp only [hc', hcos, hsin]
    exact (((Real.hasDerivAt_cos 0).const_sub 1).ofReal_comp.add
      ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
  exact ⟨c, c', hvel, hvel', hsign⟩

end FloerAnalysis.MOV

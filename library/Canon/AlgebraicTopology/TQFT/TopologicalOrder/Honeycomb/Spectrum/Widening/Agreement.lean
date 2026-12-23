import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

namespace HoneycombSpectrumAgreement

open Complex Matrix

/-- In the regime of the source (`i Ã(q)` Hermitian, no zero eigenvalue) the Fourier component
`P̃(q) = (1 - sgn(i Ã(q)))/2` of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` is an orthogonal projector:
Hermitian and idempotent.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem fourierSpectralProjector_isHermitian_isIdempotentElem {G Λ : Type*} [AddCommGroup G]
    [Fintype Λ] [DecidableEq Λ] (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ)
    (hH : (I • blochTransform A χ).IsHermitian) (hdet : (I • blochTransform A χ).det ≠ 0) :
    (fourierSpectralProjector A χ).IsHermitian ∧
      IsIdempotentElem (fourierSpectralProjector A χ) := by
  have hsa : IsSelfAdjoint (I • blochTransform A χ) := hH
  have hu : IsUnit (I • blochTransform A χ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h0 : (0 : ℝ) ∉ spectrum ℝ (I • blochTransform A χ) := spectrum.zero_notMem_iff ℝ |>.mpr hu
  have hcont : ContinuousOn Real.sign (spectrum ℝ (I • blochTransform A χ)) :=
    Matrix.finite_real_spectrum.continuousOn _
  have hS : IsSelfAdjoint (cfc Real.sign (I • blochTransform A χ)) :=
    cfc_predicate Real.sign (I • blochTransform A χ)
  have hS2 : cfc Real.sign (I • blochTransform A χ) * cfc Real.sign (I • blochTransform A χ) =
      1 := by
    rw [← cfc_mul Real.sign Real.sign (I • blochTransform A χ) hcont hcont]
    have hspec : (spectrum ℝ (I • blochTransform A χ)).EqOn (fun x => Real.sign x * Real.sign x)
        1 := by
      intro x hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      rcases lt_or_gt_of_ne hx0 with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
    rw [cfc_congr hspec, cfc_one ℝ _ hsa]
  constructor
  · rw [IsHermitian, fourierSpectralProjector, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_one, ← star_eq_conjTranspose, hS.star_eq]
    congr 1
    simp
  · rw [IsIdempotentElem, fourierSpectralProjector, smul_mul_smul_comm, sub_mul, mul_sub,
      mul_sub, hS2, one_mul, mul_one, one_mul]
    rw [show (1 : Matrix Λ Λ ℂ) - cfc Real.sign (I • blochTransform A χ) -
        (cfc Real.sign (I • blochTransform A χ) - 1) =
        (2 : ℂ) • (1 - cfc Real.sign (I • blochTransform A χ)) by
      rw [two_smul]; abel, smul_smul]
    norm_num

/-- For every real `m`, `blochVector` of `(1 + m · σ)/2` is `m`, with
`σ = (σˣ, σʸ, σᶻ)` and `σᶻ = diag(1, -1)`: index `0` of `Fin 2` is the `+1` eigenvector of `σᶻ`.
This agrees with the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem blochVector_half_one_add_pauli (m : Fin 3 → ℝ) (k : Fin 3) :
    blochVector ((1 / 2 : ℂ) • (1 + ∑ j : Fin 3, ((m j : ℝ) : ℂ) •
      (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) j))
      k = m k := by
  fin_cases k <;>
    simp [blochVector, trace_fin_two, Fin.sum_univ_three, mul_apply, Fin.sum_univ_two] <;>
    ring_nf

/-- A Hermitian `2 × 2` matrix `P` of trace one is `(1 + m · σ)/2` with `m = blochVector P`.
This agrees with the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem eq_half_one_add_blochVector_smul_pauli (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.IsHermitian) (htr : P.trace = 1) :
    P = (1 / 2 : ℂ) • (1 + ∑ k : Fin 3, ((blochVector P k : ℝ) : ℂ) •
      (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) k)
      := by
  have h00 := congrArg Complex.im (hP.apply 0 0)
  have h11 := congrArg Complex.im (hP.apply 1 1)
  have h10r := congrArg Complex.re (hP.apply 1 0)
  have h10i := congrArg Complex.im (hP.apply 1 0)
  rw [trace_fin_two] at htr
  have htr_re := congrArg Complex.re htr
  have htr_im := congrArg Complex.im htr
  simp at h00 h11 h10r h10i htr_re htr_im
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [blochVector, trace_fin_two, Fin.sum_univ_three, mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- A rank-one orthogonal projector on `ℂ²` (Hermitian, idempotent, trace one) has a unit Bloch
vector: `∑ₖ (blochVector P k)² = 1`.
This agrees with the module `Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum`.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem sum_blochVector_sq_of_rank_one (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian)
    (hP2 : IsIdempotentElem P) (htr : P.trace = 1) : ∑ k : Fin 3, blochVector P k ^ 2 = 1 := by
  have h00 := congrArg Complex.im (hP.apply 0 0)
  have h10r := congrArg Complex.re (hP.apply 1 0)
  have h10i := congrArg Complex.im (hP.apply 1 0)
  rw [trace_fin_two] at htr
  have htr_re := congrArg Complex.re htr
  have hsq := congrArg Complex.re (congrFun (congrFun hP2 0) 0)
  simp at h00 h10r h10i htr_re
  simp [mul_apply, Fin.sum_univ_two] at hsq
  have e1 : (P 1 0).re = (P 0 1).re := h10r.symm
  have e2 : (P 1 0).im = -(P 0 1).im := by linarith
  have e3 : (P 1 1).re = 1 - (P 0 0).re := by linarith
  have e4 : (P 0 0).im = 0 := by linarith
  simp [blochVector, trace_fin_two, Fin.sum_univ_three, mul_apply, Fin.sum_univ_two]
  simp only [e1, e2, e3, e4] at hsq ⊢
  linear_combination 4 * hsq

/-- The dictionary for a linear change of momentum coordinates. Let `P` be a family given in the
angle coordinates `θ` of the torus `ℝ²/(2πℤ)²`, with continuously differentiable entries, and let
`θ = M q` for a linear `M` with `det M > 0`. Then `spectralChernNumber P` of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` equals the printed
`(2πi)⁻¹ ∫ Tr(P̂ (∂ₓP̂ ∂ᵧP̂ - ∂ᵧP̂ ∂ₓP̂)) dq_x dq_y` of `P̂(q) = P(M q)` over the Brillouin zone
`M⁻¹[0, 2π]²`. No periodicity is used; another fundamental domain would need it.
Catalogue: qt-def-first-chern-number-of-the-occupied-band. -/
theorem spectralChernNumber_eq_integral_comp_linearEquiv {m : Type*} [Fintype m]
    (P : ℝ × ℝ → Matrix m m ℂ) (hP : ∀ i j, ContDiff ℝ 1 fun θ => P θ i j)
    (M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (hM : 0 < (M : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    spectralChernNumber P = (2 * Real.pi * I)⁻¹ *
      ∫ q in M ⁻¹' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)),
        trace (P (M q) *
          ((of fun i j => deriv (fun x => P (M (x, q.2)) i j) q.1) *
              (of fun i j => deriv (fun y => P (M (q.1, y)) i j) q.2) -
            (of fun i j => deriv (fun y => P (M (q.1, y)) i j) q.2) *
              (of fun i j => deriv (fun x => P (M (x, q.2)) i j) q.1))) := by
  obtain ⟨D, hD⟩ : ∃ D : m → m → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ),
      D = fun i j θ => fderiv ℝ (fun θ => P θ i j) θ := ⟨_, rfl⟩
  have hFD : ∀ i j θ, HasFDerivAt (fun θ => P θ i j) (D i j θ) θ := fun i j θ => by
    rw [hD]; exact ((hP i j).differentiable one_ne_zero θ).hasFDerivAt
  have hdx : ∀ i j (x y : ℝ), deriv (fun x' => P (x', y) i j) x = D i j (x, y) (1, 0) := by
    intro i j x y
    have h1 : HasDerivAt (fun x' : ℝ => ((x', y) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hFD i j (x, y)).comp_hasDerivAt x h1).deriv
  have hdy : ∀ i j (x y : ℝ), deriv (fun y' => P (x, y') i j) y = D i j (x, y) (0, 1) := by
    intro i j x y
    have h1 : HasDerivAt (fun y' : ℝ => ((x, y') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hFD i j (x, y)).comp_hasDerivAt y h1).deriv
  have hMx : ∀ i j (q : ℝ × ℝ), deriv (fun x => P (M (x, q.2)) i j) q.1 =
      D i j (M q) (M (1, 0)) := by
    intro i j q
    have h1 : HasDerivAt (fun x : ℝ => M (x, q.2)) (M (1, 0)) q.1 := by
      have h2 : HasDerivAt (fun x : ℝ => ((x, q.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact M.hasFDerivAt.comp_hasDerivAt q.1 h2
    exact ((hFD i j (M q)).comp_hasDerivAt q.1 h1).deriv
  have hMy : ∀ i j (q : ℝ × ℝ), deriv (fun y => P (M (q.1, y)) i j) q.2 =
      D i j (M q) (M (0, 1)) := by
    intro i j q
    have h1 : HasDerivAt (fun y : ℝ => M (q.1, y)) (M (0, 1)) q.2 := by
      have h2 : HasDerivAt (fun y : ℝ => ((q.1, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact M.hasFDerivAt.comp_hasDerivAt q.2 h2
    exact ((hFD i j (M q)).comp_hasDerivAt q.2 h1).deriv
  have hlin : ∀ i j θ (v : ℝ × ℝ),
      D i j θ v = (v.1 : ℂ) * D i j θ (1, 0) + (v.2 : ℂ) * D i j θ (0, 1) := by
    intro i j θ v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → Matrix m m ℂ, A = fun θ => of fun i j => D i j θ (1, 0) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ × ℝ → Matrix m m ℂ, B = fun θ => of fun i j => D i j θ (0, 1) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℂ, g = fun θ => trace (P θ * (A θ * B θ - B θ * A θ)) :=
    ⟨_, rfl⟩
  have hDc : ∀ i j (v : ℝ × ℝ), Continuous fun θ => D i j θ v := fun i j v => by
    rw [hD]; exact ((hP i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hAc : Continuous A := by
    rw [hA]; exact continuous_pi fun i => continuous_pi fun j => hDc i j _
  have hBc : Continuous B := by
    rw [hB]; exact continuous_pi fun i => continuous_pi fun j => hDc i j _
  have hPc : Continuous P := continuous_pi fun i => continuous_pi fun j => (hP i j).continuous
  have hgc : Continuous g := by
    rw [hg]
    exact (hPc.matrix_mul ((hAc.matrix_mul hBc).sub (hBc.matrix_mul hAc))).matrix_trace
  set S : Set (ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hL : spectralChernNumber P =
      (2 * Real.pi * I)⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, g (x, y) := by
    simp only [spectralChernNumber, hdx, hdy, hg, hA, hB]
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint : MeasureTheory.IntegrableOn g S := hgc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have hF : ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, g (x, y) =
      ∫ θ in S, g θ ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        MeasureTheory.volume) := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hint
    rw [MeasureTheory.setIntegral_prod g hint]
    simp only [intervalIntegral.integral_of_le hpos, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hC : ∫ θ in S, g θ ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        MeasureTheory.volume) =
      ∫ q in M ⁻¹' S, |(M : ℝ × ℝ →L[ℝ] ℝ × ℝ).det| • g (M q)
        ∂((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume) := by
    conv_lhs => rw [← M.surjective.image_preimage S]
    exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume)
      (hSm.preimage M.continuous.measurable) (fun x _ => M.hasFDerivAt.hasFDerivWithinAt)
      M.injective.injOn g
  have hdet : (M : ℝ × ℝ →L[ℝ] ℝ × ℝ).det =
      (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  have hcomm : ∀ (X Y : Matrix m m ℂ) (a b c d : ℂ),
      (a • X + c • Y) * (b • X + d • Y) - (b • X + d • Y) * (a • X + c • Y) =
        (a * d - b * c) • (X * Y - Y * X) := by
    intro X Y a b c d
    simp only [add_mul, mul_add, smul_mul_smul_comm]
    module
  rw [hL, hF, hC, ← MeasureTheory.Measure.volume_eq_prod]
  congr 1
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun q => ?_)
  have hQx : (of fun i j => deriv (fun x => P (M (x, q.2)) i j) q.1) =
      (((M (1, 0)).1 : ℝ) : ℂ) • A (M q) + (((M (1, 0)).2 : ℝ) : ℂ) • B (M q) := by
    ext i j
    simp [hMx, hlin i j (M q) (M (1, 0)), hA, hB]
  have hQy : (of fun i j => deriv (fun y => P (M (q.1, y)) i j) q.2) =
      (((M (0, 1)).1 : ℝ) : ℂ) • A (M q) + (((M (0, 1)).2 : ℝ) : ℂ) • B (M q) := by
    ext i j
    simp [hMy, hlin i j (M q) (M (0, 1)), hA, hB]
  simp only []
  rw [hQx, hQy, hcomm, mul_smul_comm, trace_smul, abs_of_pos hM, hdet, hg, Complex.real_smul,
    smul_eq_mul]
  push_cast
  ring

/-- The honeycomb dictionary, with `(θ₁, θ₂)` oriented as `(q_x, q_y)`. For the source's basis
`n₁ = (1/2, √3/2)`, `n₂ = (-1/2, √3/2)` the determinant `det(n₁, n₂) = √3/2` is positive, and for
every family `P` with continuously differentiable entries, given in the angle coordinates
`θ = ((q, n₁), (q, n₂))`, `spectralChernNumber P` of the module
`Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum` equals the printed
`(2πi)⁻¹ ∫ Tr(P̂ (∂ₓP̂ ∂ᵧP̂ - ∂ᵧP̂ ∂ₓP̂)) dq_x dq_y` of `P̂(q) = P(θ(q))` over the Brillouin zone
`{q | 0 ≤ (q, n₁) ≤ 2π, 0 ≤ (q, n₂) ≤ 2π}`.
Catalogue: qt-def-first-chern-number-of-the-occupied-band. -/
theorem spectralChernNumber_eq_honeycomb_brillouinZone_integral {m : Type*} [Fintype m]
    (P : ℝ × ℝ → Matrix m m ℂ) (hP : ∀ i j, ContDiff ℝ 1 fun θ => P θ i j) :
    (let n₁ : ℝ × ℝ := (1 / 2, √3 / 2)
    let n₂ : ℝ × ℝ := (-1 / 2, √3 / 2)
    let θ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * n₁.1 + q.2 * n₁.2, q.1 * n₂.1 + q.2 * n₂.2)
    0 < n₁.1 * n₂.2 - n₁.2 * n₂.1 ∧
      spectralChernNumber P = (2 * Real.pi * I)⁻¹ *
        ∫ q in θ ⁻¹' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)),
          trace (P (θ q) *
            ((of fun i j => deriv (fun x => P (θ (x, q.2)) i j) q.1) *
                (of fun i j => deriv (fun y => P (θ (q.1, y)) i j) q.2) -
              (of fun i j => deriv (fun y => P (θ (q.1, y)) i j) q.2) *
                (of fun i j => deriv (fun x => P (θ (x, q.2)) i j) q.1)))) := by
  intro n₁ n₂ θ
  have hdet : 0 < n₁.1 * n₂.2 - n₁.2 * n₂.1 := by
    have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    simp only [n₁, n₂]
    linarith
  refine ⟨hdet, ?_⟩
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := θ
      map_add' := fun u v => by ext <;> simp only [θ, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c u => by
        ext <;> simp only [θ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
          ring }
  have hLdet : LinearMap.det L = n₁.1 * n₂.2 - n₁.2 * n₂.1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, L,
      θ]
  let M : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearMap.equivOfDetNeZero L (hLdet ▸ hdet.ne')).toContinuousLinearEquiv
  have hMdet : 0 < (M : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
    show 0 < LinearMap.det L
    rw [hLdet]
    exact hdet
  exact spectralChernNumber_eq_integral_comp_linearEquiv P hP M hMdet

end HoneycombSpectrumAgreement

end

/-
The Morse lemma with parameters, and the normal form of a birth of critical points.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Morse lemma with parameters

Let a smooth function of variables `x` and parameters `p` have a critical point at the origin whose
Hessian is nondegenerate in the variables and vanishes as soon as one of its arguments is a
parameter.  Then it is near the origin the sum of a quadratic form in new variables and of a
function of the parameters alone.  For one parameter and a nonzero cubic term this is the normal
form of a birth of critical points.

The proof moves the critical points in the variables to the origin, writes the function as a
quadratic form with smooth coefficients, and takes a square root of the coefficients.

## Main results

* `SplittingLemma.exists_sqrt`: smooth square roots of operators near the identity.
* `SplittingLemma.exists_linear`, `SplittingLemma.exists_quadratic`: Hadamard's lemma with
  parameters.
* `SplittingLemma.exists_splitting`: **the Morse lemma with parameters.**
* `SplittingLemma.exists_cubic_form`: **the normal form of a birth.**
-/

open scoped Topology ContDiff InnerProductSpace
open Filter Set MeasureTheory ContinuousLinearMap

namespace SplittingLemma

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (F) in
/-- Near the identity, operators have square roots which depend smoothly on them. -/
theorem exists_sqrt : ∃ r : (F →L[ℝ] F) → (F →L[ℝ] F), r 1 = 1 ∧
    (∀ᶠ A in 𝓝 1, ContDiffAt ℝ ∞ r A ∧ r A * r A = A) ∧ ∀ᶠ C in 𝓝 1, r (C * C) = C := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let e : (F →L[ℝ] F) ≃L[ℝ] (F →L[ℝ] F) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hsq : ContDiff ℝ ∞ fun C : F →L[ℝ] F => C * C := contDiff_id.mul contDiff_id
  have he : HasFDerivAt (fun C : F →L[ℝ] F => C * C) (e : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F) 1 := by
    refine ((hasFDerivAt_id (1 : F →L[ℝ] F)).mul' (hasFDerivAt_id 1)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun X => ?_
    change (1 : F →L[ℝ] F) * X + X * 1 = (2 : ℝ) • X
    rw [one_mul, mul_one, two_smul]
  obtain ⟨φ, h1, -, hφ, hs, hs'⟩ := MorseLemma.exists_openPartialHomeomorph isOpen_univ
    (mem_univ 1) hsq.contDiffOn he
  have h11 : φ 1 = 1 := by rw [hφ, one_mul]
  refine ⟨φ.symm, ?_, ?_, ?_⟩
  · conv_lhs => rw [← h11]
    exact φ.left_inv h1
  · filter_upwards [φ.open_target.mem_nhds (h11 ▸ φ.map_source h1)] with A hA
    exact ⟨hs'.contDiffAt (φ.open_target.mem_nhds hA), by rw [← hφ, φ.right_inv hA]⟩
  · filter_upwards [φ.open_source.mem_nhds h1] with C hC
    rw [← hφ, φ.left_inv hC]

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

omit [FiniteDimensional ℝ F] in
/-- **Hadamard's lemma with parameters.** -/
theorem exists_linear {G : F × P → V} (hG : ContDiff ℝ ∞ G) :
    ∃ N : F × P → F →L[ℝ] V, ContDiff ℝ ∞ N ∧ (∀ x p, G (x, p) = G (0, p) + N (x, p) x) ∧
      ∀ p x, N (0, p) x = fderiv ℝ G (0, p) (x, 0) := by
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hl : ∀ x p (s : ℝ), HasDerivAt (fun s : ℝ => ((s • x, p) : F × P)) (x, 0) s := fun x p s =>
    (((hasDerivAt_id s).smul_const x).congr_deriv (one_smul ℝ x)).prodMk (hasDerivAt_const s p)
  have hψ : ContDiff ℝ ∞ (Function.uncurry fun (z : F × P) (s : ℝ) =>
      (fderiv ℝ G (s • z.1, z.2)).comp (inl ℝ F P)) :=
    (hG'.comp ((contDiff_snd.smul contDiff_fst.fst).prodMk contDiff_fst.snd)).clm_comp
      contDiff_const
  refine ⟨_, contDiff_intervalIntegral_of_contDiff hψ, fun x p => ?_, fun p x => ?_⟩
  · have hc : Continuous fun s : ℝ => (fderiv ℝ G (s • x, p)).comp (inl ℝ F P) :=
      hψ.continuous.comp ((continuous_const (y := ((x, p) : F × P))).prodMk continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hl x p s)))
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
    simp only [Function.comp_apply, zero_smul, one_smul] at h
    rw [add_comm]
    exact sub_eq_iff_eq_add.1 h.symm
  · simp

/-- The gradient in the first variable. -/
noncomputable def partialGradient : (F × P →L[ℝ] ℝ) →L[ℝ] F :=
  (LinearMap.toContinuousLinearMap
    { toFun := (InnerProductSpace.toDual ℝ F).symm
      map_add' := map_add _
      map_smul' := fun c ℓ => by simp } : (F →L[ℝ] ℝ) →L[ℝ] F).comp (precomp ℝ (inl ℝ F P))

/-- Its values. -/
theorem inner_partialGradient (ℓ : F × P →L[ℝ] ℝ) (x : F) :
    ⟪partialGradient ℓ, x⟫_ℝ = ℓ (x, 0) :=
  InnerProductSpace.toDual_symm_apply

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_partialGradient {f : F × P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z => partialGradient (fderiv ℝ f z) :=
  (partialGradient (F := F) (P := P)).contDiff.comp (hf.fderiv_right (by simp))

/-- Its derivative is read off the second derivative. -/
theorem hasFDerivAt_partialGradient {f : F × P → ℝ} (hf : ContDiff ℝ ∞ f) (z : F × P) :
    HasFDerivAt (fun z => partialGradient (fderiv ℝ f z))
      (partialGradient.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
  (partialGradient (F := F) (P := P)).hasFDerivAt.comp z
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt

/-- **Hadamard's lemma to second order, with parameters:** a function is quadratic in the variables
over the parameters at which the origin is a critical point. -/
theorem exists_quadratic {f : F × P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ B : F × P → F →L[ℝ] F, ContDiff ℝ ∞ B ∧
      (∀ p, (∀ x, fderiv ℝ f (0, p) (x, 0) = 0) →
        ∀ x, f (x, p) = f (0, p) + ⟪B (x, p) x, x⟫_ℝ) ∧
      ∀ p x y, 2 * ⟪B (0, p) x, y⟫_ℝ = fderiv ℝ (fderiv ℝ f) (0, p) (x, 0) (y, 0) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨N, hN, hN1, hN0⟩ := exists_linear (contDiff_partialGradient hf)
  have hψ : ContDiff ℝ ∞ (Function.uncurry fun (z : F × P) (s : ℝ) => s • N (s • z.1, z.2)) :=
    contDiff_snd.smul (hN.comp ((contDiff_snd.smul contDiff_fst.fst).prodMk contDiff_fst.snd))
  refine ⟨_, contDiff_intervalIntegral_of_contDiff hψ, fun p hp x => ?_, fun p x y => ?_⟩
  · have hG0 : partialGradient (fderiv ℝ f (0, p)) = 0 :=
      ext_inner_right ℝ fun x => by rw [inner_partialGradient, hp, inner_zero_left]
    have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((s • x, p) : F × P)) (x, 0) s := fun s =>
      (((hasDerivAt_id s).smul_const x).congr_deriv (one_smul ℝ x)).prodMk (hasDerivAt_const s p)
    have hc : Continuous fun s : ℝ => s • N (s • x, p) :=
      hψ.continuous.comp ((continuous_const (y := ((x, p) : F × P))).prodMk continuous_id)
    have he : ∀ s : ℝ, fderiv ℝ f (s • x, p) (x, 0) = innerSL ℝ x ((s • N (s • x, p)) x) := by
      intro s
      have h := hN1 (s • x) p
      rw [hG0, zero_add] at h
      rw [innerSL_apply_apply, real_inner_comm, smul_apply, ← map_smul, ← h, inner_partialGradient]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hl s)))
      (((hf'.continuous.comp (continuous_iff_continuousAt.2 fun s => (hl s).continuousAt)).clm_apply
        continuous_const).intervalIntegrable _ _)
    simp only [he, Function.comp_apply, zero_smul, one_smul] at h
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _
      ((hc.clm_apply continuous_const).intervalIntegrable _ _), innerSL_apply_apply,
      real_inner_comm,
      ← ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)] at h
    rw [add_comm]
    exact sub_eq_iff_eq_add.1 h.symm
  · have h : ∫ s in (0 : ℝ)..1, s • N (s • (0 : F), p) = (1 / 2 : ℝ) • N (0, p) := by
      simp only [smul_zero]
      rw [intervalIntegral.integral_smul_const, integral_id]
      norm_num
    change 2 * ⟪(∫ s in (0 : ℝ)..1, s • N (s • (0 : F), p)) x, y⟫_ℝ = _
    rw [h, smul_apply, real_inner_smul_left, hN0, ← mul_assoc,
      (hasFDerivAt_partialGradient hf _).fderiv, comp_apply, inner_partialGradient]
    norm_num

variable [FiniteDimensional ℝ P] {f : F × P → ℝ} {D : F →L[ℝ] F}

/-- The critical points in the variables form a smooth graph over the parameters. -/
theorem exists_section (hf : ContDiff ℝ ∞ f) (h1 : fderiv ℝ f 0 = 0) (hD : D * D = 1)
    (h2 : ∀ z x, fderiv ℝ (fderiv ℝ f) 0 z (x, 0) = 2 * ⟪D z.1, x⟫_ℝ) :
    ∃ s : P → F, ContDiff ℝ ∞ s ∧ s 0 = 0 ∧ HasFDerivAt s (0 : P →L[ℝ] F) 0 ∧
      ∀ᶠ p in 𝓝 0, ∀ x, fderiv ℝ f (s p, p) (x, 0) = 0 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have hDD : ∀ x, D (D x) = x := fun x => DFunLike.congr_fun hD x
  let e₁ : F ≃L[ℝ] F := ContinuousLinearEquiv.equivOfInverse ((2 : ℝ) • D) ((1 / 2 : ℝ) • D)
    (fun x => by simp [hDD]) (fun x => by simp [hDD])
  let e : (F × P) ≃L[ℝ] F × P := e₁.prodCongr (ContinuousLinearEquiv.refl ℝ P)
  have he : HasFDerivAt (fun z : F × P => (partialGradient (fderiv ℝ f z), z.2))
      (e : F × P →L[ℝ] F × P) 0 := by
    refine ((hasFDerivAt_partialGradient hf 0).prodMk hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl)
    refine ext_inner_right ℝ fun x => ?_
    change ⟪partialGradient (fderiv ℝ (fderiv ℝ f) 0 z), x⟫_ℝ = ⟪(2 : ℝ) • D z.1, x⟫_ℝ
    rw [inner_partialGradient, h2, real_inner_smul_left]
  obtain ⟨φ, h0, -, hφ, hs, hs'⟩ := MorseLemma.exists_openPartialHomeomorph isOpen_univ
    (mem_univ 0) ((contDiff_partialGradient hf).prodMk contDiff_snd).contDiffOn he
  have hφ0 : φ 0 = 0 := by rw [hφ, h1, map_zero]; rfl
  have h0' : (0 : F × P) ∈ φ.target := hφ0 ▸ φ.map_source h0
  have hφ0' : φ.symm 0 = 0 := by
    conv_lhs => rw [← hφ0]
    exact φ.left_inv h0
  have hO : IsOpen {p : P | ((0, p) : F × P) ∈ φ.target} :=
    φ.open_target.preimage (Continuous.prodMk_right 0)
  obtain ⟨s, hs1, hs2⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun p : P => (φ.symm (0, p)).1) (p := 0) ((hO.eventually_mem h0').mono fun p hp =>
      ((hs'.contDiffAt (φ.open_target.mem_nhds hp)).comp p
        (contDiff_prodMk_right (0 : F)).contDiffAt).fst)
  refine ⟨s, hs1, ?_, ?_, ?_⟩
  · rw [hs2.self_of_nhds]
    exact congrArg Prod.fst hφ0'
  · refine HasFDerivAt.congr_of_eventuallyEq ?_ hs2
    have h3 : HasFDerivAt φ.symm (e.symm : F × P →L[ℝ] F × P) 0 := by
      refine φ.hasFDerivAt_symm h0' ?_
      rw [hφ0', show ⇑φ = _ from funext hφ]
      exact he
    refine ((hasFDerivAt_fst.comp (0 : F × P) h3).comp (0 : P)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : F) (0 : P))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    change e₁.symm 0 = 0
    exact map_zero _
  · filter_upwards [hs2, hO.mem_nhds h0'] with p hp hpO x
    have h := φ.right_inv hpO
    rw [hφ] at h
    have h4 : (φ.symm (0, p)).2 = p := congrArg Prod.snd h
    have h3 : φ.symm (0, p) = (s p, p) := Prod.ext hp.symm h4
    have h5 : partialGradient (fderiv ℝ f (φ.symm (0, p))) = 0 := congrArg Prod.fst h
    rw [← inner_partialGradient, ← h3, h5, inner_zero_left]

/-- **The Morse lemma with parameters.**  A function with a critical point at the origin whose
Hessian is that of `⟪D x, x⟫`, for a symmetric involution `D` of the variables `x`, is near the
origin the sum of `⟪D U, U⟫` and of a function of the parameters, for a smooth map `U` which agrees
with `x` to first order. -/
theorem exists_splitting (hf : ContDiff ℝ ∞ f) (h1 : fderiv ℝ f 0 = 0) (hD : D * D = 1)
    (hD' : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ)
    (h2 : ∀ z x, fderiv ℝ (fderiv ℝ f) 0 z (x, 0) = 2 * ⟪D z.1, x⟫_ℝ) :
    ∃ (U : F × P → F) (g : P → ℝ), (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ U z) ∧ ContDiff ℝ ∞ g ∧
      U 0 = 0 ∧ HasFDerivAt U (fst ℝ F P) 0 ∧ ∀ᶠ z in 𝓝 0, f z = ⟪D (U z), U z⟫_ℝ + g z.2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨s, hs, hs0, hs1, hs2⟩ := exists_section hf h1 hD h2
  -- the critical points are moved to the origin
  let θ : F × P → F × P := fun z => (z.1 + s z.2, z.2)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_fst.add (hs.comp contDiff_snd)).prodMk contDiff_snd
  have hθ0 : θ 0 = 0 := by simp [θ, hs0]
  have hθ1 : ∀ z, HasFDerivAt θ
      ((fst ℝ F P + (fderiv ℝ s z.2).comp (snd ℝ F P)).prod (snd ℝ F P)) z := fun z =>
    (hasFDerivAt_fst.add ((hs.differentiable (by simp) z.2).hasFDerivAt.comp z
      hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  have hθ2 : ∀ (z : F × P) x, fderiv ℝ θ z (x, 0) = (x, 0) := fun z x => by
    rw [(hθ1 z).fderiv]
    simp
  obtain ⟨B, hB, hB1, hB2⟩ := exists_quadratic (hf.comp hθ)
  have hB0 : B 0 = D := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    have h := hB2 0 x y
    rw [show ((0, 0) : F × P) = 0 from rfl, SecondDerivative.fderiv_fderiv_comp
      (hθ.contDiffAt.of_le (by norm_cast)) (hf.contDiffAt.of_le (by norm_cast)) (by rw [hθ0, h1]),
      hθ0, hθ2, hθ2, h2] at h
    linarith
  -- the symmetric part of the quadratic form
  let adj : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := fun c ℓ => by simp }
  have hadj : ∀ A x y, ⟪adj A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun A x y =>
    ContinuousLinearMap.adjoint_inner_left A y x
  have hadjmul : ∀ A A', adj (A * A') = adj A' * adj A := fun A A' =>
    ContinuousLinearMap.adjoint_comp A A'
  have hadj2 : ∀ A, adj (adj A) = A := ContinuousLinearMap.adjoint_adjoint
  have hadjD : adj D = D := ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => by
    rw [hadj, hD']
  have hadj1 : adj 1 = 1 := ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => by
    rw [hadj]
    rfl
  let S : F × P → F →L[ℝ] F := fun z => (1 / 2 : ℝ) • (B z + adj (B z))
  have hS : ContDiff ℝ ∞ S := (hB.add (adj.contDiff.comp hB)).const_smul (1 / 2 : ℝ)
  have hSadj : ∀ z, adj (S z) = S z := fun z => by
    simp only [S, map_smul, map_add, hadj2, add_comm]
  have hA : ContDiff ℝ ∞ fun z => D * S z := contDiff_const.mul hS
  have hA0 : D * S 0 = 1 := by
    have : S 0 = D := by
      simp only [S, hB0, hadjD, ← two_smul ℝ D, smul_smul]
      norm_num
    rw [this, hD]
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_sqrt F
  let C : F × P → F →L[ℝ] F := fun z => r (D * S z)
  have hC0 : C 0 = 1 := by simp only [C, hA0, hr1]
  have hAt : Tendsto (fun z => D * S z) (𝓝 0) (𝓝 1) := hA0 ▸ hA.continuous.tendsto 0
  have hC1 : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ C z := (hAt.eventually hr2).mono fun z hz =>
    hz.1.comp z hA.contDiffAt
  have hC2 : ∀ᶠ z in 𝓝 0, ∀ x, ⟪D (C z x), C z x⟫_ℝ = ⟪B z x, x⟫_ℝ := by
    have hCt : Tendsto (fun z => D * adj (C z) * D) (𝓝 0) (𝓝 1) := by
      have h := ((adj.continuous.tendsto _).comp hC1.self_of_nhds.continuousAt.tendsto)
      rw [hC0, hadj1] at h
      simpa [hD] using (h.const_mul D).mul_const D
    filter_upwards [hAt.eventually hr2, hCt.eventually hr3] with z hz hz' x
    have hCC : C z * C z = D * S z := hz.2
    have h3 : D * adj (C z) * D * (D * adj (C z) * D) = D * S z := by
      calc D * adj (C z) * D * (D * adj (C z) * D)
          = D * (adj (C z) * (D * D) * adj (C z)) * D := by noncomm_ring
        _ = D * adj (C z * C z) * D := by rw [hD, mul_one, hadjmul]
        _ = D * S z := by
            rw [hCC, hadjmul, hSadj, hadjD, mul_assoc, mul_assoc, hD, mul_one]
    have h4 : C z = D * adj (C z) * D := by
      rw [h3] at hz'
      exact hz'
    have h5 : adj (C z) * D = D * C z := by
      conv_rhs => rw [h4]
      rw [← mul_assoc, ← mul_assoc, hD, one_mul]
    calc ⟪D (C z x), C z x⟫_ℝ = ⟪(adj (C z) * D) (C z x), x⟫_ℝ := (hadj _ _ _).symm
      _ = ⟪(D * (C z * C z)) x, x⟫_ℝ := by rw [h5]; rfl
      _ = ⟪S z x, x⟫_ℝ := by rw [hCC, ← mul_assoc, hD, one_mul]
      _ = ⟪B z x, x⟫_ℝ := by
        simp only [S, smul_apply, add_apply, real_inner_smul_left, inner_add_left, hadj]
        rw [real_inner_comm x (B z x)]
        ring
  -- the coordinates
  let τ : F × P → F × P := fun z => (z.1 - s z.2, z.2)
  have hτ : ContDiff ℝ ∞ τ := (contDiff_fst.sub (hs.comp contDiff_snd)).prodMk contDiff_snd
  have hτ0 : τ 0 = 0 := by simp [τ, hs0]
  have hτt : Tendsto τ (𝓝 0) (𝓝 0) := hτ.continuous.tendsto' 0 0 hτ0
  have hτ1 : HasFDerivAt (fun z => (τ z).1) (fst ℝ F P) 0 := by
    refine (hasFDerivAt_fst.sub (hs1.comp (0 : F × P) hasFDerivAt_snd)).congr_fderiv ?_
    simp
  refine ⟨fun z => C (τ z) (τ z).1, fun p => f (s p, p), ?_, hf.comp (hs.prodMk contDiff_id), ?_,
    ?_, ?_⟩
  · filter_upwards [hτt.eventually hC1] with z hz
    exact (hz.comp z hτ.contDiffAt).clm_apply hτ.fst.contDiffAt
  · change C (τ 0) (τ 0).1 = 0
    rw [hτ0]
    exact map_zero _
  · have hC3 : ContDiffAt ℝ ∞ C (τ 0) := by
      rw [hτ0]
      exact hC1.self_of_nhds
    have h3 : HasFDerivAt (fun z => C (τ z)) (fderiv ℝ (fun z => C (τ z)) 0) 0 :=
      ((hC3.comp 0 hτ.contDiffAt).differentiableAt (by simp)).hasFDerivAt
    refine (h3.clm_apply hτ1).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp [hτ0, hC0]
  · filter_upwards [hτt.eventually hC2, continuous_snd.tendsto' (0 : F × P) 0 rfl |>.eventually hs2]
      with z hz hz2
    have h3 : f z = (f ∘ θ) (τ z) := by simp [θ, τ]
    rw [h3, hz, hB1 z.2 (fun x => ?_) (τ z).1, add_comm]
    · simp [θ, τ]
    · rw [fderiv_comp _ (hf.differentiable (by simp) _) (hθ1 _).differentiableAt, comp_apply, hθ2]
      simpa [θ] using hz2 x

section Cubic

omit [CompleteSpace V] in
/-- The derivatives of the product with the variable. -/
theorem iteratedDeriv_succ_id_smul {v : ℝ → V} (hv : ContDiff ℝ ∞ v) (n : ℕ) :
    iteratedDeriv (n + 1) (fun t => t • v t) =
      fun t => t • iteratedDeriv (n + 1) v t + ((n : ℝ) + 1) • iteratedDeriv n v t := by
  have hd (m : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv m v) (iteratedDeriv (m + 1) v t) t := by
    rw [iteratedDeriv_succ]
    exact (hv.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top m) t).hasDerivAt
  induction n with
  | zero =>
    funext t
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_zero]
    have h := ((hasDerivAt_id t).smul (hd 0 t)).deriv
    simp only [iteratedDeriv_zero] at h
    refine h.trans ?_
    simp [iteratedDeriv_one, add_comm]
  | succ n ih =>
    funext t
    rw [iteratedDeriv_succ, ih]
    refine (((hasDerivAt_id t).smul (hd (n + 1) t)).add ((hd n t).const_smul _)).deriv.trans ?_
    simp only [id, one_smul, Nat.cast_add, Nat.cast_one, add_smul]
    abel

/-- The third derivative of a multiple of the cube. -/
theorem iteratedDeriv_three_add_cube_mul {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (c : ℝ) :
    iteratedDeriv 3 (fun t => c + t ^ 3 * q t) 0 = 6 * q 0 := by
  have h1 : ContDiff ℝ ∞ fun t => t • q t := contDiff_id.smul hq
  have h2 : ContDiff ℝ ∞ fun t => t • t • q t := contDiff_id.smul h1
  have e3 := congrFun (iteratedDeriv_succ_id_smul h2 2) 0
  have e2 := congrFun (iteratedDeriv_succ_id_smul h1 1) 0
  have e1 := congrFun (iteratedDeriv_succ_id_smul hq 0) 0
  norm_num at e1 e2 e3
  rw [show (fun t => c + t ^ 3 * q t) = fun t => c + t * (t * (t * q t)) from
    funext fun t => by ring, iteratedDeriv_const_add three_pos, e3, e2, e1]
  ring

/-- Hadamard's lemma for functions of one variable. -/
theorem exists_smul {u : ℝ → V} (hu : ContDiff ℝ ∞ u) :
    ∃ v : ℝ → V, ContDiff ℝ ∞ v ∧ (∀ t, u t = u 0 + t • v t) ∧
      ∀ n : ℕ, iteratedDeriv (n + 1) u 0 = ((n : ℝ) + 1) • iteratedDeriv n v 0 := by
  have hv : ContDiff ℝ ∞ fun t => Hadamard.meanFDeriv u t 1 :=
    (Hadamard.contDiff_meanFDeriv hu).clm_apply contDiff_const
  have h : ∀ t, u t = u 0 + t • Hadamard.meanFDeriv u t 1 := fun t => by
    rw [← map_smul, smul_eq_mul, mul_one, Hadamard.meanFDeriv_apply hu, add_sub_cancel]
  refine ⟨_, hv, h, fun n => ?_⟩
  conv_lhs => rw [show u = _ from funext h]
  rw [iteratedDeriv_const_add n.succ_pos, iteratedDeriv_succ_id_smul hv]
  simp

/-- A function whose first and second derivatives vanish at the origin is a multiple of the cube. -/
theorem exists_cube {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (h1 : deriv k 0 = 0)
    (h2 : iteratedDeriv 2 k 0 = 0) : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      (∀ t, k t = k 0 + t ^ 3 * q t) ∧ iteratedDeriv 3 k 0 = 6 * q 0 := by
  obtain ⟨k₁, hk₁, e₁, d₁⟩ := exists_smul hk
  obtain ⟨k₂, hk₂, e₂, d₂⟩ := exists_smul hk₁
  obtain ⟨k₃, hk₃, e₃, d₃⟩ := exists_smul hk₂
  have a₁ := d₁ 0
  have a₂ := d₁ 1
  have a₃ := d₁ 2
  have b₁ := d₂ 0
  have b₂ := d₂ 1
  have c₁ := d₃ 0
  rw [zero_add, iteratedDeriv_one, h1] at a₁
  rw [show 1 + 1 = 2 from rfl, h2] at a₂
  norm_num at a₁ a₂ a₃ b₁ b₂ c₁
  refine ⟨k₃, hk₃, fun t => ?_, ?_⟩
  · rw [e₁ t, e₂ t, e₃ t, ← a₁, ← b₁, a₂]
    simp only [smul_eq_mul]
    ring
  · rw [a₃, b₂, c₁]
    ring

/-- **The normal form of a birth.**  A function with a critical point at the origin whose Hessian is
that of `⟪D x, x⟫` and whose third derivative along the last axis does not vanish is the sum of
`⟪D x, x⟫` and of the cube of the last coordinate, in suitable coordinates near the origin. -/
theorem exists_cubic_form {f : F × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h1 : fderiv ℝ f 0 = 0)
    (hD : D * D = 1) (hD' : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ)
    (h2 : ∀ z x, fderiv ℝ (fderiv ℝ f) 0 z (x, 0) = 2 * ⟪D z.1, x⟫_ℝ)
    (h3 : iteratedDeriv 2 (fun t => f (0, t)) 0 = 0)
    (h4 : iteratedDeriv 3 (fun t => f (0, t)) 0 ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (F × ℝ) (F × ℝ), 0 ∈ φ.source ∧ φ 0 = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ z ∈ φ.source, f z = f 0 + ⟪D (φ z).1, (φ z).1⟫_ℝ + (φ z).2 ^ 3 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨U, g, hU, hg, hU0, hU1, hUf⟩ := exists_splitting hf h1 hD hD' h2
  -- on the last axis the map vanishes to second order
  have hax : Continuous fun t : ℝ => ((0, t) : F × ℝ) := Continuous.prodMk_right 0
  have hax0 : Tendsto (fun t : ℝ => ((0, t) : F × ℝ)) (𝓝 0) (𝓝 0) := hax.tendsto' 0 0 rfl
  obtain ⟨u, hu, hue⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun t => U (0, t)) ((hax0.eventually hU).mono fun t ht =>
      ht.comp t (contDiff_prodMk_right (0 : F)).contDiffAt)
  have hu0 : u 0 = 0 := by rw [hue.self_of_nhds]; exact hU0
  have hu1 : deriv u 0 = 0 := by
    rw [hue.deriv_eq]
    have h := hU1.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : F)).prodMk (hasDerivAt_id (0 : ℝ)))
    exact h.deriv.trans (by simp)
  obtain ⟨u₁, hu₁, e₁, d₁⟩ := exists_smul hu
  obtain ⟨u₂, hu₂, e₂, -⟩ := exists_smul hu₁
  have hu₁0 : u₁ 0 = 0 := by
    have h := d₁ 0
    rw [zero_add, iteratedDeriv_one, hu1] at h
    simpa using h.symm
  have hu2 : ∀ t, u t = t ^ 2 • u₂ t := fun t => by
    rw [e₁ t, e₂ t, hu0, hu₁0, zero_add, zero_add, smul_smul, sq]
  obtain ⟨q, hq, e₃, d₃⟩ := exists_cube
    (k := fun t => f (0, t)) (hf.comp (contDiff_prodMk_right (0 : F))) (by
      have h := (h1 ▸ (hf.differentiable (by simp) 0).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : F)).prodMk (hasDerivAt_id (0 : ℝ)))
      exact h.deriv.trans (by simp)) h3
  -- the cubic term
  let h : ℝ → ℝ := fun t => q t - t * ⟪D (u₂ t), u₂ t⟫_ℝ
  have hh : ContDiff ℝ ∞ h := hq.sub (contDiff_id.mul ((D.contDiff.comp hu₂).inner ℝ hu₂))
  have hh0 : h 0 ≠ 0 := fun h0 => h4 (by
    rw [d₃, show q 0 = h 0 by simp [h], h0, mul_zero])
  have hfh : ∀ᶠ z : F × ℝ in 𝓝 0, f z = f 0 + ⟪D (U z), U z⟫_ℝ + z.2 ^ 3 * h z.2 := by
    have hsnd : Tendsto (fun z : F × ℝ => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
    filter_upwards [hUf, hsnd.eventually (hax0.eventually hUf), hsnd.eventually hue]
      with z hz hz0 hzu
    have h5 : f (0, z.2) = f 0 + z.2 ^ 3 * q z.2 := e₃ z.2
    rw [hz0, ← hzu, hu2] at h5
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h5
    rw [hz]
    simp only [h]
    linear_combination h5
  obtain ⟨σ, hσ, hσh⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * h 0 := by
    rcases lt_or_gt_of_ne hh0 with h5 | h5
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  let E : ℝ → ℝ := fun t => Real.exp (Real.log (σ * h t) / 3)
  have hE : ∀ t, 0 < σ * h t → ContDiffAt ℝ ∞ E t := fun t ht =>
    (((contDiff_const.mul hh).contDiffAt.log ht.ne').div_const 3).exp
  have hE3 : ∀ t, 0 < σ * h t → (σ * (t * E t)) ^ 3 = t ^ 3 * h t := fun t ht => by
    have h5 : E t ^ 3 = σ * h t := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (three_ne_zero' ℝ), Real.exp_log ht]
    linear_combination σ ^ 3 * t ^ 3 * h5 + t ^ 3 * h t * (σ * σ + 1) * hσ
  have hτ : σ * E 0 ≠ 0 := mul_ne_zero (fun h0 => by simp [h0] at hσ) (Real.exp_pos _).ne'
  let e : (F × ℝ) ≃L[ℝ] F × ℝ := (ContinuousLinearEquiv.refl ℝ F).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (σ * E 0) hτ))
  have he : HasFDerivAt (fun z : F × ℝ => (U z, σ * (z.2 * E z.2))) (e : F × ℝ →L[ℝ] F × ℝ) 0 := by
    have h5 : HasDerivAt (fun t => σ * (t * E t)) (σ * E 0) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).mul ((hE 0 hσh).differentiableAt
        (by simp)).hasDerivAt).const_mul σ).congr_deriv ?_
      simp
    refine (hU1.prodMk (h5.hasFDerivAt.comp (0 : F × ℝ) hasFDerivAt_snd)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun z => Prod.ext rfl (mul_comm z.2 (σ * E 0))
  have hpos : ∀ᶠ z : F × ℝ in 𝓝 0, 0 < σ * h z.2 :=
    ((continuous_const.mul (hh.continuous.comp continuous_snd)).tendsto 0).eventually
      (lt_mem_nhds hσh)
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 (hU.and (hfh.and hpos))
  obtain ⟨φ, h0, hφW, hφ, hφ1, hφ2⟩ := MorseLemma.exists_openPartialHomeomorph hWo hW0
    (fun z hz => ((hW z hz).1.prodMk (contDiffAt_const.mul (contDiffAt_snd.mul
      ((hE z.2 (hW z hz).2.2).comp z contDiffAt_snd)))).contDiffWithinAt) he
  refine ⟨φ, h0, ?_, hφ1, hφ2, fun z hz => ?_⟩
  · rw [hφ, hU0]
    simp
  · rw [hφ]
    exact (hW z (hφW hz)).2.1.trans (congrArg _ (hE3 _ (hW z (hφW hz)).2.2).symm)

end Cubic

end SplittingLemma

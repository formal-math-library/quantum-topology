import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Damped oscillatory integrals

A function on a finite-dimensional space need not be integrable when its modulus is constant along
a subspace `N`.  If translations by `N` multiply it by phases that are paired non-degenerately with
the other directions, its integral still exists as a limit of integrals damped by Gaussians.  In
coordinates the damped integral over `N` is the Fourier transform of a Gaussian, an approximate
delta function of the frequencies; so the limit depends neither on the damping nor on small changes
of the phases.

## Main results

* `DampedIntegral.integral_damped`: the integral over `N` carried out.
* `DampedIntegral.exists_frequency_coordinates`: coordinates of `N` and their frequencies.
* `DampedIntegral.exists_bound_and_limit`: the uniform bound and the limit.
-/

open MeasureTheory Filter Topology Complex Module
open scoped Real Matrix

noncomputable section

namespace DampedIntegral

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing the square. -/
theorem exists_matrix_sq [DecidableEq ι] (C : (ι → ℝ) →ₗ[ℝ] E) (hC : Function.Injective C) :
    ∃ (M : Matrix ι ι ℝ) (u : E →L[ℝ] ι → ℝ) (A : E → ℝ), M.det ≠ 0 ∧ Continuous A ∧
      (∀ x, 0 ≤ A x) ∧ ∀ n x, ‖C n + x‖ ^ 2 = ∑ i, ((M *ᵥ n) i + u x i) ^ 2 + A x := by
  set K : Submodule ℝ E := LinearMap.range C
  have hcard : finrank ℝ K = Fintype.card ι := by
    rw [LinearMap.finrank_range_of_inj hC, finrank_fintype_fun_eq_card]
  let b : OrthonormalBasis ι ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex ((finCongr hcard).trans (Fintype.equivFin ι).symm)
  let u : E →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i => innerSL ℝ ((b i : K) : E)
  have hu : ∀ x i, u x i = inner ℝ ((b i : K) : E) x := fun x i => rfl
  let M : Matrix ι ι ℝ := LinearMap.toMatrix' (u.toLinearMap ∘ₗ C)
  have hM : ∀ n, M *ᵥ n = u (C n) := fun n => by
    simp [M, LinearMap.toMatrix'_mulVec]
  have hsum : ∀ y : E, ∑ i, u y i ^ 2 = ‖K.orthogonalProjectionOnto y‖ ^ 2 := fun y => by
    rw [← b.sum_sq_norm_inner_right (K.orthogonalProjectionOnto y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu, Real.norm_eq_abs, sq_abs]
    congr 1
    exact (K.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) y).symm
  have hC0 : ∀ n, Kᗮ.orthogonalProjectionOnto (C n) = 0 := fun n =>
    K.orthogonalProjectionOnto_orthogonal_apply_eq_zero ⟨n, rfl⟩
  refine ⟨M, u, fun x => ‖Kᗮ.orthogonalProjectionOnto x‖ ^ 2, ?_, by fun_prop,
    fun x => by positivity, fun n x => ?_⟩
  · rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero M.mulVecLin).2 fun n hn => hC ?_
    have h0 : M *ᵥ n = 0 := hn
    have h1 := K.norm_sq_eq_add_norm_sq_projection (C n)
    rw [← hsum, ← hM, h0, hC0] at h1
    rw [map_zero]
    simpa using h1
  · have h3 : ∀ i, (M *ᵥ n) i + u x i = u (C n + x) i := fun i => by
      rw [hM, map_add, Pi.add_apply]
    simp only [h3, hsum]
    rw [K.norm_sq_eq_add_norm_sq_projection (C n + x), map_add (Kᗮ.orthogonalProjectionOnto), hC0,
      zero_add]

/-- The Fourier transform of a Gaussian in linear coordinates. -/
theorem integral_exp_mul_gaussian [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    (ζ u : ι → ℝ) :
    ∫ n : ι → ℝ, cexp ((∑ i, (M *ᵥ n) i * ζ i : ℝ) * I) *
        (Real.exp (-∑ i, ((M *ᵥ n) i + u i) ^ 2) : ℝ) =
      (|M.det|⁻¹ * √π ^ Fintype.card ι : ℝ) *
        (cexp (-(∑ i, u i * ζ i : ℝ) * I) * (Real.exp (-(∑ i, ζ i ^ 2) / 4) : ℝ)) := by
  set g : (ι → ℝ) → ℂ := fun z => cexp ((∑ i, z i * ζ i : ℝ) * I) *
    (Real.exp (-∑ i, (z i + u i) ^ 2) : ℝ)
  have h1 : ∫ n : ι → ℝ, g (M *ᵥ n) = |M.det|⁻¹ • ∫ z, g z := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
    have hg : AEStronglyMeasurable g (Measure.map (Matrix.toLin' M) volume) := by
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    have h2 := integral_map (μ := volume) (φ := Matrix.toLin' M)
      (Matrix.toLin' M).continuous_of_finiteDimensional.measurable.aemeasurable hg
    rw [h, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h2
    exact h2.symm
  have h3 : ∫ z, g z = (√π ^ Fintype.card ι : ℝ) *
      (cexp (-(∑ i, u i * ζ i : ℝ) * I) * (Real.exp (-(∑ i, ζ i ^ 2) / 4) : ℝ)) := by
    have h := GaussianFourier.integral_cexp_neg_sum_mul_add (b := fun _ : ι => (1 : ℂ))
      (fun _ => by simp) fun i => ζ i * I - 2 * u i
    have e : ∀ z, g z = cexp (-∑ i, (u i : ℂ) ^ 2) *
        cexp (-∑ i, 1 * (z i : ℂ) ^ 2 + ∑ i, (ζ i * I - 2 * u i) * z i) := fun z => by
      simp only [g]
      rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      rw [Finset.sum_mul]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : ((π : ℂ) / 1) ^ (1 / 2 : ℂ) = (√π : ℝ) := by
      rw [div_one, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
      norm_num
    simp only [e]
    rw [integral_const_mul, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hp,
      ← Complex.exp_sum, mul_left_comm, ← Complex.exp_add, ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 2
    rw [neg_mul, Finset.sum_mul, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((ζ i : ℂ) ^ 2 / 4) * I_sq
  rw [h1, h3, real_smul, ← mul_assoc]
  push_cast
  ring

variable {R : Type*} [MeasurableSpace R] {ρ : Measure R} [SFinite ρ]

/-- The change of variables of the frequency. -/
theorem map_vecMul_sub [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) (η : ι → ℝ) :
    Measure.map (fun q : (ι → ℝ) × R => (q.1 ᵥ* M - η, q.2)) (volume.prod ρ) =
      ENNReal.ofReal |M.det|⁻¹ • (volume : Measure (ι → ℝ)).prod ρ := by
  have hM' : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have h1 : Measure.map (fun z : ι → ℝ => z ᵥ* M - η) volume =
      ENNReal.ofReal |M.det|⁻¹ • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hM'
    have e : (fun z : ι → ℝ => z ᵥ* M - η) = (fun z => z - η) ∘ Matrix.toLin' Mᵀ := by
      funext z
      simp [Matrix.mulVec_transpose]
    rw [e, ← Measure.map_map (measurable_sub_const η)
      (Matrix.toLin' Mᵀ).continuous_of_finiteDimensional.measurable, h, Measure.map_smul,
      (measurePreserving_sub_right volume η).map_eq, Matrix.det_transpose, abs_inv]
  have h2 := Measure.map_prod_map (volume : Measure (ι → ℝ)) ρ
    (f := fun z : ι → ℝ => z ᵥ* M - η) (g := id) (by fun_prop) measurable_id
  rw [h1, Measure.map_id, Measure.prod_smul_left] at h2
  exact h2.symm

/-- **The damped integral** over `n` and its frequency `ξ`, after integration over `n`. -/
theorem integral_damped [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) (η : ι → ℝ)
    (G : (ι → ℝ) × R → ℂ) (u : (ι → ℝ) × R → ι → ℝ) (A : (ι → ℝ) × R → ℝ)
    (hint : Integrable (fun p : (ι → ℝ) × (ι → ℝ) × R =>
      G p.2 * (cexp ((∑ i, p.1 i * (p.2.1 i + η i) : ℝ) * I) *
        (Real.exp (-(∑ i, ((M *ᵥ p.1) i + u p.2 i) ^ 2 + A p.2)) : ℝ)))
      (volume.prod (volume.prod ρ))) :
    ∫ p : (ι → ℝ) × (ι → ℝ) × R,
      G p.2 * (cexp ((∑ i, p.1 i * (p.2.1 i + η i) : ℝ) * I) *
        (Real.exp (-(∑ i, ((M *ᵥ p.1) i + u p.2 i) ^ 2 + A p.2)) : ℝ))
        ∂volume.prod (volume.prod ρ) =
      (√π ^ Fintype.card ι : ℝ) * ∫ q : (ι → ℝ) × R, G (q.1 ᵥ* M - η, q.2) *
        (cexp (-(∑ i, u (q.1 ᵥ* M - η, q.2) i * q.1 i : ℝ) * I) *
          (Real.exp (-A (q.1 ᵥ* M - η, q.2) - (∑ i, q.1 i ^ 2) / 4) : ℝ)) ∂volume.prod ρ := by
  set W : (ι → ℝ) × R → ℂ := fun q => ∫ n : ι → ℝ,
    G q * (cexp ((∑ i, n i * (q.1 i + η i) : ℝ) * I) *
      (Real.exp (-(∑ i, ((M *ᵥ n) i + u q i) ^ 2 + A q)) : ℝ)) with hW
  have hdet : 0 < |M.det| := abs_pos.2 hM
  have hWval : ∀ q : (ι → ℝ) × R, W (q.1 ᵥ* M - η, q.2) =
      (|M.det|⁻¹ * √π ^ Fintype.card ι : ℝ) * (G (q.1 ᵥ* M - η, q.2) *
        (cexp (-(∑ i, u (q.1 ᵥ* M - η, q.2) i * q.1 i : ℝ) * I) *
          (Real.exp (-A (q.1 ᵥ* M - η, q.2) - (∑ i, q.1 i ^ 2) / 4) : ℝ))) := fun q => by
    have h := integral_exp_mul_gaussian hM q.1 (u (q.1 ᵥ* M - η, q.2))
    have e : ∀ n : ι → ℝ, G (q.1 ᵥ* M - η, q.2) *
        (cexp ((∑ i, n i * ((q.1 ᵥ* M - η) i + η i) : ℝ) * I) *
        (Real.exp (-(∑ i, ((M *ᵥ n) i + u (q.1 ᵥ* M - η, q.2) i) ^ 2 +
          A (q.1 ᵥ* M - η, q.2))) : ℝ)) =
        (G (q.1 ᵥ* M - η, q.2) * (Real.exp (-A (q.1 ᵥ* M - η, q.2)) : ℝ)) *
        (cexp ((∑ i, (M *ᵥ n) i * q.1 i : ℝ) * I) *
          (Real.exp (-∑ i, ((M *ᵥ n) i + u (q.1 ᵥ* M - η, q.2) i) ^ 2) : ℝ)) := fun n => by
      have h1 : ∑ i, n i * ((q.1 ᵥ* M - η) i + η i) = ∑ i, (M *ᵥ n) i * q.1 i := by
        simp only [Pi.sub_apply, sub_add_cancel]
        calc ∑ i, n i * (q.1 ᵥ* M) i = (q.1 ᵥ* M) ⬝ᵥ n := by
              simp only [dotProduct, mul_comm]
          _ = q.1 ⬝ᵥ (M *ᵥ n) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = _ := by simp only [dotProduct, mul_comm]
      rw [h1, neg_add, Real.exp_add, ofReal_mul]
      ring
    simp only [hW, e]
    rw [integral_const_mul, h, show Real.exp (-A (q.1 ᵥ* M - η, q.2) - (∑ i, q.1 i ^ 2) / 4) =
      Real.exp (-A (q.1 ᵥ* M - η, q.2)) * Real.exp (-(∑ i, q.1 i ^ 2) / 4) by
        rw [← Real.exp_add]; ring_nf]
    simp only [ofReal_mul]
    ring
  have hprod := integral_prod_symm _ hint
  rw [hprod]
  change ∫ q, W q ∂volume.prod ρ = _
  have hemb : MeasurableEmbedding fun q : (ι → ℝ) × R => (q.1 ᵥ* M - η, q.2) := by
    refine (Continuous.measurableEmbedding (f := fun z : ι → ℝ => z ᵥ* M - η) (by fun_prop)
      fun z z' h => ?_).prodMap MeasurableEmbedding.id
    exact Matrix.vecMul_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hM.isUnit) (sub_left_injective h)
  have h := hemb.integral_map (μ := volume.prod ρ) W
  rw [map_vecMul_sub hM, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  simp only [hWval, integral_const_mul] at h
  rw [real_smul] at h
  have h0 : ((|M.det|⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_pos.2 hdet).ne'
  refine mul_left_cancel₀ h0 (h.trans ?_)
  push_cast
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Frequency coordinates.**  A subspace on which a bilinear form vanishes, and which the form
embeds into the dual space, has coordinates `n`, complementary coordinates `ξ` that are the values
of the form, and a further complement. -/
theorem exists_frequency_coordinates (N : Submodule ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0) (hβ : ∀ n ∈ N, β n = 0 → n = 0) :
    ∃ (k : ℕ) (R : Submodule ℝ V) (Θ : ((Fin k → ℝ) × (Fin k → ℝ) × R) ≃L[ℝ] V),
      (∀ n, Θ (n, 0) ∈ N) ∧ (∀ q, Θ (0, q) ∈ N → q = 0) ∧
        ∀ n q, β (Θ (n, 0)) (Θ (0, q)) = ∑ i, n i * q.1 i := by
  set k := finrank ℝ N
  let b : Basis (Fin k) ℝ N := finBasis ℝ N
  let e : (Fin k → ℝ) →ₗ[ℝ] V := N.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have heN : ∀ n, e n ∈ N := fun n => (b.equivFun.symm n).2
  have hei : Function.Injective e := Subtype.val_injective.comp b.equivFun.symm.injective
  have he : ∀ n, e n = ∑ i, n i • (b i : V) := fun n => by
    simp [e, b.equivFun_symm_apply]
  let B : V →ₗ[ℝ] Fin k → ℝ := LinearMap.pi fun i => β (b i)
  have hB : ∀ n v, β (e n) v = ∑ i, n i * B v i := fun n v => by
    simp [he, B, LinearMap.sum_apply]
  have hBs : Function.Surjective B := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro c hc
    have h1 : ∀ v, c (B v) = 0 := LinearMap.congr_fun hc
    have h2 : ∀ x : Fin k → ℝ, c x = ∑ i, c (Pi.single i 1) * x i := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h3 : β (e fun i => c (Pi.single i 1)) = 0 := LinearMap.ext fun v => by
      rw [hB, ← h2, h1, LinearMap.zero_apply]
    have h4 := hei ((hβ _ (heN _) h3).trans (map_zero e).symm)
    refine LinearMap.ext fun x => ?_
    rw [h2, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun h4 i]; simp
  obtain ⟨p, hp⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hei)
  have hp' : ∀ n, p (e n) = n := LinearMap.congr_fun hp
  obtain ⟨s, hs⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hBs)
  have hs' : ∀ ξ, B (s ξ) = ξ := LinearMap.congr_fun hs
  have hBe : ∀ n, B (e n) = 0 := fun n => funext fun i => h0 _ (b i).2 _ (heN n)
  let R : Submodule ℝ V := LinearMap.ker p ⊓ LinearMap.ker B
  let σ : (Fin k → ℝ) →ₗ[ℝ] V := s - e ∘ₗ p ∘ₗ s
  have hpσ : ∀ ξ, p (σ ξ) = 0 := fun ξ => by simp [σ, hp']
  have hBσ : ∀ ξ, B (σ ξ) = ξ := fun ξ => by simp [σ, hs', hBe]
  let T : ((Fin k → ℝ) × (Fin k → ℝ) × R) →ₗ[ℝ] V := e.coprod (σ.coprod R.subtype)
  have hT : ∀ n ξ r, T (n, ξ, r) = e n + (σ ξ + r) := fun n ξ r => rfl
  have hpT : ∀ q, p (T q) = q.1 := fun q => by
    rw [hT q.1 q.2.1 q.2.2, map_add, map_add, hp', hpσ, show p q.2.2 = 0 from q.2.2.2.1]
    simp
  have hBT : ∀ q, B (T q) = q.2.1 := fun q => by
    rw [hT q.1 q.2.1 q.2.2, map_add, map_add, hBe, hBσ, show B q.2.2 = 0 from q.2.2.2.2]
    simp
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 ?_
    rintro ⟨n, ξ, r⟩ h
    have h1 := hpT (n, ξ, r)
    have h2 := hBT (n, ξ, r)
    rw [h, map_zero] at h1 h2
    obtain rfl : 0 = n := h1
    obtain rfl : 0 = ξ := h2
    rw [hT, map_zero, map_zero, zero_add, zero_add] at h
    obtain rfl : r = 0 := Subtype.ext h
    rfl
  have hsurj : Function.Surjective T := fun v => by
    refine ⟨(p v, B v, ⟨v - e (p v) - σ (B v), ?_, ?_⟩), ?_⟩
    · simp [hp', hpσ]
    · simp [hBe, hBσ]
    · change e (p v) + (σ (B v) + (v - e (p v) - σ (B v))) = v
      abel
  refine ⟨k, R, (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).toContinuousLinearEquiv, fun n => ?_,
    fun q hq => ?_, fun n q => ?_⟩
  · have : T (n, 0) = e n := by simp [T]
    exact this ▸ heN n
  · have h1 := hpT (0, q)
    obtain ⟨m, hm⟩ : ∃ m, e m = T (0, q) := ⟨b.equivFun ⟨_, hq⟩, by simp [e]; rfl⟩
    rw [← hm, hp'] at h1
    rw [h1, map_zero] at hm
    exact congrArg Prod.snd (hinj (hm.symm.trans (map_zero T).symm))
  · have h1 : T (n, 0) = e n := by simp [T]
    exact (congrArg (fun v => β v (T (0, q))) h1).trans ((hB n _).trans (by rw [hBT]))

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A Gaussian decays like any power. -/
theorem exp_neg_sq_le {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    Real.exp (-x ^ 2) ≤ Real.exp (r ^ 2 / 4) * (1 + x) ^ (-r) := by
  have h1 : (1 + x) ^ r ≤ Real.exp (r * x) := by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp x]) hr
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ Real.exp (-x ^ 2) * Real.exp (r * x) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - r / 2)])

variable [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [ν.IsAddHaarMeasure]

/-- A damped function is integrable if its decay and the damping see all directions. -/
theorem integrable_damped {r : ℝ} (hr : finrank ℝ V < r) (L : V →L[ℝ] U) (C : V →ₗ[ℝ] E)
    (hLC : ∀ v, L v = 0 → C v = 0 → v = 0) (w : E) {F : V → ℂ} (hF : Continuous F) {K : ℝ}
    (hK : ∀ v, ‖F v‖ ≤ K * (1 + ‖L v‖) ^ (-r)) :
    Integrable (fun v => F v * (Real.exp (-‖C v + w‖ ^ 2) : ℝ)) ν := by
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr.le
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0)
    simpa using this
  have hCc : Continuous C := C.continuous_of_finiteDimensional
  obtain ⟨c, -, hc⟩ := LinearMap.exists_antilipschitzWith (L.toLinearMap.prod C)
    (LinearMap.ker_eq_bot'.2 fun v hv => hLC v (congrArg Prod.fst hv) (congrArg Prod.snd hv))
  have hc' : ∀ v, ‖v‖ ≤ c * max ‖L v‖ ‖C v‖ := fun v => by
    simpa [Prod.dist_eq] using hc.le_mul_dist v 0
  set D : ℝ := (1 + c) * (1 + ‖w‖)
  have hD : 0 < D := by positivity
  have hD' : ∀ v, (1 + ‖v‖) ≤ D * ((1 + ‖L v‖) * (1 + ‖C v + w‖)) := fun v => by
    have h1 : ‖C v‖ ≤ ‖C v + w‖ + ‖w‖ := by simpa using norm_sub_le (C v + w) w
    have h2 : max ‖L v‖ ‖C v‖ ≤ ‖w‖ + (‖L v‖ + ‖C v + w‖) :=
      max_le (by linarith [norm_nonneg w, norm_nonneg (C v + w)]) (by linarith [norm_nonneg (L v)])
    have h3 : 1 + (‖w‖ + (‖L v‖ + ‖C v + w‖)) ≤
        (1 + ‖w‖) * ((1 + ‖L v‖) * (1 + ‖C v + w‖)) := by
      have ha := norm_nonneg w
      have hb := norm_nonneg (L v)
      have hd := norm_nonneg (C v + w)
      nlinarith [mul_nonneg hb hd, mul_nonneg ha hb, mul_nonneg ha hd,
        mul_nonneg ha (mul_nonneg hb hd)]
    calc 1 + ‖v‖ ≤ (1 + c) * (1 + (‖w‖ + (‖L v‖ + ‖C v + w‖))) := by
          have h4 := (hc' v).trans (mul_le_mul_of_nonneg_left h2 c.coe_nonneg)
          nlinarith [norm_nonneg w, norm_nonneg (L v), norm_nonneg (C v + w), c.coe_nonneg]
      _ ≤ (1 + c) * ((1 + ‖w‖) * ((1 + ‖L v‖) * (1 + ‖C v + w‖))) := by gcongr
      _ = _ := by ring
  have hint := (integrable_one_add_norm (μ := ν) hr).const_mul
    (K * Real.exp (r ^ 2 / 4) * D ^ r)
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ (K * (1 + ‖L v‖) ^ (-r)) * (Real.exp (r ^ 2 / 4) * (1 + ‖C v + w‖) ^ (-r)) :=
        mul_le_mul (hK v) (exp_neg_sq_le hr0 (norm_nonneg _)) (Real.exp_pos _).le
          (by positivity)
    _ = K * Real.exp (r ^ 2 / 4) * ((1 + ‖L v‖) * (1 + ‖C v + w‖)) ^ (-r) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        ring
    _ ≤ _ := by
        rw [mul_assoc _ (D ^ r)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          ← Real.mul_rpow hD.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (hD' v) hr0

section Coordinates

variable {N : Submodule ℝ V} {β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {k : ℕ} {R : Submodule ℝ V}
  (Θ : ((Fin k → ℝ) × (Fin k → ℝ) × R) ≃L[ℝ] V)

/-- Haar measure in frequency coordinates. -/
theorem exists_integral_eq_coordinates :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ f : V → ℂ, ∫ v, f v ∂ν =
      c * ∫ p, f (Θ p) ∂volume.prod (volume.prod (Measure.addHaar : Measure R))) ∧
      ∀ f : V → ℂ, Integrable f ν → Integrable (fun p => f (Θ p))
        (volume.prod (volume.prod (Measure.addHaar : Measure R))) := by
  set m := (volume : Measure (Fin k → ℝ)).prod
    ((volume : Measure (Fin k → ℝ)).prod (Measure.addHaar : Measure R))
  have hm0 : m.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hm : (m.map Θ).IsAddHaarMeasure := Θ.isAddHaarMeasure_map m
  have h := Measure.isAddLeftInvariant_eq_smul ν (m.map Θ)
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν (m.map Θ)
  set c := Measure.addHaarScalarFactor ν (m.map Θ)
  have he : MeasurableEmbedding Θ := Θ.toHomeomorph.measurableEmbedding
  refine ⟨c, c.2, fun f => ?_, fun f hf => ?_⟩
  · rw [h, integral_smul_nnreal_measure, he.integral_map]
    rfl
  · rw [h] at hf
    exact he.integrable_map_iff.1
      ((integrable_smul_measure (ENNReal.coe_ne_zero.2 hpos.ne') ENNReal.coe_ne_top).1 hf)

variable {Θ}

omit [MeasurableSpace V] [BorelSpace V] in
/-- The decay of a function bounds it in frequency coordinates. -/
theorem exists_rpow_le_coordinates (L : V →L[ℝ] U) (hL : ∀ q, L (Θ (0, q)) = 0 → q = 0) {r : ℝ}
    (hr : 0 ≤ r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q, (1 + ‖L (Θ (0, q))‖) ^ (-r) ≤ B * (1 + ‖q.2‖) ^ (-r) := by
  obtain ⟨a, -, ha⟩ := LinearMap.exists_antilipschitzWith
    (L.toLinearMap ∘ₗ Θ.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin k → ℝ) ((Fin k → ℝ) × R))
    (LinearMap.ker_eq_bot'.2 hL)
  refine ⟨(1 + a) ^ r, by positivity, fun q => ?_⟩
  have h1 : ‖q‖ ≤ a * ‖L (Θ (0, q))‖ := by
    have h := ha.le_mul_dist q 0
    rwa [map_zero, dist_zero_right, dist_zero_right] at h
  have h2 : 1 + ‖q.2‖ ≤ (1 + a) * (1 + ‖L (Θ (0, q))‖) := by
    nlinarith [norm_snd_le q, norm_nonneg (L (Θ (0, q))), a.coe_nonneg]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h2 hr

/-- The bound is integrable in frequency coordinates. -/
theorem integrable_coordinates {r : ℝ} (hr : finrank ℝ V < r) :
    Integrable (fun q : (Fin k → ℝ) × R => Real.exp (-(∑ i, q.1 i ^ 2) / 4) * (1 + ‖q.2‖) ^ (-r))
      (volume.prod (Measure.addHaar : Measure R)) := by
  have h1 : Integrable (fun z : Fin k → ℝ => Real.exp (-(∑ i, z i ^ 2) / 4)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sum_add (b := 1 / 4) (by norm_num)
      (0 : Fin k → ℂ)).norm
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [norm_exp]
    congr 1
    have e : ∀ x : ℝ, ((x : ℂ) ^ 2).re = x ^ 2 := fun x => by rw [← ofReal_pow, ofReal_re]
    simp [div_eq_inv_mul, e]
  have h2 : Integrable (fun x : R => (1 + ‖x‖) ^ (-r)) (Measure.addHaar : Measure R) :=
    integrable_one_add_norm (lt_of_le_of_lt (by exact_mod_cast Submodule.finrank_le R) hr)
  exact h1.mul_prod h2

variable {ν}
  (hN : ∀ n, Θ (n, 0) ∈ N) (hβ : ∀ n q, β (Θ (n, 0)) (Θ (0, q)) = ∑ i, n i * q.1 i)
  {c : ℝ} (hc : ∀ f : V → ℂ, ∫ v, f v ∂ν =
    c * ∫ p, f (Θ p) ∂volume.prod (volume.prod (Measure.addHaar : Measure R)))
  (hci : ∀ f : V → ℂ, Integrable f ν →
    Integrable (fun p => f (Θ p)) (volume.prod (volume.prod (Measure.addHaar : Measure R))))

omit [ν.IsAddHaarMeasure] in
include hN hβ hc hci in
/-- The damped integral in frequency coordinates. -/
theorem integral_damped_eq {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.det ≠ 0)
    {C : V →ₗ[ℝ] E} {u : E →L[ℝ] Fin k → ℝ} {A : E → ℝ}
    (hMC : ∀ n x, ‖C (Θ (n, 0)) + x‖ ^ 2 = ∑ i, ((M *ᵥ n) i + u x i) ^ 2 + A x) (w : E)
    (η : V →ₗ[ℝ] ℝ) {F : V → ℂ}
    (hF : ∀ v, ∀ n ∈ N, F (v + n) = F v * cexp ((β n v + η n : ℝ) * I))
    (hint : Integrable (fun v => F v * (Real.exp (-‖C v + w‖ ^ 2) : ℝ)) ν)
    {S : (Fin k → ℝ) × R → V}
    (hS : ∀ q, S q = Θ (0, q.1 ᵥ* M - fun i => η (Θ (Pi.single i 1, 0)), q.2)) :
    ∫ v, F v * (Real.exp (-‖C v + w‖ ^ 2) : ℝ) ∂ν = c * (√π ^ k : ℝ) *
      ∫ q : (Fin k → ℝ) × R, F (S q) * (cexp (-(∑ i, u (C (S q) + w) i * q.1 i : ℝ) * I) *
        (Real.exp (-A (C (S q) + w) - (∑ i, q.1 i ^ 2) / 4) : ℝ))
        ∂volume.prod (Measure.addHaar : Measure R) := by
  set η' : Fin k → ℝ := fun i => η (Θ (Pi.single i 1, 0)) with hη'
  have hη : ∀ n, η (Θ (n, 0)) = ∑ i, n i * η' i := fun n => by
    let φ : (Fin k → ℝ) →ₗ[ℝ] ℝ := η ∘ₗ Θ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
    change φ n = _
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul φ (n i) (Pi.single i 1)
  have hsplit : ∀ p, Θ p = Θ (0, p.2) + Θ (p.1, 0) := fun p => by
    rw [← map_add]
    simp
  have key : ∀ p : (Fin k → ℝ) × (Fin k → ℝ) × R,
      F (Θ p) * (Real.exp (-‖C (Θ p) + w‖ ^ 2) : ℝ) =
      F (Θ (0, p.2)) * (cexp ((∑ i, p.1 i * (p.2.1 i + η' i) : ℝ) * I) *
        (Real.exp (-(∑ i, ((M *ᵥ p.1) i + u (C (Θ (0, p.2)) + w) i) ^ 2 +
          A (C (Θ (0, p.2)) + w))) : ℝ)) := fun p => by
    rw [hsplit p, hF _ _ (hN _), hβ, hη, ← Finset.sum_add_distrib, map_add,
      add_comm (C _) (C (Θ (p.1, 0))), add_assoc, hMC, mul_assoc]
    simp only [mul_add]
  have h1 := hci _ hint
  simp only [key] at h1
  have h2 := integral_damped (ρ := (Measure.addHaar : Measure R)) hM η'
    (fun q => F (Θ (0, q))) (fun q => u (C (Θ (0, q)) + w)) (fun q => A (C (Θ (0, q)) + w)) h1
  rw [hc]
  simp only [key]
  rw [h2, Fintype.card_fin, mul_assoc]
  simp only [hS]

end Coordinates

/-- **Damped oscillatory integrals.**  Let the bilinear form `β` vanish on `N` and embed it into the
dual space.  For functions on the space that gain the phase `β n v + η n` from a translation by
`n ∈ N` and decay in the other directions, the integrals damped by Gaussians that see `N` are
bounded by the decay alone, and they converge as the damping and `η` tend to zero, to a limit that
only depends on that of the functions. -/
theorem exists_bound_and_limit (N : Submodule ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0) (hβ : ∀ n ∈ N, β n = 0 → n = 0) (L : V →L[ℝ] U)
    (hL : ∀ v, L v = 0 → v ∈ N) {r : ℝ} (hr : finrank ℝ V < r) :
    (∃ B : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : V →ₗ[ℝ] E) (w : E)
      (η : V →ₗ[ℝ] ℝ) (F : V → ℂ) (K : ℝ), (∀ n ∈ N, C n = 0 → n = 0) → Continuous F →
      (∀ v, ∀ n ∈ N, F (v + n) = F v * cexp ((β n v + η n : ℝ) * I)) →
      (∀ v, ‖F v‖ ≤ K * (1 + ‖L v‖) ^ (-r)) →
      ‖∫ v, F v * (Real.exp (-‖C v + w‖ ^ 2) : ℝ) ∂ν‖ ≤ B * K) ∧
    ∀ F₀ : V → ℂ, ∃ Z : ℂ, ∀ (J E : Type) (l : Filter J) [l.IsCountablyGenerated]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : J → V →ₗ[ℝ] E) (w : J → E)
      (η : J → V →L[ℝ] ℝ) (F : J → V → ℂ) (K : ℝ), (∀ᶠ j in l, ∀ n ∈ N, C j n = 0 → n = 0) →
      (∀ v, Tendsto (fun p : J × V => C p.1 p.2) (l ×ˢ 𝓝 v) (𝓝 0)) → Tendsto w l (𝓝 0) →
      Tendsto η l (𝓝 0) →
      (∀ᶠ j in l, Continuous (F j)) →
      (∀ᶠ j in l, ∀ v, ∀ n ∈ N, F j (v + n) = F j v * cexp ((β n v + η j n : ℝ) * I)) →
      (∀ᶠ j in l, ∀ v, ‖F j v‖ ≤ K * (1 + ‖L v‖) ^ (-r)) →
      (∀ v, Tendsto (fun p : J × V => F p.1 p.2) (l ×ˢ 𝓝 v) (𝓝 (F₀ v))) →
      Tendsto (fun j => ∫ v, F j v * (Real.exp (-‖C j v + w j‖ ^ 2) : ℝ) ∂ν) l (𝓝 Z) := by
  classical
  obtain ⟨k, R, Θ, hN, hN', hβΘ⟩ := exists_frequency_coordinates N β h0 hβ
  obtain ⟨c, hc0, hc, hci⟩ := exists_integral_eq_coordinates ν Θ
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr.le
  obtain ⟨B, hB0, hB⟩ := exists_rpow_le_coordinates L (fun q hq => hN' q (hL _ hq)) hr0
  have hint := integrable_coordinates (k := k) (R := R) hr
  set m := (volume : Measure (Fin k → ℝ)).prod (Measure.addHaar : Measure R) with hm
  set g : (Fin k → ℝ) × R → ℝ :=
    fun q => Real.exp (-(∑ i, q.1 i ^ 2) / 4) * (1 + ‖q.2‖) ^ (-r) with hg
  have hinj : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : V →ₗ[ℝ] E},
      (∀ n ∈ N, C n = 0 → n = 0) → Function.Injective
        (C ∘ₗ Θ.toLinearMap ∘ₗ LinearMap.inl ℝ (Fin k → ℝ) ((Fin k → ℝ) × R)) :=
    fun hC => (injective_iff_map_eq_zero _).2 fun n hn => by
      have h := hC _ (hN n) hn
      exact congrArg Prod.fst (Θ.injective (h.trans (map_zero Θ).symm))
  have hbound : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : V → ℂ} {K : ℝ}
      {A : E → ℝ} (_ : ∀ v, ‖F v‖ ≤ K * (1 + ‖L v‖) ^ (-r)) (_ : ∀ x, 0 ≤ A x) (x : E) (y : ℝ)
      (ξ : Fin k → ℝ) (q : (Fin k → ℝ) × R),
      ‖F (Θ (0, ξ, q.2)) * (cexp (-(y : ℝ) * I) *
        (Real.exp (-A x - (∑ i, q.1 i ^ 2) / 4) : ℝ))‖ ≤ K * B * g q := by
    intro E _ _ F K A hF hA x y ξ q
    have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hF 0)
    have h1 : ‖cexp (-(y : ℝ) * I)‖ = 1 := by
      rw [← ofReal_neg, norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, h1, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ (K * (B * (1 + ‖q.2‖) ^ (-r))) * Real.exp (-(∑ i, q.1 i ^ 2) / 4) :=
          mul_le_mul ((hF _).trans (mul_le_mul_of_nonneg_left (hB (ξ, q.2)) hK))
            (Real.exp_le_exp.2 (by linarith [hA x, neg_div 4 (∑ i, q.1 i ^ 2)]))
            (Real.exp_pos _).le (by positivity)
      _ = _ := by simp only [hg]; ring
  refine ⟨⟨c * √π ^ k * (B * ∫ q, g q ∂m), ?_⟩, fun F₀ => ⟨(c : ℂ) * (√π ^ k : ℝ) *
    ∫ q : (Fin k → ℝ) × R, F₀ (Θ (0, 0, q.2)) * (Real.exp (-(∑ i, q.1 i ^ 2) / 4) : ℝ) ∂m, ?_⟩⟩
  · intro E _ _ C w η F K hC hF hFN hFK
    obtain ⟨M, u, A, hM, -, hA, hMC⟩ := exists_matrix_sq _ (hinj hC)
    have hFi := integrable_damped ν hr L C (fun v h1 h2 => hC v (hL v h1) h2) w hF hFK
    rw [integral_damped_eq hN hβΘ hc hci hM hMC w η hFN hFi fun q => rfl, norm_mul, norm_mul,
      norm_real, norm_real, Real.norm_of_nonneg hc0, Real.norm_of_nonneg (by positivity),
      mul_assoc (c * _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_of_norm_le (hint.const_mul (K * B)) (Eventually.of_forall fun q =>
      hbound hFK hA _ _ _ q)).trans_eq ?_
    rw [integral_const_mul]
    ring
  · intro J E l _ _ _ C w η F K hC hC0 hw0 hη0 hF hFN hFK hlim
    have hex : ∀ j, ∃ (M : Matrix (Fin k) (Fin k) ℝ) (u : E →L[ℝ] Fin k → ℝ) (A : E → ℝ),
        Continuous A ∧ (∀ x, 0 ≤ A x) ∧ ((∀ n ∈ N, C j n = 0 → n = 0) → M.det ≠ 0 ∧
          ∀ n x, ‖C j (Θ (n, 0)) + x‖ ^ 2 = ∑ i, ((M *ᵥ n) i + u x i) ^ 2 + A x) := fun j => by
      by_cases h : ∀ n ∈ N, C j n = 0 → n = 0
      · obtain ⟨M, u, A, hM, hAc, hA, hMC⟩ := exists_matrix_sq _ (hinj h)
        exact ⟨M, u, A, hAc, hA, fun _ => ⟨hM, hMC⟩⟩
      · exact ⟨0, 0, 0, continuous_const, fun _ => le_rfl, fun h' => absurd h' h⟩
    choose M u A hAc hA hMC using hex
    let η' : J → Fin k → ℝ := fun j i => η j (Θ (Pi.single i 1, 0))
    let S : J → (Fin k → ℝ) × R → V := fun j q => Θ (0, q.1 ᵥ* M j - η' j, q.2)
    have hCapp : ∀ {v : J → V} {v₀ : V}, Tendsto v l (𝓝 v₀) →
        Tendsto (fun j => C j (v j)) l (𝓝 0) := fun hv => (hC0 _).comp (tendsto_id.prodMk hv)
    have hηapp : ∀ v : V, Tendsto (fun j => η j v) l (𝓝 0) := fun v =>
      (isBoundedBilinearMap_apply.continuous.tendsto (0, v)).comp
        (hη0.prodMk_nhds tendsto_const_nhds)
    -- smallness of the data of the squares
    have hΘ0 : Θ ((0 : Fin k → ℝ), 0) = 0 := map_zero Θ
    have hux : ∀ᶠ j in l, ∀ x, (∀ i, |u j x i| ≤ ‖x‖) ∧ A j x ≤ ‖x‖ ^ 2 := by
      filter_upwards [hC] with j hj x
      have h := (hMC j hj).2 0 x
      rw [hΘ0, map_zero, zero_add, Matrix.mulVec_zero] at h
      simp only [Pi.zero_apply, zero_add] at h
      refine ⟨fun i => ?_, ?_⟩
      · refine abs_le_of_sq_le_sq (?_ : u j x i ^ 2 ≤ ‖x‖ ^ 2) (norm_nonneg x)
        have := Finset.single_le_sum (f := fun i => u j x i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ i)
        linarith [hA j x]
      · have := Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (u j x i)
        linarith
    have hM0 : ∀ i i', Tendsto (fun j => M j i i') l (𝓝 0) := fun i i' => by
      have h1 : Tendsto (fun j => ‖C j (Θ (Pi.single i' 1, 0))‖) l (𝓝 0) := by
        simpa using (hCapp (tendsto_const_nhds (x := Θ (Pi.single i' 1, 0)))).norm
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hC] with j hj
      have h := (hMC j hj).2 (Pi.single i' 1) 0
      rw [add_zero, map_zero] at h
      refine abs_le_of_sq_le_sq (?_ : M j i i' ^ 2 ≤ _) (norm_nonneg _)
      have := Finset.single_le_sum (f := fun i => ((M j *ᵥ Pi.single i' 1) i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      simp only [Pi.zero_apply, add_zero] at h
      rw [h]
      refine le_trans (le_of_eq ?_) (this.trans (le_add_of_nonneg_right (hA j 0)))
      simp
    have hS0 : ∀ q, Tendsto (fun j => S j q) l (𝓝 (Θ (0, 0, q.2))) := fun q => by
      refine (Θ.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (Tendsto.prodMk_nhds ?_ tendsto_const_nhds))
      refine tendsto_pi_nhds.2 fun i => ?_
      have h1 : Tendsto (fun j => η' j i) l (𝓝 0) := by
        exact hηapp (Θ (Pi.single i 1, 0))
      have h2 : Tendsto (fun j => (q.1 ᵥ* M j) i) l (𝓝 0) := by
        simpa [Matrix.vecMul, dotProduct] using
          tendsto_finsetSum Finset.univ fun i' _ => (hM0 i' i).const_mul (q.1 i')
      simpa using h2.sub h1
    have hx0 : ∀ q, Tendsto (fun j => C j (S j q) + w j) l (𝓝 0) := fun q => by
      simpa using (hCapp (hS0 q)).add hw0
    have hval : ∀ᶠ j in l, (c : ℂ) * (√π ^ k : ℝ) * ∫ q : (Fin k → ℝ) × R,
        F j (S j q) * (cexp (-(∑ i, u j (C j (S j q) + w j) i * q.1 i : ℝ) * I) *
          (Real.exp (-A j (C j (S j q) + w j) - (∑ i, q.1 i ^ 2) / 4) : ℝ)) ∂m =
        ∫ v, F j v * (Real.exp (-‖C j v + w j‖ ^ 2) : ℝ) ∂ν := by
      filter_upwards [hC, hF, hFN, hFK] with j h1 h2 h3 h4
      have hFi := integrable_damped ν hr L (C j) (fun v h5 h6 => h1 v (hL v h5) h6) (w j) h2 h4
      exact (integral_damped_eq hN hβΘ hc hci (hMC j h1).1 (hMC j h1).2 (w j)
        (η j).toLinearMap h3 hFi fun q => rfl).symm
    refine Tendsto.congr' hval (Tendsto.const_mul _ ?_)
    refine tendsto_integral_filter_of_dominated_convergence (fun q => K * B * g q) ?_ ?_
      (hint.const_mul _) (Eventually.of_forall fun q => ?_)
    · filter_upwards [hF] with j hj
      have hSc : Continuous (S j) := by
        refine Θ.continuous.comp (continuous_const.prodMk (Continuous.prodMk ?_ continuous_snd))
        fun_prop
      have hxc : Continuous fun q => C j (S j q) + w j := by fun_prop
      have huc : Continuous fun q => u j (C j (S j q) + w j) := (u j).continuous.comp hxc
      have hAc' : Continuous fun q => A j (C j (S j q) + w j) := (hAc j).comp hxc
      refine Continuous.aestronglyMeasurable ((hj.comp hSc).mul ?_)
      fun_prop
    · filter_upwards [hFK] with j hj
      exact Eventually.of_forall fun q => hbound hj (hA j) _ _ _ q
    · have h1 : Tendsto (fun j => F j (S j q)) l (𝓝 (F₀ (Θ (0, 0, q.2)))) :=
        (hlim _).comp (tendsto_id.prodMk (hS0 q))
      have hn : Tendsto (fun j => ‖C j (S j q) + w j‖) l (𝓝 0) := by simpa using (hx0 q).norm
      have h2 : ∀ i, Tendsto (fun j => u j (C j (S j q) + w j) i) l (𝓝 0) := fun i =>
        squeeze_zero_norm' (hux.mono fun j hj => (hj _).1 i) hn
      have h3 : Tendsto (fun j => A j (C j (S j q) + w j)) l (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun j => hA j _) (hux.mono fun j hj => (hj _).2)
          (by simpa using hn.pow 2)
      have h4 : Tendsto (fun j => (∑ i, u j (C j (S j q) + w j) i * q.1 i : ℝ)) l (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ => (h2 i).mul_const (q.1 i)
      have h5 : Tendsto (fun j => cexp (-(∑ i, u j (C j (S j q) + w j) i * q.1 i : ℝ) * I)) l
          (𝓝 1) := by
        have h6 : Continuous fun y : ℝ => cexp (-(y : ℂ) * I) := by fun_prop
        have e : cexp (-((0 : ℝ) : ℂ) * I) = 1 := by simp
        exact e ▸ (h6.tendsto 0).comp h4
      have h7 : Tendsto (fun j => ((Real.exp (-A j (C j (S j q) + w j) - (∑ i, q.1 i ^ 2) / 4) :
          ℝ) : ℂ)) l (𝓝 (Real.exp (-(∑ i, q.1 i ^ 2) / 4) : ℝ)) := by
        have h8 : Continuous fun y : ℝ => ((Real.exp (-y - (∑ i, q.1 i ^ 2) / 4) : ℝ) : ℂ) := by
          fun_prop
        have e : -(0 : ℝ) - (∑ i, q.1 i ^ 2) / 4 = -(∑ i, q.1 i ^ 2) / 4 := by ring
        exact e ▸ (h8.tendsto 0).comp h3
      simpa using h1.mul (h5.mul h7)

end DampedIntegral

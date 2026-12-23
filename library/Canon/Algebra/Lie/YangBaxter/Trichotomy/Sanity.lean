/-
Tests for the notions of the trichotomy.
-/
import Canon.Algebra.Lie.YangBaxter.Trichotomy
import Canon.Algebra.Lie.YangBaxter.Spectral.Sanity
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.Lie.SpectralYangBaxter.Equivalence
import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence
import Canon.Lemmas.Lie.TrigonometricRMatrix.Reduction
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for `Canon.Algebra.Lie.YangBaxter.Trichotomy`

* `exp (u ad a)` is given by the exponential series in every coordinate, is the identity for
  `u = 0`, multiplies an eigenvector by the exponential of the eigenvalue, and sends `f` to
  `f + u h - u² e` for `a = e` in `sl₂`.
* Gauge steps rescale the values and the variable, and none leads from `0` to a nonzero constant or
  from `u (e ⊗ e)` to `0`.
* Gauge steps ignore the values at poles and can be taken back between meromorphic maps; the
  exponentials form a one-parameter group moved by automorphisms.
* In two variables, a gauge step is a gauge transformation `φ u ⊗ φ v` by an entire family of
  automorphisms, with a constant rescaling and a linear change of the variable.
* Gauge steps carry nondegenerate solutions to nondegenerate solutions; two steps in a row need not be
  one, but all chains through meromorphic maps are such gauge transformations too.
* Rational maps: constants, the identity, `z⁻¹`; the exponential is none; they are closed under
  sums, linear maps and changes at finitely many points.
* The rational complex functions are those given by Mathlib's field of rational functions, and a map
  to a finite dimensional space is rational exactly when its coordinates are.
-/

noncomputable section

open TensorProduct Module Filter
open scoped Topology Matrix.Norms.Operator

namespace LieAlgebra.TrichotomySanity

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The exponential series converges to `expAdjoint` in every coordinate. -/
theorem hasSum_expAdjoint (a : g) (u : ℂ) (x : g) (φ : Dual ℂ g) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * φ (((u • ad ℂ g a) ^ n) x))
      (φ (expAdjoint a u x)) := by
  let := moduleTopology ℂ (Module.End ℂ g)
  have : IsModuleTopology ℂ (Module.End ℂ g) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ g)
  have := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ g)
  let b := Module.finBasis ℂ g
  let e := (LinearMap.toMatrixAlgEquiv b).symm
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm :=
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have : T2Space (Module.End ℂ g) :=
    (Homeomorph.mk e.toEquiv he he').t2Space
  let X := LinearMap.toMatrixAlgEquiv b (u • ad ℂ g a)
  have h1 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (u • ad ℂ g a) ^ n)
      (e (NormedSpace.exp X)) := by
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map e he
    have h3 : (e ∘ fun n : ℕ => (n.factorial : ℂ)⁻¹ • X ^ n) =
        fun n : ℕ => (n.factorial : ℂ)⁻¹ • (u • ad ℂ g a) ^ n := by
      funext n
      simp [X, e]
    rwa [h3] at h2
  have h4 : expAdjoint a u = e (NormedSpace.exp X) := by
    unfold expAdjoint
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact h1.tsum_eq
  rw [h4]
  let ev : Module.End ℂ g →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ x
  have h5 := h1.map ev (IsModuleTopology.continuous_of_linearMap ev)
  simpa [ev, Function.comp_def] using h5

/-- An eigenvector of `ad a` is multiplied by the exponential of the eigenvalue. -/
theorem expAdjoint_eigenvector (a x : g) (c u : ℂ) (hx : ⁅a, x⁆ = c • x) :
    expAdjoint a u x = Complex.exp (u * c) • x := by
  apply sub_eq_zero.1
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hn : ∀ n : ℕ, ((u • ad ℂ g a) ^ n) x = (u * c) ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, LinearMap.smul_apply, ad_apply, hx, smul_smul,
        map_smul, ih, smul_smul, pow_succ, mul_comm]
  have h1 := hasSum_expAdjoint a u x φ
  have h2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * φ (((u • ad ℂ g a) ^ n) x))
      (Complex.exp (u * c) * φ x) := by
    have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (u * c)).mul_right (φ x)
    rw [← Complex.exp_eq_exp_ℂ] at h3
    have h4 : (fun n : ℕ => (n.factorial : ℂ)⁻¹ * φ (((u • ad ℂ g a) ^ n) x)) =
        fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (u * c) ^ n) * φ x := by
      funext n
      rw [hn, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rwa [h4]
  rw [map_sub, map_smul, h1.unique h2, smul_eq_mul, sub_self]

/-- At `u = 0` the exponential is the identity. -/
theorem expAdjoint_zero (a x : g) : expAdjoint a 0 x = x := by
  apply sub_eq_zero.1
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have h1 := hasSum_expAdjoint a 0 x φ
  have h2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * φ ((((0 : ℂ) • ad ℂ g a) ^ n) x))
      (φ x) := by
    convert hasSum_single (f := fun n : ℕ =>
      (n.factorial : ℂ)⁻¹ * φ ((((0 : ℂ) • ad ℂ g a) ^ n) x)) 0 fun n hn => by
        simp [zero_pow hn] using 1
    simp
  rw [map_sub, h1.unique h2, sub_self]

/-- The exponential of `0` is the identity. -/
theorem expAdjoint_of_zero (u : ℂ) : expAdjoint (0 : g) u = 1 := by
  ext x
  simpa using expAdjoint_eigenvector (0 : g) x 0 u (by simp)

/-- In `sl₂`, `exp (u ad e) f = f + u h - u² e`. -/
theorem expAdjoint_e_f (u : ℂ) :
    expAdjoint (Sl2Chevalley.e ℂ) u (Sl2Chevalley.f ℂ) =
      Sl2Chevalley.f ℂ + u • Sl2Chevalley.h ℂ - u ^ 2 • Sl2Chevalley.e ℂ := by
  apply sub_eq_zero.1
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let E := Sl2Chevalley.e ℂ
  have h1 := hasSum_expAdjoint E u (Sl2Chevalley.f ℂ) φ
  have e1 : ((u • ad ℂ _ E) ^ 1) (Sl2Chevalley.f ℂ) = u • Sl2Chevalley.h ℂ := by
    simp [E, Sl2Chevalley.lie_e_f]
  have e2 : ((u • ad ℂ _ E) ^ 2) (Sl2Chevalley.f ℂ) = -((2 * u ^ 2) • E) := by
    have h : ⁅E, Sl2Chevalley.h ℂ⁆ = -((2 : ℂ) • E) := by
      rw [← lie_skew, Sl2Chevalley.lie_h_e]
    rw [pow_succ', Module.End.mul_apply, e1, LinearMap.smul_apply, map_smul, ad_apply, h,
      smul_smul, smul_neg, smul_smul, pow_two]
    ring_nf
  have e3 : ∀ n, 3 ≤ n → ((u • ad ℂ _ E) ^ n) (Sl2Chevalley.f ℂ) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, pow_add, Module.End.mul_apply, pow_succ', Module.End.mul_apply, e2, map_neg,
      LinearMap.smul_apply, map_smul, ad_apply, lie_self]
    simp
  have h2 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * φ (((u • ad ℂ _ E) ^ n) (Sl2Chevalley.f ℂ)))
      (∑ n ∈ Finset.range 3, (n.factorial : ℂ)⁻¹ * φ (((u • ad ℂ _ E) ^ n) (Sl2Chevalley.f ℂ))) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [e3 n (by simpa using hn), map_zero, mul_zero]
  rw [map_sub, h1.unique h2]
  simp [Finset.sum_range_succ, e2, E, Nat.factorial, Sl2Chevalley.lie_e_f]
  ring

/-- A gauge step may leave a map as it is, or put a nonzero factor on the values and on the
variable. -/
theorem isGaugeStep_rescale (r : ℂ → g ⊗[ℂ] g) {c lam : ℂ} (hc : c ≠ 0)
    (hlam : lam ≠ 0) :
    IsGaugeStep r r ∧ IsGaugeStep r fun u => c • r (lam * u) := by
  have key : ∀ (c' lam' : ℂ), c' ≠ 0 → lam' ≠ 0 →
      IsGaugeStep r fun u => c' • r (lam' * u) := by
    intro c' lam' h1 h2
    refine ⟨.mk0 c' h1, .mk0 lam' h2, LieEquiv.refl, 0, fun _ _ => zero_lie _,
      Eventually.of_forall fun u => ?_⟩
    simp [expAdjoint_of_zero, Module.End.one_eq_id,
      show ((LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g).toLinearEquiv.toLinearMap) = LinearMap.id from rfl]
  refine ⟨?_, key c lam hc hlam⟩
  simpa using key 1 1 one_ne_zero one_ne_zero

/-- From `0` gauge steps lead to `0` alone, not to a nonzero constant. -/
theorem not_isGaugeStep_zero {t : g ⊗[ℂ] g} (ht : t ≠ 0) :
    ¬IsGaugeStep (fun _ : ℂ => (0 : g ⊗[ℂ] g)) fun _ => t := by
  rintro ⟨c, lam, σ, a, -, h⟩
  have h' := mem_codiscrete.1 h 0
  rw [disjoint_principal_right, compl_compl] at h'
  obtain ⟨u, hu⟩ := Filter.Eventually.exists h'
  simp at hu
  exact ht hu

/-- A twist by `h`, which annihilates `e ⊗ f`, and an automorphism lead from the constant `e ⊗ f` to
`exp (2 u) (σ e ⊗ σ f)`. -/
theorem isGaugeStep_twist
    (σ : SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ) :
    IsGaugeStep (fun _ : ℂ => Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)
      fun u => Complex.exp (u * 2) •
        (σ (Sl2Chevalley.e ℂ) ⊗ₜ[ℂ] σ (Sl2Chevalley.f ℂ)) := by
  refine ⟨1, 1, σ, Sl2Chevalley.h ℂ, fun _ _ => ?_,
    Eventually.of_forall fun u => ?_⟩
  · rw [TensorProduct.LieModule.lie_tmul_right, Sl2Chevalley.lie_h_e, Sl2Chevalley.lie_h_f,
      TensorProduct.tmul_neg, TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_neg_cancel]
  · simp only [LinearMap.rTensor_tmul,
      expAdjoint_eigenvector _ _ _ u (Sl2Chevalley.lie_h_e ℂ), TensorProduct.map_tmul,
      map_smul, TensorProduct.smul_tmul', one_smul]
    rfl

/-- The twist needs the annihilation: no gauge step leads from `e ⊗ e` to `exp (2 u) (e ⊗ e)`. -/
theorem not_isGaugeStep_twist :
    ¬IsGaugeStep (fun _ : ℂ => Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.e ℂ)
      fun u => Complex.exp (u * 2) • (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.e ℂ) := by
  rintro ⟨c, lam, σ, a, ha, h⟩
  let E := Sl2Chevalley.e ℂ
  let φ : Dual ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2) ∘ₗ
      (SpecialLinear.sl (Fin 2) ℂ).incl.toLinearMap
  have hφ : φ E = 1 := by simp [φ, E, Sl2Chevalley.e, SpecialLinear.val_single]
  have h0 : ⁅a, E⁆ = 0 := by
    have h1 := ha 0 fun _ => analyticAt_const
    rw [TensorProduct.LieModule.lie_tmul_right] at h1
    have h2 : φ ⁅a, E⁆ = 0 := by
      have := congrArg (TensorProduct.dualDistrib ℂ _ _ (φ ⊗ₜ φ)) h1
      simpa [hφ, E] using this
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ψ
    have := congrArg (TensorProduct.dualDistrib ℂ _ _ (ψ ⊗ₜ φ)) h1
    simp only [map_add, TensorProduct.dualDistrib_apply, map_zero, E] at this hφ h2 ⊢
    rw [hφ, h2] at this
    simpa using this
  have hE : ∀ u : ℂ, expAdjoint a u E = E := fun u => by
    simpa using expAdjoint_eigenvector a E 0 u (by rw [h0, zero_smul])
  let Φ := TensorProduct.dualDistrib ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ)
    (φ ⊗ₜ φ)
  let K := c * (φ (σ E) * φ (σ E))
  have h' := mem_codiscrete.1 h 0
  rw [disjoint_principal_right, compl_compl] at h'
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), Complex.exp (u * 2) = K := by
    filter_upwards [h'] with u hu
    have hu2 := congrArg Φ hu
    simpa [Φ, K, hE, hφ, E, Units.smul_def] using hu2
  have hd : HasDerivAt (fun u : ℂ => Complex.exp (u * 2) - K) 2 0 := by
    simpa using (HasDerivAt.cexp ((hasDerivAt_id (0 : ℂ)).mul_const 2)).sub_const K
  obtain ⟨u, hu1, hu2⟩ := (hev.and (hd.eventually_ne (c := 0) two_ne_zero)).exists
  exact hu2 (sub_eq_zero.2 hu1)

/-- The two factors of a gauge step are not `0`: none leads from `u (e ⊗ e)` to `0`. -/
theorem not_isGaugeStep_to_zero :
    ¬IsGaugeStep
      (fun u : ℂ => u • (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.e ℂ)) fun _ => 0 := by
  rintro ⟨c, lam, σ, a, ha, h⟩
  let E := Sl2Chevalley.e ℂ
  let φ : Dual ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2) ∘ₗ
      (SpecialLinear.sl (Fin 2) ℂ).incl.toLinearMap
  have hφ : φ E = 1 := by simp [φ, E, Sl2Chevalley.e, SpecialLinear.val_single]
  have h0 : ⁅a, E⁆ = 0 := by
    have h1 := ha 1 fun _ => by
      simp only [map_smul, smul_eq_mul]
      exact analyticAt_id.mul analyticAt_const
    simp only [one_smul, TensorProduct.LieModule.lie_tmul_right] at h1
    have h2 : φ ⁅a, E⁆ = 0 := by
      have := congrArg (TensorProduct.dualDistrib ℂ _ _ (φ ⊗ₜ φ)) h1
      simpa [hφ, E] using this
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ψ
    have := congrArg (TensorProduct.dualDistrib ℂ _ _ (ψ ⊗ₜ φ)) h1
    simp only [map_add, TensorProduct.dualDistrib_apply, map_zero, E] at this hφ h2 ⊢
    rw [hφ, h2] at this
    simpa using this
  have hE : ∀ u : ℂ, expAdjoint a u E = E := fun u => by
    simpa using expAdjoint_eigenvector a E 0 u (by rw [h0, zero_smul])
  have hσ : σ E ≠ 0 := fun hz => by
    have := σ.injective (hz.trans (map_zero σ).symm)
    simp [this] at hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Dual ℂ (SpecialLinear.sl (Fin 2) ℂ), ψ (σ E) ≠ 0 := by
    by_contra hall
    exact hσ ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 (by simpa using hall))
  have h' := mem_codiscrete.1 h 0
  rw [disjoint_principal_right, compl_compl] at h'
  obtain ⟨u, hu, hu0⟩ := (Filter.Eventually.and h' eventually_mem_nhdsWithin).exists
  have hu2 := congrArg (TensorProduct.dualDistrib ℂ _ _ (ψ ⊗ₜ ψ)) hu
  simp [map_smul, hE, E, Units.smul_def] at hu2
  rcases hu2 with hu2 | hu2
  · exact hu0 hu2
  · exact hψ hu2

/-- The exponentials form a one-parameter group. -/
theorem expAdjoint_add (a x : g) (u v : ℂ) :
    expAdjoint a (u + v) x = expAdjoint a u (expAdjoint a v x) :=
  (hasDerivAt_expAdjoint a x 0 u).2.2 v

/-- Every `exp (u ad a)` is an automorphism of the Lie algebra. -/
theorem expAdjoint_automorphism (a : g) (u : ℂ) :
    ∃ φ : g ≃ₗ⁅ℂ⁆ g, (φ : g →ₗ[ℂ] g) = expAdjoint a u :=
  let ⟨φ, hφ, _⟩ := exists_expAdjoint_path a
  ⟨φ u, hφ u⟩

/-- An automorphism moves `exp (u ad a)` to `exp (u ad σ a)`. -/
theorem expAdjoint_map (σ : g ≃ₗ⁅ℂ⁆ g) (a x : g) (u : ℂ) :
    σ (expAdjoint a u x) = expAdjoint (σ a) u (σ x) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  have hn : ∀ n : ℕ, σ (((u • ad ℂ g a) ^ n) x) = ((u • ad ℂ g (σ a)) ^ n) (σ x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, ad_apply, ad_apply, map_smul, LieEquiv.map_lie, ih]
  have h1 := hasSum_expAdjoint a u x (φ ∘ₗ (σ : g →ₗ[ℂ] g))
  have h2 := hasSum_expAdjoint (σ a) u (σ x) φ
  have h3 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * φ (((u • ad ℂ g (σ a)) ^ n) (σ x)))
      (φ (σ (expAdjoint a u x))) := by
    simp only [← hn]
    exact h1
  rw [map_sub, h3.unique h2, sub_self]

/-- A gauge step from a map that is meromorphic on the plane can be taken back. -/
theorem isGaugeStep_symm {r r' : ℂ → g ⊗[ℂ] g} (hr : IsMeromorphicMapOn r Set.univ)
    (h : IsGaugeStep r r') : IsGaugeStep r' r := by
  obtain ⟨c, lam, σ, a, ha, heq⟩ := h
  have hlam := lam.ne_zero
  have heq' := fun z => eventually_nhdsNE_of_codiscrete heq z
  have hscale : ∀ {d : ℂ}, d ≠ 0 → ∀ z : ℂ, Tendsto (fun w => d * w) (𝓝[≠] z) (𝓝[≠] (d * z)) :=
    fun hd z => by simpa using tendsto_affine_nhdsNE hd 0 z
  have hb : ∀ (t : g ⊗[ℂ] g) v, ⁅a, LinearMap.rTensor g (expAdjoint a v) t⁆ =
      LinearMap.rTensor g (expAdjoint a v) ⁅a, t⁆ := fun t v => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]
    | tmul x y =>
      have hv : expAdjoint a v a = a := by simpa using expAdjoint_eigenvector a a 0 v (by simp)
      simp only [LinearMap.rTensor_tmul, TensorProduct.LieModule.lie_tmul_right, map_add]
      rw [expAdjoint_lie a a x v, hv]
  have hσ : ∀ t : g ⊗[ℂ] g, ⁅σ a, TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g) t⁆ =
      TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g) ⁅a, t⁆ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]
    | tmul x y =>
      simp [TensorProduct.LieModule.lie_tmul_right, LieEquiv.map_lie]
  refine ⟨c⁻¹, lam⁻¹, σ.symm, -(lam : ℂ)⁻¹ • σ a, fun u hu => ?_, ?_⟩
  · refine lie_eq_zero_of_eventually hu ?_
    filter_upwards [heq' u, (hscale hlam u).eventually ((eventually_isRegularAt _).2 hr)]
      with z hz hz'
    rw [smul_lie, hz, Units.smul_def, lie_smul, hσ, hb, ha _ hz', map_zero, map_zero, smul_zero,
      smul_zero]
  · refine mem_codiscrete.2 fun u => disjoint_principal_right.2 ?_
    rw [compl_compl]
    filter_upwards [(hscale (inv_ne_zero hlam) u).eventually (heq' _)] with z hz
    have key : ∀ t, TensorProduct.map (σ.symm : g →ₗ[ℂ] g) (σ.symm : g →ₗ[ℂ] g)
        (LinearMap.rTensor g (expAdjoint (-(lam : ℂ)⁻¹ • σ a) z)
          (TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g)
            (LinearMap.rTensor g (expAdjoint a ((lam : ℂ)⁻¹ * z)) t))) = t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul x y =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
          LieEquiv.coe_toLinearEquiv]
        rw [expAdjoint_smul, ← expAdjoint_map, ← expAdjoint_add, σ.symm_apply_apply,
          σ.symm_apply_apply, neg_mul, neg_add_cancel, expAdjoint_zero]
    change r z = _
    rw [Units.val_inv_eq_inv_val, hz, Units.smul_def c, map_smul, map_smul, key, ← Units.smul_def,
      inv_smul_smul, mul_inv_cancel_left₀ hlam]

/-- Values at poles play no role: a gauge step leads from `u⁻¹ (e ⊗ f)` with the value `f ⊗ f`, which
`h` does not annihilate, at the pole to its twist by `h` with the value `0` there. -/
theorem isGaugeStep_pole :
    IsGaugeStep
      (fun u : ℂ => if u = 0 then Sl2Chevalley.f ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ
        else u⁻¹ • (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ))
      fun u => (u⁻¹ * Complex.exp (u * 2)) • (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ) := by
  refine ⟨1, 1, LieEquiv.refl, Sl2Chevalley.h ℂ, fun u hu => ?_, ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu0
    · exfalso
      let F := TensorProduct.dualDistrib ℂ (SpecialLinear.sl (Fin 2) ℂ)
        (SpecialLinear.sl (Fin 2) ℂ)
        ((Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2) ∘ₗ
            (SpecialLinear.sl (Fin 2) ℂ).incl.toLinearMap) ⊗ₜ
          (Matrix.entryLinearMap ℂ ℂ (1 : Fin 2) (0 : Fin 2) ∘ₗ
            (SpecialLinear.sl (Fin 2) ℂ).incl.toLinearMap))
      have h := (hu F).continuousAt
      have hF : (fun u : ℂ => F (if u = 0 then Sl2Chevalley.f ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ
          else u⁻¹ • (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ))) = fun u => u⁻¹ := by
        funext u
        by_cases hu : u = 0 <;>
          simp [F, hu, Sl2Chevalley.e, Sl2Chevalley.f, SpecialLinear.val_single]
      rw [hF] at h
      exact NormedField.continuousAt_inv.1 h rfl
    · simp only [if_neg hu0]
      rw [lie_smul, TensorProduct.LieModule.lie_tmul_right, Sl2Chevalley.lie_h_e,
        Sl2Chevalley.lie_h_f, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', add_neg_cancel, smul_zero]
  · refine mem_codiscrete.2 fun v => disjoint_principal_right.2 ?_
    rw [compl_compl]
    have hne : ∀ᶠ z in 𝓝[≠] v, z ≠ 0 := by
      rcases eq_or_ne v 0 with rfl | hv
      · exact eventually_mem_nhdsWithin
      · exact (eventually_ne_nhds hv).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne] with z hz
    change (z⁻¹ * Complex.exp (z * 2)) • _ = _
    simp only [Units.val_one, one_mul, if_neg hz, map_smul, LinearMap.rTensor_tmul,
      expAdjoint_eigenvector _ _ _ z (Sl2Chevalley.lie_h_e ℂ), TensorProduct.map_tmul,
      TensorProduct.smul_tmul', one_smul, smul_smul]
    rfl

/-- In two variables a gauge step is `r' (u - v) = c (φ u ⊗ φ v)(r (μ (u - v)))` for an entire
family `φ` of automorphisms, at the points where both maps are regular. -/
theorem isGaugeStep_two_variable {r r' : ℂ → g ⊗[ℂ] g}
    (h : IsGaugeStep r r') :
    ∃ (c μ : ℂ) (φ : ℂ → g ≃ₗ⁅ℂ⁆ g), c ≠ 0 ∧ μ ≠ 0 ∧
      (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧
      ∀ u v : ℂ, IsRegularAt r' (u - v) → IsRegularAt r (μ * (u - v)) →
        r' (u - v) =
          c • TensorProduct.map (φ u : g →ₗ[ℂ] g) (φ v : g →ₗ[ℂ] g) (r (μ * (u - v))) :=
  h.isHolomorphicallyEquivalent

/-- Constants, the identity and `z⁻¹` are rational. -/
theorem isRationalMap_examples {V : Type*} [AddCommGroup V] [Module ℂ V] (t : V) :
    IsRationalMap (fun _ : ℂ => t) ∧ IsRationalMap (fun z : ℂ => z • t) ∧
      IsRationalMap fun z : ℂ => z⁻¹ • t := by
  refine ⟨⟨1, Finsupp.single 0 t, one_ne_zero, fun z _ => ?_⟩,
    ⟨1, Finsupp.single 1 t, one_ne_zero, fun z _ => ?_⟩,
    ⟨Polynomial.X, Finsupp.single 0 t, Polynomial.X_ne_zero, fun z _ => ?_⟩⟩ <;> simp

/-- The constant `1` is rational. -/
theorem one_rational : IsRationalMap fun _ : ℂ => (1 : ℂ) := (isRationalMap_examples 1).1

/-- The inverse is rational. -/
theorem inv_rational : IsRationalMap fun z : ℂ => z⁻¹ := by
  simpa using (isRationalMap_examples (1 : ℂ)).2.2

/-- A simple pole may lie at any point. -/
theorem simplePole_rational (a : ℂ) : IsRationalMap fun z : ℂ => (z - a)⁻¹ :=
  ⟨Polynomial.X - Polynomial.C a, Finsupp.single 0 1, Polynomial.X_sub_C_ne_zero a,
    fun z _ => by simp⟩

/-- The exponential is not rational. -/
theorem not_isRationalMap_exp : ¬IsRationalMap fun z : ℂ => Complex.exp z := by
  rintro ⟨q, p, hq, h⟩
  let P : Polynomial ℂ := p.sum fun i v => Polynomial.C v * Polynomial.X ^ i
  have hP : ∀ z : ℂ, P.eval z = p.sum fun i v => z ^ i • v := fun z => by
    simp only [P, Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, mul_comm]
  have key : ∀ z : ℂ, q.eval z ≠ 0 → q.eval z * Complex.exp z = P.eval z := fun z hz => by
    have h' : Complex.exp z = (q.eval z)⁻¹ • p.sum fun i v => z ^ i • v := h z hz
    rw [h', hP, smul_eq_mul, mul_inv_cancel_left₀ hz]
  have hfin : {z : ℂ | q.eval z = 0}.Finite :=
    (q.roots.toFinset.finite_toSet).subset fun z hz => by simpa [hq] using hz
  have hinj : Function.Injective fun n : ℕ => (n : ℂ) * (2 * Real.pi * Complex.I) := fun m n e => by
    simpa using e
  have hqP : q = P := Polynomial.eq_of_infinite_eval_eq q P <| Set.Infinite.mono
    (fun z hz => by
      obtain ⟨⟨n, rfl⟩, hz0⟩ := hz
      have := key _ hz0
      rwa [Complex.exp_nat_mul_two_pi_mul_I, mul_one] at this)
    ((Set.infinite_range_of_injective hinj).sdiff hfin)
  subst hqP
  have hinj' : Function.Injective fun n : ℕ => (n : ℂ) + 1 := fun m n e => by simpa using e
  refine (Set.infinite_range_of_injective hinj').sdiff hfin |>.nonempty.elim ?_
  rintro z ⟨⟨n, rfl⟩, hz0⟩
  have h1 := key _ hz0
  rw [mul_eq_left₀ hz0] at h1
  have h2 : Real.exp ((n : ℝ) + 1) = 1 := by
    have := congrArg Complex.re h1
    simpa [Complex.exp_re] using this
  have h3 := Real.add_one_lt_exp (show ((n : ℝ) + 1) ≠ 0 by positivity)
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The product of a polynomial and of a polynomial with coefficients in a space. -/
theorem exists_mul {V : Type*} [AddCommGroup V] [Module ℂ V] (P : Polynomial ℂ) (p : ℕ →₀ V) :
    ∃ p' : ℕ →₀ V, ∀ z : ℂ,
      (p'.sum fun i v => z ^ i • v) = P.eval z • p.sum fun i v => z ^ i • v := by
  refine ⟨∑ i ∈ P.support, ∑ j ∈ p.support, Finsupp.single (i + j) (P.coeff i • p j),
    fun z => ?_⟩
  rw [← Finsupp.sum_finsetSum_index (fun i => by simp) (fun i v w => by simp [smul_add]),
    Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.sum_finsetSum_index (fun i => by simp) (fun i v w => by simp [smul_add]),
    Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.sum_single_index (by simp), pow_add, smul_smul, smul_smul]
  ring_nf

/-- A map that agrees with a rational one off finitely many points is rational. -/
theorem isRationalMap_congr {V : Type*} [AddCommGroup V] [Module ℂ V] {f f' : ℂ → V}
    (hf : IsRationalMap f) (S : Finset ℂ) (hS : ∀ z ∉ S, f' z = f z) : IsRationalMap f' := by
  obtain ⟨q, p, hq, h⟩ := hf
  let P : Polynomial ℂ := ∏ x ∈ S, (Polynomial.X - Polynomial.C x)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => Polynomial.X_sub_C_ne_zero x
  obtain ⟨p', hp'⟩ := exists_mul P p
  refine ⟨q * P, p', mul_ne_zero hq hP, fun z hz => ?_⟩
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hz
  have hzS : z ∉ S := fun hzS => hz.2 <| by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hzS (by simp)
  rw [hS z hzS, h z hz.1, Polynomial.eval_mul, hp', mul_inv, smul_smul, mul_assoc,
    inv_mul_cancel₀ hz.2, mul_one]

/-- A change of the value at a pole keeps a map rational. -/
theorem isRationalMap_pole_value {V : Type*} [AddCommGroup V] [Module ℂ V] (t w : V) :
    IsRationalMap fun z : ℂ => if z = 0 then w else z⁻¹ • t :=
  isRationalMap_congr (isRationalMap_examples t).2.2 {0} fun z hz => by
    rw [Finset.mem_singleton] at hz
    simp [hz]

/-- Rational maps are closed under sums and under linear maps. -/
theorem isRationalMap_add_map {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {f f' : ℂ → V} (hf : IsRationalMap f) (hf' : IsRationalMap f')
    (L : V →ₗ[ℂ] W) :
    IsRationalMap (fun z => f z + f' z) ∧ IsRationalMap fun z => L (f z) := by
  obtain ⟨q, p, hq, h⟩ := hf
  obtain ⟨q', p', hq', h'⟩ := hf'
  constructor
  · obtain ⟨s, hs⟩ := exists_mul q' p
    obtain ⟨s', hs'⟩ := exists_mul q p'
    refine ⟨q * q', s + s', mul_ne_zero hq hq', fun z hz => ?_⟩
    rw [Polynomial.eval_mul, mul_ne_zero_iff] at hz
    beta_reduce
    rw [h z hz.1, h' z hz.2, Finsupp.sum_add_index' (fun i => smul_zero _)
      (fun i v w => smul_add _ v w), hs, hs', Polynomial.eval_mul, smul_add, smul_smul, smul_smul,
      mul_inv, mul_assoc, inv_mul_cancel₀ hz.2, mul_one, mul_comm (q.eval z)⁻¹, mul_assoc,
      inv_mul_cancel₀ hz.1, mul_one]
  · refine ⟨q, p.mapRange L (map_zero L), hq, fun z hz => ?_⟩
    beta_reduce
    rw [h z hz, map_smul, Finsupp.sum_mapRange_index fun i => smul_zero _, map_finsuppSum]
    simp only [map_smul]

/-- A complex function is rational exactly when, off a finite set, its values are those of an
element of Mathlib's field of rational functions. -/
theorem isRationalMap_iff_ratFunc {f : ℂ → ℂ} :
    IsRationalMap f ↔
      ∃ (R : RatFunc ℂ) (S : Finset ℂ), ∀ z ∉ S, f z = R.eval (RingHom.id ℂ) z := by
  constructor
  · rintro ⟨q, p, hq, h⟩
    let P : Polynomial ℂ := p.sum fun i v => Polynomial.C v * Polynomial.X ^ i
    have hP : ∀ z : ℂ, P.eval z = p.sum fun i v => z ^ i • v := fun z => by
      simp only [P, Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, mul_comm]
    have hq' : algebraMap (Polynomial ℂ) (RatFunc ℂ) q ≠ 0 := by simpa using hq
    let R : RatFunc ℂ := algebraMap _ _ P / algebraMap _ _ q
    refine ⟨R, q.roots.toFinset ∪ R.denom.roots.toFinset, fun z hz => ?_⟩
    rw [Finset.mem_union, not_or, Multiset.mem_toFinset, Multiset.mem_toFinset,
      Polynomial.mem_roots hq, Polynomial.mem_roots R.denom_ne_zero] at hz
    have hR : R * algebraMap _ _ q = algebraMap _ _ P := div_mul_cancel₀ _ hq'
    have hR := congrArg (RatFunc.eval (RingHom.id ℂ) z) hR
    rw [RatFunc.eval_mul (hx := by simpa [Polynomial.eval₂_id] using hz.2)
      (hy := by simp [RatFunc.denom_algebraMap]), RatFunc.eval_algebraMap,
      RatFunc.eval_algebraMap] at hR
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_id, hP] at hR
    have hz1 : q.eval z ≠ 0 := hz.1
    rw [h z hz1, ← hR, smul_eq_mul, mul_comm (RatFunc.eval _ _ _), inv_mul_cancel_left₀ hz1]
  · rintro ⟨R, S, h⟩
    refine isRationalMap_congr ?_ S h
    obtain ⟨p, hp⟩ := exists_mul R.num (Finsupp.single 0 (1 : ℂ))
    refine ⟨R.denom, p, R.denom_ne_zero, fun z _ => ?_⟩
    rw [hp]
    simp [RatFunc.eval, Polynomial.eval₂_id, div_eq_inv_mul]

/-- A map to a finite dimensional space is rational exactly when all its coordinates are. -/
theorem isRationalMap_iff_dual {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : ℂ → V} : IsRationalMap f ↔ ∀ φ : Dual ℂ V, IsRationalMap fun z => φ (f z) := by
  refine ⟨fun h φ => (isRationalMap_add_map h h φ).2, fun h => ?_⟩
  let b := finBasis ℂ V
  have key : ∀ S : Finset (Fin (finrank ℂ V)),
      IsRationalMap fun z => ∑ i ∈ S, b.coord i (f z) • b i := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using (isRationalMap_examples (0 : V)).1
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      have := (isRationalMap_add_map (h (b.coord i)) (h (b.coord i))
        (LinearMap.toSpanSingleton ℂ V (b i))).2
      exact (isRationalMap_add_map this ih LinearMap.id).1
  simpa [b.sum_repr] using key Finset.univ

section Solutions

open UniversalEnvelopingAlgebra

omit [FiniteDimensional ℂ g] in
/-- Automorphisms of `g` act on the factors of the tensor powers of the enveloping algebra. -/
theorem exists_tensorPower_map {n : ℕ} (φ : Fin n → g ≃ₗ⁅ℂ⁆ g) :
    ∃ Φ : (⨂[ℂ] (_ : Fin n), UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ]
        ⨂[ℂ] (_ : Fin n), UniversalEnvelopingAlgebra ℂ g,
      ∀ (i j : Fin n) (t : g ⊗[ℂ] g), Φ (legPair ℂ g n i j t) =
        legPair ℂ g n i j (TensorProduct.map (φ i : g →ₗ[ℂ] g) (φ j : g →ₗ[ℂ] g) t) := by
  let ψ : ∀ i : Fin n, UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ g :=
    fun i => lift ℂ ((ι ℂ).comp (φ i : g →ₗ⁅ℂ⁆ g))
  let Φ := PiTensorProduct.liftCommute (R := ℂ)
    (A := fun _ : Fin n => UniversalEnvelopingAlgebra ℂ g)
    (fun i => (PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra ℂ g) i).comp (ψ i))
    (fun _ _ hij a b => single_commute ℂ g n hij _ _)
  have h1 : ∀ i x, Φ (legι ℂ g n i x) = legι ℂ g n i (φ i x) := fun i x => by
    refine (PiTensorProduct.liftCommute_single _ _ i _).trans ?_
    simp [ψ, legι_apply]
  refine ⟨Φ, fun i j t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [TensorProduct.map_tmul, legPair_tmul, legPair_tmul, map_mul, h1, h1]
    rfl

/-- A bilinear function of two regular maps is analytic. -/
theorem analyticAt_bilin {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) {A B : ℂ → V} {u : ℂ} (hA : IsRegularAt A u) (hB : IsRegularAt B u) :
    AnalyticAt ℂ (fun z => β (A z) (B z)) u := by
  rw [funext fun z => β.eq_sum_sum_coord_mul (Module.finBasis ℂ V) (A z) (B z)]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hA _).mul ((hB _).mul analyticAt_const)

/-- Gauge steps carry maps that are meromorphic on the plane to such maps. -/
theorem isMeromorphicMapOn_of_isGaugeStep {r r' : ℂ → g ⊗[ℂ] g}
    (hr : IsMeromorphicMapOn r Set.univ) (h : IsGaugeStep r r') :
    IsMeromorphicMapOn r' Set.univ := by
  obtain ⟨c, μ, σ, a, -, heq⟩ := h
  obtain ⟨φ, hφ, -, hφd⟩ := exists_expAdjoint_path a
  intro ψ z _
  let b := Module.finBasis ℂ (g ⊗[ℂ] g)
  let χ : Dual ℂ (g ⊗[ℂ] g) := ((c : ℂ) • ψ) ∘ₗ TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g)
  have h1 : MeromorphicAt (fun u => ∑ k, b.coord k (r (μ * u)) *
      χ (TensorProduct.map (φ u : g →ₗ[ℂ] g) (LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g) (b k))) z :=
    MeromorphicAt.fun_sum fun k _ => MeromorphicAt.mul
      ((hr (b.coord k) (μ * z) trivial).comp_analyticAt (analyticAt_const.mul analyticAt_id))
      ((differentiable_map_path φ (fun _ => LieEquiv.refl) hφd
        (fun _ _ => differentiable_const _) χ (b k)).analyticAt z).meromorphicAt
  refine h1.congr ?_
  filter_upwards [eventually_nhdsNE_of_codiscrete heq z] with u hu
  rw [hu, Units.smul_def, ← hφ]
  conv_rhs => rw [← b.sum_repr (r (μ * u))]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * (c * ψ (TensorProduct.map _ _ (TensorProduct.map _ LinearMap.id (b k)))) = _
  rw [LinearMap.rTensor, Basis.coord_apply]
  ring

/-- Gauge steps carry solutions of the classical Yang–Baxter equation on the plane to solutions. -/
theorem isDifferenceYangBaxterSolution_of_isGaugeStep {r r' : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r Set.univ) (h : IsGaugeStep r r') :
    IsDifferenceYangBaxterSolution r' Set.univ := by
  have hmer := isMeromorphicMapOn_of_isGaugeStep hr.1 h
  obtain ⟨c, μ, φ, hc, hμ, -, he⟩ := h.isHolomorphicallyEquivalent
  refine ⟨hmer, fun u₁ u₂ u₃ _ _ _ h12 h13 h23 => ?_⟩
  intro r₁₂ r₁₃ r₂₃
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_
  -- the commutators along the line `(u₁ + 2 s, u₂ + s, u₃)`
  let β (i j k l : Fin 3) : (g ⊗[ℂ] g) →ₗ[ℂ] (g ⊗[ℂ] g) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun s t => ψ (legPair ℂ g 3 i j s * legPair ℂ g 3 k l t -
        legPair ℂ g 3 k l t * legPair ℂ g 3 i j s))
      (fun s s' t => by simp only [map_add, add_mul, mul_add, map_sub]; ring)
      (fun a s t => by
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub])
      (fun s t t' => by simp only [map_add, add_mul, mul_add, map_sub]; ring)
      (fun a s t => by
        simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub])
  let F : ℂ → ℂ := fun s => β 0 1 0 2 (r' (u₁ - u₂ + 1 * s)) (r' (u₁ - u₃ + 2 * s)) +
    β 0 1 1 2 (r' (u₁ - u₂ + 1 * s)) (r' (u₂ - u₃ + 1 * s)) +
    β 0 2 1 2 (r' (u₁ - u₃ + 2 * s)) (r' (u₂ - u₃ + 1 * s))
  have hF0 : F 0 = ψ ((r₁₂ * r₁₃ - r₁₃ * r₁₂) + (r₁₂ * r₂₃ - r₂₃ * r₁₂) +
      (r₁₃ * r₂₃ - r₂₃ * r₁₃)) := by
    simp [F, β, r₁₂, r₁₃, r₂₃]
  have hreg : ∀ {u k : ℂ}, IsRegularAt r' u → IsRegularAt (fun s => r' (u + k * s)) 0 := fun hu =>
    IsRegularAt.comp_affine (by simpa using hu)
  have hF : ContinuousAt F 0 := by
    refine AnalyticAt.continuousAt (𝕜 := ℂ) ?_
    exact ((analyticAt_bilin _ (hreg h12) (hreg h13)).add
      (analyticAt_bilin _ (hreg h12) (hreg h23))).add (analyticAt_bilin _ (hreg h13) (hreg h23))
  rw [← hF0]
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
    (hF.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds ?_
  have hnear : ∀ {u k : ℂ}, IsRegularAt r' u → k ≠ 0 →
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsRegularAt r' (u + k * s) ∧ IsRegularAt r (μ * (u + k * s)) := by
    intro u k hu hk
    have h1 := tendsto_affine_nhdsNE hk u 0
    rw [mul_zero, zero_add] at h1
    have h2 := tendsto_affine_nhdsNE hμ 0 u
    simp only [add_zero] at h2
    filter_upwards [h1.eventually (((eventually_isRegularAt u).1 hu).filter_mono
      nhdsWithin_le_nhds), h1.eventually (h2.eventually ((eventually_isRegularAt (μ * u)).2 hr.1))]
      with s hs hs'
    rw [add_comm u]
    exact ⟨hs, hs'⟩
  filter_upwards [hnear h12 one_ne_zero, hnear h13 two_ne_zero, hnear h23 one_ne_zero]
    with s h12 h13 h23
  have e12 : u₁ - u₂ + 1 * s = u₁ + 2 * s - (u₂ + s) := by ring
  have e13 : u₁ - u₃ + 2 * s = u₁ + 2 * s - u₃ := by ring
  have e23 : u₂ - u₃ + 1 * s = u₂ + s - u₃ := by ring
  rw [e12] at h12
  rw [e13] at h13
  rw [e23] at h23
  have hsol := hr.2 (μ * (u₁ + 2 * s)) (μ * (u₂ + s)) (μ * u₃) trivial trivial trivial
    (by rw [← mul_sub]; exact h12.2) (by rw [← mul_sub]; exact h13.2)
    (by rw [← mul_sub]; exact h23.2)
  obtain ⟨Φ, hΦ⟩ := exists_tensorPower_map ![φ (u₁ + 2 * s), φ (u₂ + s), φ u₃]
  have k12 := hΦ 0 1 (r (μ * (u₁ + 2 * s - (u₂ + s))))
  have k13 := hΦ 0 2 (r (μ * (u₁ + 2 * s - u₃)))
  have k23 := hΦ 1 2 (r (μ * (u₂ + s - u₃)))
  simp only [← mul_sub] at hsol
  simp only [Matrix.cons_val] at k12 k13 k23
  simp only [F, β, e12, e13, e23, he _ _ h12.1 h12.2, he _ _ h13.1 h13.2, he _ _ h23.1 h23.2,
    LinearMap.mk₂_apply, map_smul, ← k12, ← k13, ← k23, smul_mul_smul_comm, ← smul_sub, ← map_mul,
    ← map_sub, ← map_add, ← smul_add]
  exact (congrArg (fun x => (c * c) • ψ (Φ x)) hsol).trans (by simp)

/-- Gauge steps carry nondegenerate meromorphic maps to nondegenerate ones. -/
theorem isNondegenerateOn_of_isGaugeStep {r r' : ℂ → g ⊗[ℂ] g}
    (hr : IsMeromorphicMapOn r Set.univ) (hnd : IsNondegenerateOn r Set.univ)
    (h : IsGaugeStep r r') : IsNondegenerateOn r' Set.univ := by
  have hr' := isMeromorphicMapOn_of_isGaugeStep hr h
  obtain ⟨c, μ, φ, hc, hμ, -, he⟩ := h.isHolomorphicallyEquivalent
  obtain ⟨u, -, hu, hbij⟩ := hnd
  let D : g ⊗[ℂ] g →ₗ[ℂ] (Dual ℂ g →ₗ[ℂ] g) :=
    dualTensorHom ℂ (Dual ℂ g) g ∘ₗ (Dual.eval ℂ g).rTensor g
  have hD : ∀ (A B : g ≃ₗ⁅ℂ⁆ g) t ξ, D (TensorProduct.map (A : g →ₗ[ℂ] g) (B : g →ₗ[ℂ] g) t) ξ =
      B (D t (ξ ∘ₗ (A : g →ₗ[ℂ] g))) := fun A B t ξ => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul x y => simp [D]
  let b := Module.finBasis ℂ g
  let δ : g ⊗[ℂ] g → ℂ := fun t => LinearMap.det (D t ∘ₗ (b.toDualEquiv : g →ₗ[ℂ] Dual ℂ g))
  have hδ : ∀ t, δ t ≠ 0 ↔ Function.Bijective (D t) := fun t => by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
    exact b.toDualEquiv.bijective.of_comp_iff _
  have hev : ∀ᶠ z in 𝓝 u, Function.Bijective (D (r z)) := by
    simp only [← hδ]
    refine ContinuousAt.eventually_ne ?_ ((hδ _).2 hbij)
    simp only [δ, ← LinearMap.det_toMatrix b, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine AnalyticAt.continuousAt (𝕜 := ℂ) (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_))
    let L : Dual ℂ (g ⊗[ℂ] g) :=
      b.coord (σ i) ∘ₗ LinearMap.applyₗ (b.toDualEquiv (b i)) ∘ₗ D
    refine (hu L).congr (Eventually.of_forall fun z => ?_)
    simp [L, LinearMap.toMatrix_apply]
  have h1 := tendsto_affine_nhdsNE hμ 0 (μ⁻¹ * u)
  simp only [add_zero, mul_inv_cancel_left₀ hμ] at h1
  obtain ⟨w, hw1, hw2, hw3⟩ := ((h1.eventually (hev.filter_mono nhdsWithin_le_nhds)).and
    ((h1.eventually ((eventually_isRegularAt u).2 hr)).and
      ((eventually_isRegularAt (μ⁻¹ * u)).2 hr'))).exists
  refine ⟨w, trivial, hw3, ?_⟩
  have h2 := he w 0 (by simpa using hw3) (by simpa using hw2)
  rw [sub_zero] at h2
  have h3 : ⇑(D (r' w)) = LinearEquiv.smulOfNeZero ℂ g c hc ∘ φ 0 ∘ D (r (μ * w)) ∘
      (φ w).toLinearEquiv.dualMap := by
    funext ξ
    rw [h2, map_smul, LinearMap.smul_apply, hD]
    rfl
  change Function.Bijective (D (r' w))
  rw [h3]
  exact (LinearEquiv.bijective _).comp ((φ 0).bijective.comp (hw1.comp (LinearEquiv.bijective _)))

end Solutions

/-- A chain of steps and of inverse steps through meromorphic maps is an equivalence by a
holomorphic family of automorphisms. -/
theorem isHolomorphicallyEquivalent_of_eqvGen
    {r r' : {r : ℂ → g ⊗[ℂ] g // IsMeromorphicMapOn r Set.univ}}
    (h : Relation.EqvGen (fun s s' => IsGaugeStep s.1 s'.1) r r') :
    IsHolomorphicallyEquivalent r.1 r'.1 := by
  induction h with
  | rel _ _ h => exact h.isHolomorphicallyEquivalent
  | refl r =>
    exact (isGaugeStep_rescale r.1 one_ne_zero one_ne_zero).1.isHolomorphicallyEquivalent
  | symm _ _ _ h => exact h.symm
  | trans _ r' _ _ _ h h' => exact h.trans h' r'.2

section Steps

open SpecialLinear Sl2Chevalley

/-- Yang's solution `t / u` for the Casimir tensor `t` of `sl₂`. -/
def yang (u : ℂ) : sl (Fin 2) ℂ ⊗[ℂ] sl (Fin 2) ℂ := u⁻¹ • casimirTensor (traceForm ℂ)

/-- Yang's solution after the gauge `exp (u ad x)`. -/
def yangGauge (x : sl (Fin 2) ℂ) (u : ℂ) : sl (Fin 2) ℂ ⊗[ℂ] sl (Fin 2) ℂ :=
  LinearMap.rTensor _ (expAdjoint x u) (yang u)

/-- The Killing form turns Yang's solution into the scalars `4 / u`. -/
theorem killingContract_yang (u : ℂ) (y : sl (Fin 2) ℂ) :
    killingContract ℂ _ (yang u) y = (4 * u⁻¹) • y := by
  rw [yang, casimirTensor_traceForm, map_smul, LinearMap.smul_apply, mul_comm, mul_smul]
  congr 1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, killingContract_tmul,
    killingForm_eq, traceForm_apply, smul_eq_mul]
  conv_rhs => rw [decomp ℂ y]
  simp [e, f, h, val_single, val_singleSubSingle, smul_smul]
  module

/-- Yang's solution is nondegenerate. -/
theorem isNondegenerateOn_yang : IsNondegenerateOn yang Set.univ := by
  refine ⟨1, trivial, fun φ => ?_, ?_⟩
  · simp only [yang, map_smul, smul_eq_mul]
    exact (analyticAt_id.inv one_ne_zero).mul analyticAt_const
  · set T := dualTensorHom ℂ (Dual ℂ (sl (Fin 2) ℂ)) (sl (Fin 2) ℂ)
      ((Dual.eval ℂ (sl (Fin 2) ℂ)).rTensor (sl (Fin 2) ℂ) (yang 1))
    have hT : ∀ ξ, T ξ = ξ (e ℂ) • f ℂ + ξ (f ℂ) • e ℂ + (2⁻¹ * ξ (h ℂ)) • h ℂ := fun ξ => by
      simp only [T, yang, inv_one, one_smul, casimirTensor_traceForm]
      simp [mul_smul]
    refine ⟨fun ξ η hξη => LinearMap.ext fun y => ?_, fun y => ⟨traceForm ℂ y, ?_⟩⟩
    · rw [hT, hT, ext_iff_val] at hξη
      simp [e, f, h, val_single, val_singleSubSingle] at hξη
      obtain ⟨h1, h2, h3⟩ : ξ (h ℂ) = η (h ℂ) ∧ ξ (f ℂ) = η (f ℂ) ∧ ξ (e ℂ) = η (e ℂ) := hξη
      rw [decomp ℂ y]
      simp only [map_add, map_smul, h1, h2, h3]
    · rw [hT, traceForm_apply, traceForm_apply, traceForm_apply]
      conv_rhs => rw [decomp ℂ y]
      simp [e, f, h, val_single, val_singleSubSingle]

/-- Every element annihilates Yang's solution. -/
theorem lie_yang (x : sl (Fin 2) ℂ) (u : ℂ) : ⁅x, yang u⁆ = 0 := by
  have := Sl2Chevalley.isSimple ℂ
  refine killingContract_injective (LinearMap.ext fun y => ?_)
  rw [killingContract_lie, killingContract_yang, killingContract_yang, lie_smul, sub_self]
  simp

/-- Every gauge of Yang's solution is one step from it. -/
theorem isGaugeStep_yangGauge (x : sl (Fin 2) ℂ) :
    IsGaugeStep yang (yangGauge x) ∧ IsGaugeStep (yangGauge x) yang := by
  have h1 : IsGaugeStep yang (yangGauge x) := by
    refine ⟨1, 1, LieEquiv.refl, x, fun u _ => lie_yang x u,
      Eventually.of_forall fun u => ?_⟩
    simp [yangGauge,
      show ((LieEquiv.refl : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ).toLinearEquiv.toLinearMap) =
        LinearMap.id from rfl]
  refine ⟨h1, isGaugeStep_symm (fun φ z _ => ?_) h1⟩
  simp only [yang, map_smul, smul_eq_mul]
  exact (MeromorphicAt.id z).inv.mul (MeromorphicAt.const _ z)

/-- In `sl₂`, the values of `exp (v ad e)`. -/
theorem expAdjoint_e (v : ℂ) (y : sl (Fin 2) ℂ) :
    expAdjoint (e ℂ) v y = y.val 1 0 • (f ℂ + v • h ℂ - v ^ 2 • e ℂ) + y.val 0 1 • e ℂ +
      y.val 0 0 • (h ℂ - (2 * v) • e ℂ) := by
  have he : expAdjoint (e ℂ) v (e ℂ) = e ℂ := by
    simpa using expAdjoint_eigenvector (e ℂ) (e ℂ) 0 v (by simp)
  have hh : expAdjoint (e ℂ) v (h ℂ) = h ℂ - (2 * v) • e ℂ := by
    rw [← lie_e_f, expAdjoint_lie, he, expAdjoint_e_f, lie_sub, lie_add, lie_smul, lie_smul,
      lie_self, smul_zero, sub_zero, ← lie_skew (e ℂ) (h ℂ), lie_h_e, lie_e_f]
    module
  conv_lhs => rw [decomp ℂ y]
  rw [map_add, map_add, map_smul, map_smul, map_smul, expAdjoint_e_f, he, hh]

/-- The gauges of Yang's solution by `e` and by `h / 2` are not one step from each other. -/
theorem not_isGaugeStep_yangGauge :
    ¬IsGaugeStep (yangGauge (e ℂ)) (yangGauge ((2⁻¹ : ℂ) • h ℂ)) := by
  rintro ⟨c₀, lam₀, σ, a, ha, heq⟩
  simp only [Units.smul_def] at heq
  have hlam := lam₀.ne_zero
  generalize (c₀ : ℂ) = c at heq
  generalize (lam₀ : ℂ) = lam at heq hlam
  have hk : ∀ x u y, killingContract ℂ _ (yangGauge x u) y = (4 * u⁻¹) • expAdjoint x u y :=
    fun x u y => by
      rw [yangGauge, killingContract_rTensor, LinearMap.comp_apply, killingContract_yang, map_smul]
  -- `a` is a multiple of `e`
  have hreg : IsRegularAt (yangGauge (e ℂ)) 1 := by
    intro φ
    have h1 : (fun u => φ (yangGauge (e ℂ) u)) = fun u => u⁻¹ *
        (φ (e ℂ ⊗ₜ f ℂ) + φ ((f ℂ + u • h ℂ - u ^ 2 • e ℂ) ⊗ₜ e ℂ) +
          2⁻¹ * φ ((h ℂ - (2 * u) • e ℂ) ⊗ₜ h ℂ)) := by
      funext u
      simp only [yangGauge, yang, casimirTensor_traceForm, map_smul, map_add,
        LinearMap.rTensor_tmul, expAdjoint_e]
      simp [e, f, h, val_single, val_singleSubSingle]
    rw [h1]
    simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add,
      map_sub, map_smul, smul_eq_mul]
    fun_prop (disch := norm_num)
  have hcomm : ∀ y, ⁅a, expAdjoint (e ℂ) 1 y⁆ = expAdjoint (e ℂ) 1 ⁅a, y⁆ := fun y => by
    have h1 := congrArg (fun t => killingContract ℂ _ t y) (ha 1 hreg)
    simp only [killingContract_lie, hk, map_zero, LinearMap.zero_apply, lie_smul, ← smul_sub] at h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (by norm_num))
  obtain ⟨α, rfl⟩ : ∃ α : ℂ, a = α • e ℂ := by
    have h1 := congrArg (fun z => z.val 0 1) (hcomm (e ℂ))
    have h2 := congrArg (fun z => z.val 0 1) (hcomm (h ℂ))
    simp only [expAdjoint_e] at h1 h2
    simp [e, f, h, val_single, val_singleSubSingle, Ring.lie_def, val_one_one] at h1
    simp [e, f, h, val_single, val_singleSubSingle, Ring.lie_def, val_one_one, Matrix.mul_apply,
      Fin.sum_univ_two, h1] at h2
    refine ⟨a.val 0 1, (decomp ℂ a).trans ?_⟩
    rw [h1, h2, zero_smul, zero_smul, zero_add, add_zero]
  -- the first gauge has polynomial coordinates, the second one an exponential
  let ξ : Dual ℂ (sl (Fin 2) ℂ) :=
    Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2) ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap
  have hξ : ξ (e ℂ) = 1 := by simp [ξ, e, val_single]
  obtain ⟨A, B, C, hABC⟩ : ∃ A B C : ℂ, ∀ v,
      ξ (σ (expAdjoint (e ℂ) v (σ.symm (e ℂ)))) = A + B * v + C * v ^ 2 := by
    let η : Dual ℂ (sl (Fin 2) ℂ) := ξ ∘ₗ (σ : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ)
    let x := σ.symm (e ℂ)
    refine ⟨x.val 1 0 * η (f ℂ) + x.val 0 1 * η (e ℂ) + x.val 0 0 * η (h ℂ),
      x.val 1 0 * η (h ℂ) - 2 * x.val 0 0 * η (e ℂ), -(x.val 1 0 * η (e ℂ)), fun v => ?_⟩
    change η (expAdjoint (e ℂ) v x) = _
    rw [expAdjoint_e]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    ring
  have hexp : ∀ z, Complex.exp z = c * lam⁻¹ *
      (A + B * ((α + lam) * z) + C * ((α + lam) * z) ^ 2) := by
    intro z
    have hne : ∀ᶠ u in 𝓝[≠] z, u ≠ 0 := by
      rcases eq_or_ne z 0 with rfl | hz
      · exact eventually_mem_nhdsWithin
      · exact (eventually_ne_nhds hz).filter_mono nhdsWithin_le_nhds
    have hp : Continuous fun z => c * lam⁻¹ *
        (A + B * ((α + lam) * z) + C * ((α + lam) * z) ^ 2) := by fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z)
      ((Complex.continuous_exp.tendsto z).mono_left nhdsWithin_le_nhds)
      ((hp.tendsto z).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_nhdsNE_of_codiscrete heq z, hne] with u hu hu0
    have h1 := congrArg (fun t => ξ (killingContract ℂ _ t (e ℂ))) hu
    have h2 : ⁅(2⁻¹ : ℂ) • h ℂ, e ℂ⁆ = (1 : ℂ) • e ℂ := by
      rw [smul_lie, lie_h_e, smul_smul, inv_mul_cancel₀ two_ne_zero]
    simp only [hk, expAdjoint_eigenvector _ _ _ u h2, map_smul, LinearMap.smul_apply,
      killingContract_map_lieEquiv, killingContract_rTensor, LinearMap.comp_apply] at h1
    rw [expAdjoint_smul, ← expAdjoint_add, ← add_mul, hABC, hξ] at h1
    simp only [smul_eq_mul, mul_one] at h1
    field_simp at h1 ⊢
    linear_combination h1
  refine not_isRationalMap_exp ⟨1, Finsupp.single 0 (c * lam⁻¹ * A) +
    Finsupp.single 1 (c * lam⁻¹ * (B * (α + lam))) +
    Finsupp.single 2 (c * lam⁻¹ * (C * (α + lam) ^ 2)), one_ne_zero, fun z _ => ?_⟩
  rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]),
    Finsupp.sum_add_index' (by simp) (by simp [mul_add]), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  beta_reduce
  rw [hexp]
  simp only [Polynomial.eval_one, inv_one, smul_eq_mul]
  ring

/-- Two gauge steps in a row need not be one, even on nondegenerate solutions: two lead from the gauge
of Yang's solution by `e` through Yang's solution to its gauge by `h / 2`, and one does not.  A
holomorphic family of automorphisms does. -/
theorem not_isGaugeStep_trans :
    ∃ r r' r'' : ℂ → sl (Fin 2) ℂ ⊗[ℂ] sl (Fin 2) ℂ,
      (∀ s ∈ [r, r', r''], IsDifferenceYangBaxterSolution s Set.univ ∧
        IsNondegenerateOn s Set.univ) ∧
      IsGaugeStep r r' ∧ IsGaugeStep r' r'' ∧ ¬IsGaugeStep r r'' ∧
      IsHolomorphicallyEquivalent r r'' := by
  have hY : IsDifferenceYangBaxterSolution yang Set.univ := SpectralSanity.isSolution_yang_sl2
  have hg : ∀ x, IsDifferenceYangBaxterSolution (yangGauge x) Set.univ ∧
      IsNondegenerateOn (yangGauge x) Set.univ := fun x =>
    ⟨isDifferenceYangBaxterSolution_of_isGaugeStep hY (isGaugeStep_yangGauge x).1,
      isNondegenerateOn_of_isGaugeStep hY.1 isNondegenerateOn_yang
        (isGaugeStep_yangGauge x).1⟩
  have h1 := (isGaugeStep_yangGauge (e ℂ)).2
  have h2 := (isGaugeStep_yangGauge ((2⁻¹ : ℂ) • h ℂ)).1
  refine ⟨_, yang, _, ?_, h1, h2, not_isGaugeStep_yangGauge,
    h1.isHolomorphicallyEquivalent.trans h2.isHolomorphicallyEquivalent hY.1⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨hg _, ⟨hY, isNondegenerateOn_yang⟩, hg _⟩

end Steps

end LieAlgebra.TrichotomySanity

end

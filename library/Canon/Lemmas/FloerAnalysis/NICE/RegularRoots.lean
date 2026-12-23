/-
Simple roots of monic polynomials as functions of the lower coefficients.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.Lemmas.SymmetricProduct.RootsOpen
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Simple roots as functions of the coefficients

The value at `r` of `X ^ n + c_{n-1} X ^ (n-1) + ⋯ + c_0` is `r ^ n` plus the value `lowerValue c r`
of the lower part, which is linear in `c`.  Near a simple root the roots form an analytic branch,
and the derivative of a root along a change of coefficients is the lower value of the change,
divided by minus the derivative of the polynomial.
-/

open Set Filter Topology Polynomial SymmetricProductSpace
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {n : ℕ} {c : Fin n → ℂ} {r : ℂ}

/-- Bookkeeping for this folder: the value at `r` of the polynomial with the lower coefficients
`c` and no leading term. -/
def lowerValue (c : Fin n → ℂ) (r : ℂ) : ℂ := ∑ i : Fin n, c i * r ^ (i : ℕ)

/-- Bookkeeping for this folder: the value at `r` of the derivative of the monic polynomial with
the lower coefficients `c`. -/
def slopeValue (c : Fin n → ℂ) (r : ℂ) : ℂ := (derivative (monicPolynomial c)).eval r

/-- The roots are the zeros of the value. -/
theorem mem_roots_monicPolynomial_iff :
    r ∈ (monicPolynomial c).roots ↔ r ^ n + lowerValue c r = 0 := by
  rw [mem_roots_monicPolynomial, eval_monicPolynomial, lowerValue]

/-- At a root of a monic polynomial with distinct roots the derivative does not vanish. -/
theorem slopeValue_ne_zero (hr : r ∈ (monicPolynomial c).roots)
    (hnd : (monicPolynomial c).roots.Nodup) : slopeValue c r ≠ 0 := by
  classical
  intro h
  have h0 : (monicPolynomial c) ≠ 0 := (monic_X_pow_add_sum_fin c).ne_zero
  have h1 : 1 < (monicPolynomial c).rootMultiplicity r :=
    (one_lt_rootMultiplicity_iff_isRoot h0).2 ⟨isRoot_of_mem_roots hr, h⟩
  rw [← count_roots] at h1
  exact absurd h1 (not_lt.2 (Multiset.nodup_iff_count_le_one.1 hnd r))

/-- The derivative of the value with respect to coefficients and point together. -/
theorem hasFDerivAt_value {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {e : G → Fin n → ℂ}
    {ρ : G → ℂ} {a : G} {e' : G →L[𝕜] (Fin n → ℂ)} {ρ' : G →L[𝕜] ℂ} (he : HasFDerivAt e e' a)
    (hρ : HasFDerivAt ρ ρ' a) :
    ∃ L : G →L[𝕜] ℂ, HasFDerivAt (fun x => ρ x ^ n + lowerValue (e x) (ρ x)) L a ∧
      ∀ v, L v = slopeValue (e a) (ρ a) * ρ' v + lowerValue (e' v) (ρ a) := by
  have hpow : ∀ m : ℕ, HasFDerivAt (fun x => ρ x ^ m)
      (((m : ℂ) * ρ a ^ (m - 1)) • ρ') a := fun m =>
    (hasDerivAt_pow m (ρ a)).comp_hasFDerivAt a hρ
  have hcomp : ∀ i : Fin n, HasFDerivAt (fun x => e x i)
      ((ContinuousLinearMap.proj i).comp e') a := fun i => hasFDerivAt_pi'.1 he i
  refine ⟨_, (hpow n).fun_add (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hcomp i).mul (hpow i)), fun v => ?_⟩
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, slopeValue, lowerValue, monicPolynomial,
    derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul, eval_add, eval_mul,
    eval_pow, eval_X, eval_C, eval_finsetSum, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The derivative of a root**: along a change of coefficients a differentiable root moves so
that the derivative of the polynomial times its derivative cancels the lower value of the
change. -/
theorem slopeValue_mul_root_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {e : G → Fin n → ℂ} {ρ : G → ℂ} {a : G} {e' : G →L[ℝ] (Fin n → ℂ)} {ρ' : G →L[ℝ] ℂ}
    (he : HasFDerivAt e e' a) (hρ : HasFDerivAt ρ ρ' a)
    (hroot : ∀ᶠ x in 𝓝 a, ρ x ∈ (monicPolynomial (e x)).roots) (v : G) :
    slopeValue (e a) (ρ a) * ρ' v + lowerValue (e' v) (ρ a) = 0 := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_value he hρ
  have h0 := hL.unique ((hasFDerivAt_const (0 : ℂ) a).congr_of_eventuallyEq
    (hroot.mono fun x hx => mem_roots_monicPolynomial_iff.1 hx))
  rw [← hLv, h0]
  simp

/-- **The branch of a simple root**: near a simple root the roots are given by one analytic
function of the lower coefficients. -/
theorem exists_root_branch (hr : r ∈ (monicPolynomial c).roots) (hs : slopeValue c r ≠ 0) :
    ∃ ρ : (Fin n → ℂ) → ℂ, ρ c = r ∧ AnalyticAt ℂ ρ c ∧
      ∀ᶠ p in 𝓝 (c, r), p.2 ∈ (monicPolynomial p.1).roots → p.2 = ρ p.1 := by
  set F : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun p => (p.1, p.2 ^ n + lowerValue p.1 p.2)
  have hFc : ContDiff ℂ ω F := by
    refine contDiff_fst.prodMk ((contDiff_snd.pow n).add (ContDiff.sum fun i _ => ?_))
    exact ((contDiff_apply ℂ ℂ i).comp contDiff_fst).mul (contDiff_snd.pow _)
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_value
    (hasFDerivAt_fst (𝕜 := ℂ) (p := ((c, r) : (Fin n → ℂ) × ℂ))) hasFDerivAt_snd
  have hF : HasFDerivAt F ((ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod L) (c, r) :=
    hasFDerivAt_fst.prodMk hL
  set D : (Fin n → ℂ) × ℂ →L[ℂ] (Fin n → ℂ) × ℂ :=
    (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod L
  have hinj : Function.Injective (D : (Fin n → ℂ) × ℂ →ₗ[ℂ] (Fin n → ℂ) × ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : L v = 0 := congrArg Prod.snd hv
    rw [hLv] at h2
    simp [h1, lowerValue, hs] at h2
    exact Prod.ext h1 h2
  set Φ := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hΦ : HasFDerivAt F (Φ : (Fin n → ℂ) × ℂ →L[ℂ] (Fin n → ℂ) × ℂ) (c, r) :=
    hF.congr_fderiv (by ext v <;> rfl)
  set Ψ := hFc.contDiffAt.localInverse hΦ (by simp) with hΨdef
  have hr0 : r ^ n + lowerValue c r = 0 := mem_roots_monicPolynomial_iff.1 hr
  have hFcr : F (c, r) = (c, 0) := Prod.ext rfl hr0
  have hΨ0 : Ψ (c, 0) = (c, r) := by
    rw [← hFcr]; exact hFc.contDiffAt.localInverse_apply_image hΦ (by simp)
  refine ⟨fun e => (Ψ (e, 0)).2, by simp [hΨ0], ?_, ?_⟩
  · have h1 : ContDiffAt ℂ ω Ψ (F (c, r)) := hFc.contDiffAt.to_localInverse hΦ (by simp)
    rw [hFcr] at h1
    exact (contDiffAt_snd.comp c
      (h1.comp c (contDiffAt_id.prodMk contDiffAt_const))).analyticAt
  · filter_upwards [(hFc.contDiffAt.hasStrictFDerivAt' hΦ (by simp)).eventually_left_inverse]
      with p hp hmem
    have h1 : F p = (p.1, 0) := Prod.ext rfl (mem_roots_monicPolynomial_iff.1 hmem)
    rw [h1] at hp
    exact (congrArg Prod.snd hp).symm

end NICE

end FloerAnalysis

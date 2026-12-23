/-
A state is pure exactly when its GNS representation is irreducible.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.Analysis.CStarAlgebra.States

/-!
# Pure states and irreducible representations

A GNS representation of a pure state is irreducible. Conversely let `ω` be a state with an
irreducible GNS representation and suppose that it is a proper convex combination of two states, one
of them `φ`. The vectors of `φ` depend continuously on those of `ω`, through an operator `V` that
commutes with the representations. By Schur's lemma `V* V` is a scalar, so `φ` is a multiple of `ω`,
and the two are equal.

## Main results

* `Checks.PureStates.eq_of_dominated`: a state dominated by a multiple of `ω` is `ω`.
* `Checks.PureStates.isPureState_iff`: a state is pure exactly when its GNS representation is
  irreducible.
-/

noncomputable section

open CStarAlgebra StarAlgHom
open scoped InnerProductSpace ComplexOrder

universe u v

namespace Checks.PureStates

variable {A : Type u} [CStarAlgebra A]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ω φ : A →ₗ[ℂ] ℂ} {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}

/-- A state dominated by a multiple of a state with an irreducible GNS representation is equal to
that state. -/
theorem eq_of_dominated (h : π.IsGNSTriple ω Ω) (hω : ω 1 = 1) (hπ : π.IsIrreducibleRep)
    (hφ : IsState φ) {C : ℝ} (hC : ∀ a, (φ (star a * a)).re ≤ C ^ 2 * (ω (star a * a)).re) :
    φ = ω := by
  obtain ⟨K, _, _, _, ρ, Θ, -, hΘ⟩ := hφ.exists_gns
  let e : A →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H Ω).toLinearMap.comp π.toAlgHom.toLinearMap
  let f : A →ₗ[ℂ] K := (ContinuousLinearMap.apply ℂ K Θ).toLinearMap.comp ρ.toAlgHom.toLinearMap
  have hρ : ∀ a b, ⟪ρ a Θ, ρ b Θ⟫_ℂ = φ (star a * b) := fun a b => by
    rw [hΘ, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hf : ∀ a, ‖f a‖ ≤ |C| * ‖e a‖ := fun a => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    have h1 : ⟪f a, f a⟫_ℂ = φ (star a * a) := hρ a a
    have h2 : ⟪e a, e a⟫_ℂ = ω (star a * a) := h.inner_apply_apply a a
    rw [h1, h2]
    exact hC a
  set V : H →L[ℂ] K := f.extendOfNorm e
  have hV : ∀ a, V (π a Ω) = ρ a Θ := LinearMap.extendOfNorm_eq h.denseRange ⟨|C|, hf⟩
  have hVΩ : V Ω = Θ := by simpa using hV 1
  have hcomm : ∀ b x, V (π b x) = ρ b (V x) := fun b x => by
    induction x using h.denseRange.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a => rw [hV, ← mul_apply_eq_comp, ← map_mul, hV, map_mul, mul_apply_eq_comp]
  obtain ⟨c, hc⟩ := hπ.exists_eq_smul_one (y := V.adjoint.comp V) fun b => by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    change ⟪y, π b (V.adjoint (V x))⟫_ℂ = ⟪y, V.adjoint (V (π b x))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, hcomm, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ContinuousLinearMap.adjoint_inner_right,
      hcomm, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have key : ∀ a, φ a = c * ω a := fun a => by
    have h1 : V.adjoint (V (π a Ω)) = c • π a Ω := DFunLike.congr_fun hc (π a Ω)
    rw [hΘ, ← hV, ← hVΩ, ← ContinuousLinearMap.adjoint_inner_right, h1, inner_smul_right,
      h.inner_apply]
  have hc1 : c = 1 := by
    have h1 := key 1
    rwa [hφ.apply_one, hω, mul_one, eq_comm] at h1
  exact LinearMap.ext fun a => by rw [key, hc1, one_mul]

/-- **Pure states.** A state is pure exactly when its GNS representation is irreducible. -/
theorem isPureState_iff (h : π.IsGNSTriple ω Ω) (hω : IsState ω) :
    IsPureState ω ↔ π.IsIrreducibleRep := by
  refine ⟨fun hp => hp.isIrreducibleRep h, fun hπ => ⟨hω, fun φ hφ ψ hψ hmem => ?_⟩⟩
  obtain ⟨s, t, hs, ht, hst, e⟩ := hmem
  refine eq_of_dominated h hω.apply_one hπ hφ (C := (√s)⁻¹) fun a => ?_
  have h1 := congrArg Complex.re (LinearMap.congr_fun e (star a * a))
  have h2 := (Complex.nonneg_iff.1 (hψ.apply_star_mul_self_nonneg a)).1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, Complex.smul_re,
    smul_eq_mul] at h1
  rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_eq_div, le_div_iff₀ hs, ← h1]
  nlinarith

end Checks.PureStates

end

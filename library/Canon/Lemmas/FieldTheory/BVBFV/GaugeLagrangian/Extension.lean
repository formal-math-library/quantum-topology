/-
The pairing through a kernel is known by forms in small sets.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.DerivativeTerm
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Localise
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm

/-!
# Extension of a kernel identity to all forms

If pairing with a form through the kernel is the integral against another form for the forms that
live in small open sets of the interior, then it is so for all smooth forms.

## Main results

* `BVBFV.kernelPairing_eq_of_local`
-/

open Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open QuantisationTheory.BVBFV.TwoVertexThree

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {p q r : ℕ}

/-- The pairing through the kernel with a multiple of a form. -/
theorem kernelPairing_fun_smul (b : P.PointForm r) (a : P.PointForm p) (χ : P.M → ℝ) :
    kernelPairing P η b (fun x => χ x • a x) =
      configurationIntegral P.orientation P.boundaryOrientation fun x y w => (χ (x 1) : ℂ) *
        (wedgeValue (valueList (kernelData P η) (kernelFactors P b a) x y) w : ℂ) := by
  refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
  rw [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (wedgeValue_smul [_, _] [] (χ (x 1))
    ((show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from a (x 1)).compContinuousLinearMap
      (configurationPointDeriv P.incl y (Sum.inl 1))) w)

/-- The integral with a multiple of a form. -/
theorem wedgeIntegral_fun_smul (h : q + p = n + 1) (b : P.PointForm q) (a : P.PointForm p)
    (χ : P.M → ℝ)
    (hL : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (oneListIntegrand [⟨q, b⟩, ⟨p, fun x => χ x • a x⟩])) :
    (P.wedgeIntegral b (fun x => χ x • a x) : ℂ) =
      configurationIntegral P.orientation P.boundaryOrientation fun x y w => (χ (x 0) : ℂ) *
        oneListIntegrand [⟨q, b⟩, ⟨p, a⟩] x y w := by
  rw [← QuantisationTheory.BVBFV.TwoVertexThree.productIntegral_pair,
    ← configurationIntegral_oneListIntegrand]
  · refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    simp only [oneListIntegrand, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (wedgeValue_smul [_] [] (χ (x 0))
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from a (x 0)) _)
  · exact hL

/-- **Extension to all forms.** -/
theorem kernelPairing_eq_of_local (hη : IsSmoothOnTwoPoints P η) (h : q + p = n + 1)
    {b' : P.PointForm r} (hb' : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b')
    {b : P.PointForm q} (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b) (s : ℂ)
    (hlocal : ∀ c : P.M, (𝓡∂ (n + 1)).IsInteriorPoint c → ∃ U ∈ 𝓝 c, ∀ a : P.PointForm p,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) a → (∀ x ∉ U, a x = 0) →
        kernelPairing P η b' a = s * P.wedgeIntegral b a)
    {a : P.PointForm p} (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a) :
    kernelPairing P η b' a = s * P.wedgeIntegral b a := by
  have hF : IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x y w =>
      (wedgeValue (valueList (kernelData P η) (kernelFactors P b' a) x y) w : ℂ) := by
    have h1 := isConfigurationIntegrable_regular (G := kernelData P η) rfl hη _
      (isRegular_kernelFactors hb' ha) 1
    simpa only [one_mul] using h1
  have hF' : ∀ a' : P.PointForm p, Manifold.IsSmoothForm (𝓡∂ (n + 1)) a' →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation
        (oneListIntegrand [⟨q, b⟩, ⟨p, a'⟩]) := fun a' ha' =>
    isConfigurationIntegrable_oneListIntegrand (G := kernelData P η) rfl hη (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hb, ha'⟩)
  have hmain := configurationIntegral_eq_of_local hF (hF' a ha) 1 0 s fun c hc => by
    obtain ⟨U, hU, hlocal⟩ := hlocal c hc
    refine ⟨U, hU, fun χ hχ h0 => ?_⟩
    rw [← kernelPairing_fun_smul, ← wedgeIntegral_fun_smul h]
    · exact hlocal _ (ha.fun_smul hχ) fun x hx => by rw [h0 x hx, zero_smul]
    · exact hF' _ (ha.fun_smul hχ)
  rw [configurationIntegral_oneListIntegrand,
    QuantisationTheory.BVBFV.TwoVertexThree.productIntegral_pair] at hmain
  · exact hmain
  · exact hF' a ha

end BVBFV

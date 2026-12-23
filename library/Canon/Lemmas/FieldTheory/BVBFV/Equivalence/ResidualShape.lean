/-
The derivatives of a solution along critical residual vectors are functionals of closed forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.MasterPair
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Primitive
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate

/-!
# Closedness of residual derivatives

Let `S` solve the master equation and let `x` be a residual vector with `S (x, v) = 0` for all
residual `v`.  Then the master equation on `x` and a boundary field says that the boundary
derivative kills `∂ₓS`, so a form representing it on one part of the boundary is closed.

## Main results

* `BVBFV.derivation_insertion_of_critical`: the boundary derivative kills `∂ₓS`.
* `BVBFV.mem_supportedCocycles_of_linearB`, `BVBFV.mem_supportedCocycles_of_linearA`: closedness.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ} {g : ℤ} {x : V g} {e : ℕ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ} {c : ℂ}
  {γ : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ}

/-- **The boundary derivative kills the derivative along a critical residual vector.** -/
theorem derivation_insertion_of_critical (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S)
    (hx : ∀ (k : ℤ) (v : V k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) v] = 0) :
    derivation (boundaryDerivative P) (insertion (leftPoint (boundaryFields P) x) S) = 0 := by
  have hxv : ∀ (k : ℤ) (v : V k),
      S [leftPoint (boundaryFields P) v, leftPoint (boundaryFields P) x] = 0 := fun k v => by
    rw [← List.nil_append (_ :: _ :: _), h.mem.2.2 [] []]
    exact mul_eq_zero_of_right _ (hx k v)
  funext l
  rcases l with _ | ⟨y, _ | ⟨z, l⟩⟩
  · exact derivation_nil _ _
  · have h0 := (quantumOperator_exp_eq_zero_iff hb h.mem h.length h.degree).1 h.master
      (leftPoint (boundaryFields P) x) y
    rw [quadraticMasterPair, show derivativePairing b
        (fun _ v => S [leftPoint _ v, leftPoint (boundaryFields P) x])
        (fun _ v => S [leftPoint _ v, y]) = 0 by simp [derivativePairing, hxv], mul_zero,
      zero_add] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left (boundaryCoeff_ne_zero hħ)
    rw [derivation_cons, show (boundaryDerivative P).apply (leftPoint (boundaryFields P) x) = []
      from rfl, List.map_nil, List.sum_nil, zero_add] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun hs => ?_
    have hss := koszulSign_mul_self (R := ℂ) (-1)
      (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree
        (leftPoint (boundaryFields P) x).1)
    rw [hs, zero_mul] at hss
    exact zero_ne_one hss
  · exact derivation_eq_zero_of_length _
      (fun m hm => h.length (_ :: m) (by simpa using hm)) _ (by simp)

/-- A smooth form cut off to an open and closed part is smooth. -/
theorem isSmoothForm_piecewise {s : Set P.N} (hs : IsClopen s) [DecidablePred (· ∈ s)]
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    Manifold.IsSmoothForm (𝓡 n) fun z => (if z ∈ s then (1 : ℝ) else 0) • γ z := by
  refine Manifold.IsSmoothForm.fun_smul (fun z => ?_) hγ
  by_cases hz : z ∈ s
  · exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.isOpen.mem_nhds hz) fun y hy => if_pos hy)
  · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.isClosed.isOpen_compl.mem_nhds hz) fun y hy => if_neg hy)

/-- The derivative of a form supported in an open and closed part is supported there. -/
theorem extDeriv_eq_zero_off {s : Set P.N} (hs : IsClopen s) (h0 : ∀ z ∉ s, γ z = 0) {z : P.N}
    (hz : z ∉ s) : Manifold.extDeriv (𝓡 n) γ z = 0 := by
  rw [Manifold.extDeriv_congr_of_eqOn (η' := 0) hs.isClosed.isOpen_compl (fun w hw => h0 w hw) hz]
  exact congrFun ((Manifold.extDerivLinear (𝓡 n) P.N e).map_zero) z

open Classical in
/-- A form on `∂₂M` with vanishing functional is zero. -/
theorem eq_zero_of_linearB_eq_zero (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (h0 : ∀ z ∉ P.bPart, γ z = 0) (h : linearB V γ = 0) : γ = 0 := by
  by_cases he : e ≤ n
  swap
  · exact funext fun z => PolarisedManifold.alternating_eq_zero (by omega) _
  refine Manifold.eq_zero_of_forall_integral_wedge_eq_zero P.boundaryOrientation
    (p := n - e) (by omega) hγ fun κ hκ => ?_
  set κ' := fun z => (if z ∈ P.bPart then (1 : ℝ) else 0) • κ z
  have h1 : boundaryWedgeIntegral κ' γ = 0 := Complex.ofReal_eq_zero.1 (congrFun h
    [(⟨Sum.inr (Sum.inr (n - e)), ⟨κ',
      isSmoothForm_piecewise (s := P.bPart) P.isClopen_aPart.compl hκ,
      fun z hz => by simp [κ', hz]⟩⟩ :
        ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)])
  refine Eq.trans (congrArg (Manifold.integral (𝓡 n) P.boundaryOrientation) (funext fun z => ?_))
    h1
  by_cases hz : z ∈ P.bPart
  · simp only [κ', Manifold.wedgeForms, if_pos hz, one_smul]
    rfl
  · rw [Manifold.BoundaryKernel.wedgeForms_eq_zero_right (h0 z hz),
      Manifold.BoundaryKernel.wedgeForms_eq_zero_right (h0 z hz)]

open Classical in
/-- A form on `∂₁M` with vanishing functional is zero. -/
theorem eq_zero_of_linearA_eq_zero (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (h0 : ∀ z ∉ P.aPart, γ z = 0) (h : linearA V γ = 0) : γ = 0 := by
  by_cases he : e ≤ n
  swap
  · exact funext fun z => PolarisedManifold.alternating_eq_zero (by omega) _
  refine Manifold.eq_zero_of_forall_integral_wedge_eq_zero P.boundaryOrientation
    (p := n - e) (by omega) hγ fun κ hκ => ?_
  set κ' := fun z => (if z ∈ P.aPart then (1 : ℝ) else 0) • κ z
  have h1 : boundaryWedgeIntegral γ κ' = 0 := Complex.ofReal_eq_zero.1 (congrFun h
    [(⟨Sum.inr (Sum.inl (n - e)), ⟨κ', isSmoothForm_piecewise P.isClopen_aPart hκ,
      fun z hz => by simp [κ', hz]⟩⟩ :
        ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)])
  refine Eq.trans (congrArg (Manifold.integral (𝓡 n) P.boundaryOrientation) (funext fun z => ?_))
    ((boundaryWedgeIntegral_comm κ' γ).trans (by rw [h1, mul_zero]))
  by_cases hz : z ∈ P.aPart
  · simp only [κ', Manifold.wedgeForms, if_pos hz, one_smul]
    rfl
  · rw [Manifold.BoundaryKernel.wedgeForms_eq_zero_right (h0 z hz),
      Manifold.BoundaryKernel.wedgeForms_eq_zero_right (h0 z hz)]

/-- Membership of the supported cocycles. -/
theorem mem_supportedCocycles_of_closed {s : Set P.N} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (hd : Manifold.extDeriv (𝓡 n) γ = 0) (h0 : ∀ z ∉ s, γ z = 0) :
    γ ∈ supportedCocycles (a := n) s e :=
  ⟨⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _, fun z _ => congrFun hd z⟩, h0⟩

/-- **A form on `∂₂M` giving the derivative along a critical residual vector is closed.** -/
theorem mem_supportedCocycles_of_linearB (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S)
    (hx : ∀ (k : ℤ) (v : V k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) v] = 0)
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (h0 : ∀ z ∉ P.bPart, γ z = 0) (hc : c ≠ 0)
    (hxS : insertion (leftPoint (boundaryFields P) x) S = c • linearB V γ) :
    γ ∈ supportedCocycles (a := n) P.bPart e := by
  have h1 := derivation_insertion_of_critical hb hħ h hx
  rw [hxS, derivation_smul, derivation_linearB hγ, smul_smul] at h1
  exact mem_supportedCocycles_of_closed hγ (eq_zero_of_linearB_eq_zero hγ.extDeriv
    (fun z hz => extDeriv_eq_zero_off P.isClopen_aPart.compl h0 hz)
    ((smul_eq_zero.1 h1).resolve_left (mul_ne_zero hc (pow_ne_zero _ (by norm_num))))) h0

/-- **A form on `∂₁M` giving the derivative along a critical residual vector is closed.** -/
theorem mem_supportedCocycles_of_linearA (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S)
    (hx : ∀ (k : ℤ) (v : V k),
      S [leftPoint (boundaryFields P) x, leftPoint (boundaryFields P) v] = 0)
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (h0 : ∀ z ∉ P.aPart, γ z = 0) (hc : c ≠ 0)
    (hxS : insertion (leftPoint (boundaryFields P) x) S = c • linearA V γ) :
    γ ∈ supportedCocycles (a := n) P.aPart e := by
  have h1 := derivation_insertion_of_critical hb hħ h hx
  rw [hxS, derivation_smul, derivation_linearA hγ, smul_smul] at h1
  exact mem_supportedCocycles_of_closed hγ (eq_zero_of_linearA_eq_zero hγ.extDeriv
    (fun z hz => extDeriv_eq_zero_off P.isClopen_aPart h0 hz)
    ((smul_eq_zero.1 h1).resolve_left (mul_ne_zero hc (pow_ne_zero _ (by norm_num))))) h0

end BVBFV

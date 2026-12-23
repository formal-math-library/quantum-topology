/-
The periods of a propagator between the two parts of the boundary.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.BoundaryKernel.Normalisation

/-!
# Periods of the boundary kernel of a propagator

For a closed form `ψ` on `∂₂M` and a closed form `Φ` on `M` the integral of
`π₁*ψ ∧ η ∧ π₂*(Φ|∂₁M)` over `∂₂M × ∂₁M` is determined by the residual fields: with dual bases
`a p i` of `H(M, ∂₁M)` and `b p i` of `H(M, ∂₂M)` for which `dη` is their kernel, it is
`(-1) ^ (n p) (∑ ∫ ψ ∧ a p i · ∫ b p i ∧ Φ - ∫ ψ ∧ Φ)`.

* `BVBFV.IsPropagator.integral_slice`: the integral over second points on the boundary.
* `BVBFV.integral_externalWedge_wedge`: the integral against one term of the derivative.
* `BVBFV.IsPropagator.boundaryKernelIntegral_eq`: the formula.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}
  {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p} {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
  {η : P.PairForm n}

/-- The integral over second points on the boundary, the first being an interior point. -/
theorem IsPropagator.integral_slice (h : IsPropagator P repA repB η) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {χ : P.PairForm (n + 1)}
    (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = χ z) :
    integral (𝓡 n) P.boundaryOrientation
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, P.incl y)) η) =
      (-1 : ℝ) ^ (n + 1) + integral (𝓡∂ (n + 1)) P.orientation
        (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, y)) χ) := by
  obtain ⟨δ, hδ, hball, F, hF, hFη⟩ := h.1.exists_continuousOn_extension hx
  exact BoundaryKernel.integral_boundary_slice_eq P.isBoundary P.smooth_incl hx
    h.1.contDiffWithinAt hχ hdη hδ hball hF hFη (h.2.2.2.2 x hx)

variable {p q : ℕ} {ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
  {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}

/-- The integral over `∂M × M` of a form on pairs of points against two forms. -/
def kernelPeriod (ψ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) {k : ℕ}
    (χ : P.PairForm k) : ℝ :=
  integral ((𝓡 n).prod (𝓡∂ (n + 1))) (P.boundaryOrientation.prod P.orientation)
    (wedgeForms (wedgeForms
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map P.incl id) χ)
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst ψ))
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ))

/-- The integral against one term of the derivative of a propagator. -/
theorem integral_externalWedge_wedge (hpq : p + q = n) (hψ : IsSmoothForm (𝓡 n) ψ)
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) {k l : ℕ} (hkl : k + l = n + 1)
    {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    {b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hb : IsSmoothForm (𝓡∂ (n + 1)) b) :
    kernelPeriod ψ Φ (castForm hkl (externalWedge a b)) =
      (-1 : ℝ) ^ ((n + 1) * p) *
        (boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a) *
          P.wedgeIntegral b Φ) := by
  set ja := pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a
  have hja : IsSmoothForm (𝓡 n) ja := ha.pullback P.smooth_incl
  have hmap : MDifferentiable ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id : P.N × P.M → P.M × P.M) :=
    (P.smooth_incl.prodMap contMDiff_id).mdifferentiable (by simp)
  have hpull : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) (externalWedge a b) = externalWedge ja b := by
    rw [externalWedge, WedgeAlgebra.pullback_wedgeForms, ← pullback_comp mdifferentiable_fst hmap,
      ← pullback_comp mdifferentiable_snd hmap,
      show (Prod.fst : P.M × P.M → P.M) ∘ Prod.map P.incl id = P.incl ∘ Prod.fst from rfl,
      pullback_comp (P.smooth_incl.mdifferentiable (by simp)) mdifferentiable_fst,
      show (Prod.snd : P.M × P.M → P.M) ∘ Prod.map P.incl id = Prod.snd from rfl]
    rfl
  rw [kernelPeriod, pullback_castForm, hpull, wedgeForms_castForm_left, wedgeForms_castForm_left,
    integral_castForm, wedgeForms_assoc, integral_castForm]
  show pairing (P.boundaryOrientation.prod P.orientation) (externalWedge ja b)
    (externalWedge ψ Φ) = _
  show _ = _ * (pairing P.boundaryOrientation ψ ja * pairing P.orientation b Φ)
  by_cases hk : k + p = n
  · rw [pairing_externalWedge _ _ (by simpa using hk) (by simp; omega)
      ((WedgeAlgebra.isSmoothForm_wedgeForms hja hψ).continuousInCharts _)
      ((WedgeAlgebra.isSmoothForm_wedgeForms hb hΦ).continuousInCharts _)]
    have hsgn : pairing P.boundaryOrientation ja ψ =
        (-1 : ℝ) ^ (k * p) * pairing P.boundaryOrientation ψ ja := by
      rw [pairing, pairing, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega),
        integral_castForm]
    rw [hsgn, show (n + 1) * p = l * p + k * p by rw [← hkl]; ring, pow_add]
    ring
  · have hzero : pairing P.boundaryOrientation ψ ja = 0 := by
      rw [pairing, integral, dif_neg (by simp; omega)]
    rw [hzero, zero_mul, mul_zero, pairing_externalWedge_eq_zero _ _ (by simp; omega)
      (by simp; omega)]

/-- The integral against two forms is homogeneous in the form on pairs of points. -/
theorem kernelPeriod_smul (hpq : p + q = n) (c : ℝ) (χ : P.PairForm (n + 1)) :
    kernelPeriod ψ Φ (c • χ) = c * kernelPeriod ψ Φ χ := by
  rw [kernelPeriod, pullback_smul, wedgeForms_smul_left, wedgeForms_smul_left,
    integral_smul_form _ _ _ (by simp; omega), kernelPeriod]

/-- The integral against two forms, linear in the smooth forms on pairs of points. -/
def kernelPeriodLinear (hpq : p + q = n) (hψ : IsSmoothForm (𝓡 n) ψ)
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) :
    smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1) →ₗ[ℝ] ℝ where
  toFun χ := kernelPeriod ψ Φ χ.1
  map_add' χ χ' := by
    have hmap : ContMDiff ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
        (Prod.map P.incl id : P.N × P.M → P.M × P.M) := P.smooth_incl.prodMap contMDiff_id
    have hcont : ∀ χ : P.PairForm (n + 1), IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ →
        ContinuousInCharts ((𝓡 n).prod (𝓡∂ (n + 1))) (wedgeForms (wedgeForms
          (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map P.incl id) χ)
          (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst ψ))
          (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ)) := fun χ hχ =>
      (WedgeAlgebra.isSmoothForm_wedgeForms (WedgeAlgebra.isSmoothForm_wedgeForms
        (hχ.pullback hmap) (hψ.pullback contMDiff_fst))
        (hΦ.pullback contMDiff_snd)).continuousInCharts _
    refine Eq.trans ?_ (integral_add_of_continuousInCharts ((𝓡 n).prod (𝓡∂ (n + 1)))
      (P.boundaryOrientation.prod P.orientation) (hcont _ χ.2) (hcont _ χ'.2)
      (show n + 1 + p + q = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)))
        by simp; omega))
    show integral _ _ _ = _
    congr 1
    funext z
    rw [Submodule.coe_add, pullback_add]
    exact (congrArg (fun T => wedgeAt
      (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) T
      (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd Φ z))
      (WedgeAlgebra.wedgeAt_add_left _ _ _)).trans (WedgeAlgebra.wedgeAt_add_left _ _ _)
  map_smul' c χ := kernelPeriod_smul hpq c χ.1

/-- The integral against the derivative of a propagator. -/
theorem kernelPeriod_crossForm (hpq : p + q = n) (hψ : IsSmoothForm (𝓡 n) ψ)
    (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ) {r : Fin (n + 2) → ℕ}
    (α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k)
    (β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k)) :
    kernelPeriod ψ Φ (crossForm α β) = (-1 : ℝ) ^ n * ∑ k : Fin (n + 2), ∑ i,
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
        P.wedgeIntegral (β k i).1.1 Φ := by
  set I₂ := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set Λ := kernelPeriodLinear hpq hψ hΦ
  have hterm := fun (k : Fin (n + 2)) (i : Fin (r k)) => (castForm_smooth_closed (I := I₂)
    (X := P.M × P.M) (show (k : ℕ) + (n + 1 - k) = n + 1 by omega)
    (externalWedge_smooth_closed (α k i) (β k i)).1
    (externalWedge_smooth_closed (α k i) (β k i)).2).1
  let S : Fin (n + 2) → smoothForms I₂ (P.M × P.M) (n + 1) :=
    fun k => (-1 : ℝ) ^ (n + (n + 1) * (k : ℕ)) • ∑ i, ⟨_, hterm k i⟩
  have hsum : crossForm α β = (∑ k, S k).1 := by simp [crossForm, S]
  rw [hsum, show kernelPeriod ψ Φ (∑ k, S k).1 = Λ (∑ k, S k) from rfl, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_sum, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ • kernelPeriod ψ Φ _ = _
  rw [integral_externalWedge_wedge hpq hψ hΦ (show (k : ℕ) + (n + 1 - k) = n + 1 by omega)
    (α k i).1.2.1 (β k i).1.2.1, smul_eq_mul, ← mul_assoc, ← pow_add]
  by_cases hk : (k : ℕ) + p = n
  · congr 1
    rw [show n + (n + 1) * (k : ℕ) + (n + 1) * p = n + (n + 1) * ((k : ℕ) + p) by ring, hk,
      pow_add, Even.neg_one_pow
        (show Even ((n + 1) * n) by rw [mul_comm]; exact Nat.even_mul_succ_self n), mul_one]
  · rw [show boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) = 0 by
      rw [boundaryWedgeIntegral, integral, dif_neg (by simp; omega)]]
    simp

/-- **The periods of a propagator between the two parts of the boundary.** -/
theorem IsPropagator.boundaryKernelIntegral_eq (h : IsPropagator P repA repB η)
    {r : Fin (n + 2) → ℕ} {α : ∀ k : Fin (n + 2), Fin (r k) → P.closedA k}
    {β : ∀ k : Fin (n + 2), Fin (r k) → P.closedB (n + 1 - k)}
    (hdη : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = crossForm α β z)
    (hpq : p + q = n) (hψ : IsSmoothForm (𝓡 n) ψ) (hψd : extDeriv (𝓡 n) ψ = 0)
    (hψA : ∀ y ∈ P.aPart, ψ y = 0) (hΦ : IsSmoothForm (𝓡∂ (n + 1)) Φ)
    (hΦd : extDeriv (𝓡∂ (n + 1)) Φ = 0)
    {φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hφA : ∀ y ∈ P.aPart, φ y = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y)
    (hφ : ∀ y ∉ P.aPart, φ y = 0) :
    boundaryKernelIntegral η ψ φ = (-1 : ℝ) ^ (n * p) * ((∑ k : Fin (n + 2), ∑ i,
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
        P.wedgeIntegral (β k i).1.1 Φ) -
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ)) := by
  have hχ := crossForm_smooth_closed α β
  have hP := BoundaryKernel.integral_kernel_eq P.isBoundary P.smooth_incl P.isClopen_aPart
    h.1.contDiffWithinAt hχ.1 hχ.2 hdη
    (fun x y hy hxy => h.pullback_snd_eq_zero x hy hxy)
    (fun x y hy => pullback_snd_crossForm α β x hy) (c := (-1 : ℝ) ^ (n + 1))
    (fun x hx => h.integral_slice hx hχ.1 hdη) hpq hψ hψd hψA hΦ hΦd hφA hφ
  have hT := kernelPeriod_crossForm hpq hψ hΦ α β
  rw [kernelPeriod] at hT
  rw [hT] at hP
  set E₂ := pullback ((𝓡 n).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (Prod.map P.incl P.incl) η
  set Ψ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) ψ
  set φ₂ := pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) φ
  have hl : integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
      (wedgeForms (wedgeForms E₂ Ψ) φ₂) = (-1 : ℝ) ^ (n * p) * boundaryKernelIntegral η ψ φ := by
    rw [wedgeForms_comm E₂ Ψ, wedgeForms_smul_left, integral_smul_form _ _ _ (by simp; omega),
      wedgeForms_castForm_left, integral_castForm, wedgeForms_assoc, integral_castForm]
    rfl
  rw [hl, ← mul_assoc] at hP
  have hone : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have hb : boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) =
      integral (𝓡 n) P.boundaryOrientation
        (wedgeForms ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ)) := rfl
  rw [← hb, pow_succ] at hP
  linear_combination ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n * p)) * hP -
    boundaryKernelIntegral η ψ φ * ((-1 : ℝ) ^ n) ^ 2 * hone (n * p) -
    boundaryKernelIntegral η ψ φ * hone n +
    (-1 : ℝ) ^ (n * p) * ((∑ k : Fin (n + 2), ∑ i,
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α k i).1.1) *
        P.wedgeIntegral (β k i).1.1 Φ) -
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ)) * hone n

end BVBFV

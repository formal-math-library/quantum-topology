/-
Linear flow equations with parameters which detect the cokernel.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AdjointSolution
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity

/-!
# Equations with parameters

In the equation `v' + D v + B(t) v + A p = f` the path `v` and the parameter `p` are unknown.  It is
solvable for every bounded `f` if no decaying solution of the adjoint equation is orthogonal to the
terms of all parameters.  If `f` and the terms lie in an order of a scale, so does the solution.

## Main results

* `SemilinearFlow.exists_isSolution_of_detects`: the equation with parameters is onto.
* `SemilinearFlow.exists_isSolution_order`: the equation in an order.
* `SemilinearFlow.IsFlowLine.exists_parameterPath`: the terms of the parameters of a family of
  semilinear equations.
* `SemilinearFlow.IsFlowLine.exists_isLinearSolution_of_detects`: the linearised equation along a
  flow line.
-/

open Filter Set Topology MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {B : ℝ →ᵇ (H →L[ℝ] H)}

include hfin

/-- **The equation with parameters is onto** if no decaying solution of the adjoint equation is
orthogonal to the terms of all parameters. -/
theorem exists_isSolution_of_detects {B₀ B₁ : H →L[ℝ] H}
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ)
    {C δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ 0, ‖B t - B₀‖ ≤ C * Real.exp (-δ * |t|))
    (h₁ : ∀ t, 0 ≤ t → ‖B t - B₁‖ ≤ C * Real.exp (-δ * |t|)) [AddCommGroup P] [Module ℝ P]
    {A : P →ₗ[ℝ] (ℝ →ᵇ H)} (hA : ∀ κ > 0, ∀ g : ℝ →ᵇ H, IsDecayingPath κ g →
      IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) g →
      (∀ p, ∫ t, ⟪A p t, g t⟫ = 0) → g = 0) (f : ℝ →ᵇ H) :
    ∃ (p : P) (v : ℝ →ᵇ H), IsSolution b lam (fun t => f t - A p t - B t (v t)) v := by
  obtain ⟨κ, hκ, h⟩ := exists_adjoint_of_annihilates hfin hB₀ hB₁ hδ h₀ h₁
  let R : Submodule ℝ (ℝ →ᵇ H) :=
    { carrier := {f | ∃ (p : P) (v : ℝ →ᵇ H), IsSolution b lam (fun t => f t - A p t - B t (v t)) v}
      zero_mem' := ⟨0, 0, fun k t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
      add_mem' := by
        rintro f f' ⟨p, v, hv⟩ ⟨p', v', hv'⟩
        refine ⟨p + p', v + v', fun k t => ?_⟩
        simp only [BoundedContinuousFunction.add_apply, inner_add_right, map_add]
        refine ((hv k t).add (hv' k t)).congr_deriv ?_
        simp only [inner_sub_right, inner_add_right]
        ring
      smul_mem' := by
        rintro c f ⟨p, v, hv⟩
        refine ⟨c • p, c • v, fun k t => ?_⟩
        simp only [BoundedContinuousFunction.smul_apply, inner_smul_right, map_smul]
        refine ((hv k t).const_mul c).congr_deriv ?_
        simp only [inner_sub_right, inner_smul_right]
        ring }
  by_contra hf
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_le_ker_of_notMem (p := R) (v := f) hf
  obtain ⟨g, hgκ, hg, hφg⟩ := h φ fun f v hv => hφ ⟨0, v, by simpa using hv⟩
  refine hφf ?_
  rw [hφg, hA κ hκ g hgκ hg fun p => ?_]
  · simp
  · rw [← hφg]
    exact hφ ⟨p, 0, fun k t => by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- **The equation in an order.**  If the term of order zero and the right side lie in the order of
a diagonal operator `R`, then so does a bounded solution. -/
theorem exists_isSolution_order {R : H →L[ℝ] H} (hR : Function.Injective R) {ρ : ι → ℝ}
    (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {B' : ℝ →ᵇ (H →L[ℝ] H)}
    (hB : ∀ t x, R (B' t x) = B t (R x)) {f v : ℝ →ᵇ H}
    (hv : IsSolution b lam (fun t => R (f t) - B t (v t)) v) :
    ∃ w : ℝ →ᵇ H, (∀ t, R (w t) = v t) ∧ IsSolution b lam (fun t => f t - B' t (w t)) w := by
  have hρ0 (k : ι) : ρ k ≠ 0 := fun h0 => b.orthonormal.ne_zero k (hR (by
    rw [map_zero]
    refine ext_inner (b := b) fun j => ?_
    rcases eq_or_ne j k with rfl | hj
    · rw [hρ, h0, zero_mul, inner_zero_right]
    · rw [hρ, b.orthonormal.2 hj, mul_zero, inner_zero_right]))
  obtain ⟨w, hw⟩ := exists_lift (i := Finsupp.linearCombination ℝ b) (e := fun k => .single k 1)
    (A := Finsupp.linearCombination ℝ fun k => lam k • b k) (by simp) (by simp) hfin hR hρ hB
    (f := mulOp (.const ℝ R) f) (fun t => rfl) (isWeak_iff_isSolution.2 hv)
  refine ⟨w, hw, fun k t => ?_⟩
  have h := (hv k t).const_mul (ρ k)⁻¹
  simp only [← hw, ← hB, ← map_sub, hρ, inv_mul_cancel_left₀ (hρ0 k)] at h
  refine h.congr_deriv ?_
  rw [mul_left_comm (lam k), ← mul_sub, inv_mul_cancel_left₀ (hρ0 k)]

omit hfin [CompleteSpace H] in
/-- The terms of the parameters along a flow line are bounded paths. -/
theorem IsFlowLine.exists_parameterPath [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set H}
    (hU : IsOpen U) {N : P → H → H}
    (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U)) {ε : P} {x x' : H} {y : ℝ → H}
    (hy : IsFlowLine b lam (N ε) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U) :
    ∃ A : P →ₗ[ℝ] (ℝ →ᵇ H), ∀ p t, A p t = fderiv ℝ (fun δ => N δ (y t)) ε p := by
  set D : H → P →L[ℝ] H := fun z =>
    fderiv ℝ (fun p : P × H => N p.1 p.2) (ε, z) ∘L .inl ℝ P H
  have hUU : IsOpen (univ ×ˢ U : Set (P × H)) := isOpen_univ.prod hU
  have h1 : ContinuousOn D U :=
    ((ContinuousLinearMap.compL ℝ P (P × H) H).flip (.inl ℝ P H)).continuous.comp_continuousOn
      ((hN.continuousOn_fderiv_of_isOpen hUU (by simp)).comp (by fun_prop) fun z hz =>
        ⟨mem_univ _, hz⟩)
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h1.mono hKU)
  have h2 : Continuous fun t => D (y t) := h1.comp_continuous hy.continuous hyU
  refine ⟨
    { toFun := fun p => .ofNormedAddCommGroup (fun t => D (y t) p) (h2.clm_apply continuous_const)
        (C * ‖p‖) fun t => (D (y t)).le_of_opNorm_le (hC _ (hyK t)) p
      map_add' := fun p p' => by ext t; simp
      map_smul' := fun c p => by ext t; simp }, fun p t => ?_⟩
  have h3 := fderiv_pair (ε := ε) ((hN.contDiffAt (hUU.mem_nhds
    ⟨mem_univ _, hyU t⟩)).differentiableAt (by simp)) p 0
  rw [map_zero, add_zero] at h3
  exact h3

/-- **Flow lines in families of equations.**  The linearised equation with parameters is onto in the
order of `R`, if no decaying solution of the adjoint equation in order zero is orthogonal to the
terms of all parameters. -/
theorem IsFlowLine.exists_isLinearSolution_of_detects {J : H →L[ℝ] H} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set H} (hU : IsOpen U) {N : P → H → H}
    (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U)) {ε : P} {x x' : H} {y : ℝ → H}
    (hy : IsFlowLine b lam (N ε) x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    {R : H →L[ℝ] H} (hR : Function.Injective R) {ρ : ι → ℝ}
    (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫)
    (hB : ∀ t z, R (linearTerm J (N ε) (y t) z) = B t (R z)) {B₀ B₁ : H →L[ℝ] H}
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ)
    {C δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ 0, ‖B t - B₀‖ ≤ C * Real.exp (-δ * |t|))
    (h₁ : ∀ t, 0 ≤ t → ‖B t - B₁‖ ≤ C * Real.exp (-δ * |t|))
    (hA : ∀ κ > 0, ∀ g : ℝ →ᵇ H, IsDecayingPath κ g →
      IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) g →
      (∀ p, ∫ t, ⟪R (fderiv ℝ (fun δ => N δ (y t)) ε p), g t⟫ = 0) → g = 0) (f : ℝ →ᵇ H) :
    ∃ (p : P) (v : ℝ →ᵇ H), IsLinearSolution b lam J (N ε) y
      (fun t => f t - fderiv ℝ (fun δ => N δ (y t)) ε p) v := by
  obtain ⟨A, hAp⟩ := hy.exists_parameterPath hU hN hyU hx hx'
  have hNε : ContDiffOn ℝ ∞ (N ε) U :=
    hN.comp (f := fun x => (ε, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  obtain ⟨B', hB', -⟩ := hy.exists_termPath (J := J) hU hNε hyU hx hx'
  obtain ⟨p, V, hV⟩ := exists_isSolution_of_detects hfin hB₀ hB₁ hδ h₀ h₁
    (A := (mulOp (.const ℝ R)).toLinearMap ∘ₗ A) (fun κ hκ g hgκ hg hgA => hA κ hκ g hgκ hg
      fun p => by simpa [hAp] using hgA p) (mulOp (.const ℝ R) f)
  obtain ⟨w, -, hw⟩ := exists_isSolution_order hfin hR hρ (B := B) (B' := B') (f := f - A p)
    (v := V) (fun t z => by rw [hB', hB]) (by simpa using hV)
  exact ⟨p, w, by simpa [IsLinearSolution, hAp, hB'] using hw⟩

end SemilinearFlow

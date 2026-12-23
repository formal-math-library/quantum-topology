import Canon.Lemmas.Checks.PathResidues
import Canon.Lemmas.Checks.SeriesValue
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PoleSet

/-!
# The contours of the deformed Drinfeld tensor product

Gautam and Toledano Laredo integrate along closed curves `C₁` and `C₂`, of which the first encloses
the poles of `V` times `ζ` and the second those of `W`, while neither encloses the others or `0`. In
`QuantumGroup.QuantumAffine.IsDrinfeldTensor` the integrals are over small circles round the poles.
The two definitions agree, for any such curves.

## Main definitions

* `Checks.QuantumAffine.currentField`: the rational function `X^±_i(z)` on a module.

## Main results

* `Checks.QuantumAffine.isDrinfeldTensor_iff_contours`
-/

noncomputable section

open Filter Topology TensorProduct LinearRecurrence
open QuantumGroup QuantumGroup.QuantumAffine Checks.PathResidues Checks.SeriesValue
open scoped Pointwise

namespace Checks.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]
  [IsScalarTower ℂ (QuantumAffine C q) U]

variable (C q V) in
/-- The rational function `X^s_i(z)` on a module: its expansion at infinity is the series of the
`x^s_{i,r} z ^ (-r)`, `r ≥ 0`. -/
def currentField (s : ℤˣ) (i : I) (z : ℂ) : Module.End ℂ V :=
  z • RationalSeries.value (xModeOp C q V s i) z

section Field

variable [FiniteDimensional ℂ V] (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I}
  (hq : (qPow C q i : ℂ) ^ 4 ≠ 1)
include hc hq

/-- The series of the operators `x^s_{i,r}` on a finite-dimensional module has a nonzero generating
polynomial. -/
theorem exists_isGeneratingPoly_xModeOp (s : ℤˣ) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsGeneratingPoly g (xModeOp C q V s i) := by
  obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_x hc hq s 1
  refine ⟨g, fun h => hg (by simp [h]), ?_⟩
  have := hgen 0
  simp only [Units.val_one, one_mul, zero_add] at this
  exact this

/-- The matrix coefficients of `Ψ_i(z)` are analytic off the poles. -/
theorem analyticAt_psiField (L : Module.End ℂ V →ₗ[ℂ] ℂ) {z : ℂ}
    (hz : z ∉ RationalSeries.poles fun n => phiOp C q V 1 i (n + 1)) :
    AnalyticAt ℂ (fun z => L (psiField C q V i z)) z := by
  obtain ⟨g, hg, hgen, -⟩ := exists_isGeneratingPoly_phiOp hc hq
  simp only [psiField, map_add]
  exact analyticAt_const.fun_add (analyticAt_map_value ⟨g, fun h => hg (by simp [h]), hgen⟩ L hz)

/-- The matrix coefficients of `Ψ_i(z)` are meromorphic at every point. -/
theorem meromorphicAt_psiField (L : Module.End ℂ V →ₗ[ℂ] ℂ) (z : ℂ) :
    MeromorphicAt (fun z => L (psiField C q V i z)) z := by
  obtain ⟨g, hg, hgen, -⟩ := exists_isGeneratingPoly_phiOp hc hq
  simp only [psiField, map_add]
  exact analyticAt_const.meromorphicAt.fun_add
    (meromorphicAt_map_value ⟨g, fun h => hg (by simp [h]), hgen⟩ L z)

end Field

/-- The poles of `X^s_i(z)` on a module are among the poles of the module. -/
theorem poles_xModeOp_subset (s : ℤˣ) (i : I) :
    RationalSeries.poles (xModeOp C q V s i) ⊆ poleSet C q V := fun _ h =>
  Set.mem_iUnion_of_mem i (.inr (Set.mem_iUnion_of_mem s h))

/-- The poles of the series of the `φ^+_{i,n}` with `n ≥ 1` are among the poles of the module. -/
theorem poles_phiOp_subset (i : I) :
    RationalSeries.poles (fun n => phiOp C q V 1 i (n + 1)) ⊆ poleSet C q V := fun _ h =>
  Set.mem_iUnion_of_mem i (.inl (.inl h))

/-- If `z` is not in `ζ A`, then `z / ζ` is not in `A`. -/
theorem div_notMem {ζ : ℂˣ} {A : Set ℂ} {z : ℂ} (h : z ∉ (ζ : ℂ) • A) : z / ζ ∉ A := fun hz =>
  h ⟨z / ζ, hz, mul_div_cancel₀ z ζ.ne_zero⟩

section Contour

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hcV : ∀ v : V, cHalf C q 1 • v = v)
  (hcW : ∀ w : W, cHalf C q 1 • w = w) {i : I} (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) {ζ : ℂˣ}
  {ι : Type*} [Fintype ι] {a : ι → ℂ} {γ : ∀ j, Path (a j) (a j)}
include hcV hcW hq

/-- The integral in the formula for `x^+_{i,k}`. -/
theorem eventually_contour_xPlus
    (h : Encloses γ (poleSet C q W) (insert 0 ((ζ : ℂ) • poleSet C q V))) (k : ℤ)
    (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q W 1 i),
        (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε), z ^ k * φ (psiField C q V i (z / ζ) v) *
          ψ (RationalSeries.value (xModeOp C q W 1 i) z w) =
      (2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => z ^ (k - 1) *
        φ (psiField C q V i (z / ζ) v) * ψ (currentField C q W 1 i z w)) z := by
  have hQ := (finite_poles_xModeOp hcW hq 1).1
  have hR := (finite_poles_phiOp hcV hq).1
  have hψ := exists_isGeneratingPoly_xModeOp hcW hq 1
  set L : Module.End ℂ V →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ v
  set L' : Module.End ℂ W →ₗ[ℂ] ℂ := ψ ∘ₗ LinearMap.applyₗ w
  have hdiv (z : ℂ) : AnalyticAt ℂ (fun z => z / (ζ : ℂ)) z := analyticAt_id.div_const
  filter_upwards [h.eventually_finsum (F := fun z => z ^ k * φ (psiField C q V i (z / ζ) v) *
      ψ (RationalSeries.value (xModeOp C q W 1 i) z w)) hQ ((hR.smul_set (a := (ζ : ℂ))).insert 0)
    (poles_xModeOp_subset 1 i) (Set.insert_subset_insert (Set.smul_set_mono (poles_phiOp_subset i)))
    (fun z hz => by
      simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hz
      exact ((analyticAt_id.fun_zpow hz.2.1).fun_mul (AnalyticAt.fun_comp
        (g := fun z => L (psiField C q V i z)) (f := fun z => z / (ζ : ℂ))
        (analyticAt_psiField hcV hq L (div_notMem hz.2.2)) (hdiv z))).fun_mul
          (analyticAt_map_value hψ L' hz.1) |>.differentiableAt)
    fun z _ => (analyticAt_id.meromorphicAt.fun_zpow k).fun_mul
      ((meromorphicAt_psiField hcV hq L _).comp_analyticAt (hdiv z)) |>.fun_mul
        (meromorphicAt_map_value hψ L' z)] with ε hε
  rw [hε]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => curveIntegral_congr fun t => ?_)
  have h0 : γ j t ≠ 0 := fun e => h.notMem j t (.inr (.inl e))
  rw [currentField, LinearMap.smul_apply, map_smul, smul_eq_mul, zpow_sub_one₀ h0]
  field_simp

/-- The integral in the formula for `x^-_{i,k}`. -/
theorem eventually_contour_xMinus
    (h : Encloses γ ((ζ : ℂ) • poleSet C q V) (insert 0 (poleSet C q W))) (k : ℤ)
    (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q V (-1) i),
        (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(ζ * p, ε), z ^ k * (ζ : ℂ)⁻¹ *
          φ (RationalSeries.value (xModeOp C q V (-1) i) (z / ζ) v) * ψ (psiField C q W i z w) =
      (2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => z ^ (k - 1) *
        φ (currentField C q V (-1) i (z / ζ) v) * ψ (psiField C q W i z w)) z := by
  have hQ := (finite_poles_xModeOp hcV hq (-1)).1
  have hR := (finite_poles_phiOp hcW hq).1
  have hφ := exists_isGeneratingPoly_xModeOp hcV hq (-1)
  set L : Module.End ℂ V →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ v
  set L' : Module.End ℂ W →ₗ[ℂ] ℂ := ψ ∘ₗ LinearMap.applyₗ w
  have hdiv (z : ℂ) : AnalyticAt ℂ (fun z => z / (ζ : ℂ)) z := analyticAt_id.div_const
  filter_upwards [h.eventually_finsum (F := fun z => z ^ k * (ζ : ℂ)⁻¹ *
      φ (RationalSeries.value (xModeOp C q V (-1) i) (z / ζ) v) * ψ (psiField C q W i z w))
    (hQ.smul_set (a := (ζ : ℂ))) (hR.insert 0) (Set.smul_set_mono (poles_xModeOp_subset (-1) i))
    (Set.insert_subset_insert (poles_phiOp_subset i))
    (fun z hz => by
      simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hz
      exact (((analyticAt_id.fun_zpow hz.2.1).fun_mul analyticAt_const).fun_mul (AnalyticAt.fun_comp
        (g := fun z => L (RationalSeries.value (xModeOp C q V (-1) i) z))
        (f := fun z => z / (ζ : ℂ)) (analyticAt_map_value hφ L (div_notMem hz.1)) (hdiv z))).fun_mul
          (analyticAt_psiField hcW hq L' hz.2.2) |>.differentiableAt)
    fun z _ => ((analyticAt_id.meromorphicAt.fun_zpow k).fun_mul (MeromorphicAt.const _ z)).fun_mul
      ((meromorphicAt_map_value hφ L _).comp_analyticAt (hdiv z)) |>.fun_mul
        (meromorphicAt_psiField hcW hq L' z)] with ε hε
  rw [← Set.image_smul, finsum_mem_image (smul_right_injective ℂ ζ.ne_zero).injOn] at hε
  refine hε.trans (congrArg _ (Finset.sum_congr rfl fun j _ => curveIntegral_congr fun t => ?_))
  have h0 : γ j t ≠ 0 := fun e => h.notMem j t (.inr (.inl e))
  rw [currentField, LinearMap.smul_apply, map_smul, smul_eq_mul, zpow_sub_one₀ h0]
  field_simp

end Contour

/-- There are such curves, for example small circles. -/
theorem exists_contours [Finite I] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hcV : ∀ v : V, cHalf C q 1 • v = v) (hcW : ∀ w : W, cHalf C q 1 • w = w)
    (hq : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1) {ζ : ℂˣ}
    (hd : Disjoint ((ζ : ℂ) • poleSet C q V) (poleSet C q W)) :
    ∃ (A B : Finset ℂ) (ε : ℝ),
      Encloses (fun p : A => circlePath p ε) ((ζ : ℂ) • poleSet C q V)
        (insert 0 (poleSet C q W)) ∧
      Encloses (fun p : B => circlePath p ε) (poleSet C q W)
        (insert 0 ((ζ : ℂ) • poleSet C q V)) := by
  obtain ⟨hV, hV0⟩ := finite_poleSet hcV hq
  obtain ⟨hW, hW0⟩ := finite_poleSet hcW hq
  have hV' := hV.smul_set (a := (ζ : ℂ))
  have h0 : (0 : ℂ) ∉ (ζ : ℂ) • poleSet C q V := fun ⟨z, hz, h⟩ =>
    hV0 ((smul_eq_zero_iff_right ζ.ne_zero).1 h ▸ hz)
  have h₁ := eventually_encloses (A := hV'.toFinset) (hW.insert 0).isClosed
    (by simpa [Set.disjoint_insert_right] using ⟨h0, hd⟩)
  have h₂ := eventually_encloses (A := hW.toFinset) (hV'.insert 0).isClosed
    (by simpa [Set.disjoint_insert_right] using ⟨hW0, hd.symm⟩)
  obtain ⟨ε, h₁, h₂⟩ := (h₁.and h₂).exists
  rw [Set.Finite.coe_toFinset] at h₁ h₂
  exact ⟨_, _, ε, h₁, h₂⟩

/-- **The definition of Gautam and Toledano Laredo.** For any closed curves `γ₁` and `γ₂`, of which
the first encloses the poles of `V` times `ζ` and the second those of `W`, and neither the others or
`0`, the deformed Drinfeld tensor product is given by the integrals along them. -/
theorem isDrinfeldTensor_iff_contours [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hcV : ∀ v : V, cHalf C q 1 • v = v) (hcW : ∀ w : W, cHalf C q 1 • w = w)
    (hq : ¬IsOfFinOrder q) {ζ : ℂˣ} (hd : Disjoint ((ζ : ℂ) • poleSet C q V) (poleSet C q W))
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {a₁ : ι₁ → ℂ} {a₂ : ι₂ → ℂ}
    {γ₁ : ∀ j, Path (a₁ j) (a₁ j)} {γ₂ : ∀ j, Path (a₂ j) (a₂ j)}
    (h₁ : Encloses γ₁ ((ζ : ℂ) • poleSet C q V) (insert 0 (poleSet C q W)))
    (h₂ : Encloses γ₂ (poleSet C q W) (insert 0 ((ζ : ℂ) • poleSet C q V)))
    (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
    IsDrinfeldTensor C q ζ e ↔ (∀ u : U, cHalf C q 1 • u = u) ∧
      (∀ (s : ℤˣ) i (m : ℕ) v w, phi C q s i ((s : ℤ) * m) • e (v ⊗ₜ w) =
        e (∑ p ∈ Finset.range (m + 1),
          (ζ : ℂ) ^ ((s : ℤ) * p) • (phiOp C q V s i p v ⊗ₜ phiOp C q W s i (m - p) w))) ∧
      (∀ i (k : ℤ) φ ψ v w, dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C q 1 i k • e (v ⊗ₜ w))) =
        (ζ : ℂ) ^ k * φ (x C q 1 i k • v) * ψ w + (2 * Real.pi * Complex.I)⁻¹ *
          ∑ j, ∫ᶜ z in γ₂ j, form (fun z => z ^ (k - 1) * φ (psiField C q V i (z / ζ) v) *
            ψ (currentField C q W 1 i z w)) z) ∧
      ∀ i (k : ℤ) φ ψ v w, dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C q (-1) i k • e (v ⊗ₜ w))) =
        φ v * ψ (x C q (-1) i k • w) + (2 * Real.pi * Complex.I)⁻¹ *
          ∑ j, ∫ᶜ z in γ₁ j, form (fun z => z ^ (k - 1) *
            φ (currentField C q V (-1) i (z / ζ) v) * ψ (psiField C q W i z w)) z := by
  have hq' (i : I) : (qPow C q i : ℂ) ^ 4 ≠ 1 := fun h => hq <| isOfFinOrder_iff_pow_eq_one.2
    ⟨C.d i * 4, Nat.mul_pos (C.d_pos i) four_pos, by
      rw [pow_mul]
      exact Units.ext h⟩
  have hp i k φ ψ v w := eventually_contour_xPlus hcV hcW (hq' i) h₂ k φ ψ v w
  have hm i k φ ψ v w := eventually_contour_xMinus hcV hcW (hq' i) h₁ k φ ψ v w
  constructor
  · intro h
    refine ⟨h.cHalf_smul, h.phi_apply, fun i k φ ψ v w => ?_, fun i k φ ψ v w => ?_⟩
    · obtain ⟨ε, h, h'⟩ := ((h.xPlus_apply i k φ ψ v w).and (hp i k φ ψ v w)).exists
      rw [h, h']
    · obtain ⟨ε, h, h'⟩ := ((h.xMinus_apply i k φ ψ v w).and (hm i k φ ψ v w)).exists
      rw [h, h']
  · rintro ⟨hU, hphi, hplus, hminus⟩
    exact {
      finiteDimensional := ⟨inferInstance, inferInstance⟩
      cHalf_smul_factors := ⟨hcV, hcW⟩
      disjoint_poleSet := hd
      cHalf_smul := hU
      phi_apply := hphi
      xPlus_apply := fun i k φ ψ v w => (hp i k φ ψ v w).mono fun ε h => by rw [hplus, h]
      xMinus_apply := fun i k φ ψ v w => (hm i k φ ψ v w).mono fun ε h => by rw [hminus, h] }

end Checks.QuantumAffine

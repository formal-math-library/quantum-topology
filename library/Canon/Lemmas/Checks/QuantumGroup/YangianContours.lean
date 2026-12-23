import Canon.Lemmas.Checks.PathResidues
import Canon.Lemmas.Checks.SeriesValue
import Canon.Lemmas.QuantumGroup.GTL.InversePoles
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo

/-!
# The contours of the Drinfeld tensor product of Yangian modules

Gautam and Toledano Laredo define the deformed Drinfeld tensor product by integrals along closed
curves `C₁` and `C₂`, of which the first encloses the poles of `V` moved by `s` and the second those
of `W`, while neither encloses the others. In `QuantumGroup.Yangian.IsDrinfeldTensor` the integrals
are over small circles round the poles. The two definitions agree, for any such curves.

## Main results

* `Checks.YangianContours.isDrinfeldTensor_iff_contours`
* `Checks.YangianContours.exists_contours`: there are such curves.
-/

noncomputable section

open Filter Topology TensorProduct LinearRecurrence
open QuantumGroup QuantumGroup.Yangian Checks.PathResidues Checks.SeriesValue

namespace Checks.YangianContours

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
  [IsScalarTower ℂ (Yangian C ħ) U]

section Field

variable [FiniteDimensional ℂ V]

/-- The series of the operators `x^±_{i,r}` on a finite-dimensional module has a nonzero generating
polynomial. -/
theorem exists_isGeneratingPoly_xOp (s : Bool) (i : I) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsGeneratingPoly g (xOp C ħ V s i) :=
  GTL.exists_generating (Algebra.lsmul ℂ ℂ V) s i

/-- The series of the operators `ξ_{i,r}` on a finite-dimensional module has a nonzero generating
polynomial. -/
theorem exists_isGeneratingPoly_xiOp (i : I) :
    ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsGeneratingPoly g (xiOp C ħ V i) := by
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  obtain ⟨g, hg, hgen⟩ := GTL.exists_generating ρ true i
  have h := GTL.isGeneratingPoly_map hgen
    (LinearMap.mulRight ℂ (GTL.xSeq ρ false i 0) - LinearMap.mulLeft ℂ (GTL.xSeq ρ false i 0))
  refine ⟨g, hg, Eq.mp (congrArg (IsGeneratingPoly g) (funext fun r => ?_)) h⟩
  rw [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, GTL.xSeq_commutator,
    if_pos rfl, add_zero]
  rfl

end Field

/-- The poles of the series of the `x^±_{i,r}` on a module are among the poles of the module. -/
theorem poles_xOp_subset (hħ : ħ ≠ 0) (s : Bool) (i : I) :
    RationalSeries.poles (xOp C ħ V s i) ⊆ poleSet C ħ V := fun _ h =>
  Set.mem_iUnion_of_mem i (.inr (Set.mem_iUnion_of_mem s
    (by rwa [xPoles, RationalSeries.poles_const_smul hħ])))

/-- The poles of the series of the `ξ_{i,r}` on a module are among the poles of the module. -/
theorem poles_xiOp_subset (hħ : ħ ≠ 0) (i : I) :
    RationalSeries.poles (xiOp C ħ V i) ⊆ poleSet C ħ V := fun _ h =>
  Set.mem_iUnion_of_mem i (.inl (.inl (by rwa [xiPoles, RationalSeries.poles_const_smul hħ])))

/-- If `z` is not in the set `A` moved by `s`, then `z - s` is not in `A`. -/
theorem sub_notMem {s : ℂ} {A : Set ℂ} {z : ℂ} (h : z ∉ (· + s) '' A) : z - s ∉ A := fun hz =>
  h ⟨z - s, hz, sub_add_cancel z s⟩

section Contour

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hħ : ħ ≠ 0) {s : ℂ}
  {ι : Type*} [Fintype ι] {a : ι → ℂ} {γ : ∀ j, Path (a j) (a j)}
include hħ

omit hħ in
/-- The matrix coefficients of `ξ_i(u)` are analytic off the poles. -/
theorem analyticAt_xiField (i : I) (L : Module.End ℂ V →ₗ[ℂ] ℂ) {z : ℂ}
    (hz : z ∉ RationalSeries.poles (xiOp C ħ V i)) :
    AnalyticAt ℂ (fun z => L (xiField C ħ V i z)) z := by
  simp only [xiField, map_add, map_smul, smul_eq_mul]
  exact analyticAt_const.fun_add (analyticAt_const.fun_mul
    (analyticAt_map_value (exists_isGeneratingPoly_xiOp i) L hz))

omit hħ in
/-- The matrix coefficients of `ξ_i(u)` are meromorphic at every point. -/
theorem meromorphicAt_xiField (i : I) (L : Module.End ℂ V →ₗ[ℂ] ℂ) (z : ℂ) :
    MeromorphicAt (fun z => L (xiField C ħ V i z)) z := by
  simp only [xiField, map_add, map_smul, smul_eq_mul]
  exact (MeromorphicAt.const _ z).fun_add ((MeromorphicAt.const _ z).fun_mul
    (meromorphicAt_map_value (exists_isGeneratingPoly_xiOp i) L z))

/-- The integral in the formula for `x^+_{i,r}`. -/
theorem eventually_contour_xPlus
    (h : Encloses γ (poleSet C ħ W) ((· + s) '' poleSet C ħ V)) (i : I) (r : ℕ)
    (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ W true i),
        (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε), z ^ r * φ (xiField C ħ V i (z - s) v) *
          ψ (RationalSeries.value (xOp C ħ W true i) z w) =
      ħ⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => z ^ r *
        φ (xiField C ħ V i (z - s) v) * ψ (xField C ħ W true i z w)) z) := by
  have hψ := exists_isGeneratingPoly_xOp (C := C) (ħ := ħ) (V := W) true i
  set L : Module.End ℂ V →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ v
  set L' : Module.End ℂ W →ₗ[ℂ] ℂ := ψ ∘ₗ LinearMap.applyₗ w
  have hsub (z : ℂ) : AnalyticAt ℂ (fun z => z - s) z := analyticAt_id.sub analyticAt_const
  filter_upwards [h.eventually_finsum (F := fun z => z ^ r * φ (xiField C ħ V i (z - s) v) *
      ψ (RationalSeries.value (xOp C ħ W true i) z w)) (GTL.finite_poles hψ)
    ((GTL.finite_poles (exists_isGeneratingPoly_xiOp i)).image (· + s))
    (poles_xOp_subset hħ true i) (Set.image_mono (poles_xiOp_subset hħ i))
    (fun z hz => by
      rw [Set.mem_union, not_or] at hz
      exact ((analyticAt_id.fun_pow r).fun_mul (AnalyticAt.fun_comp
        (g := fun z => L (xiField C ħ V i z)) (f := fun z => z - s)
        (analyticAt_xiField i L (sub_notMem hz.2)) (hsub z))).fun_mul
          (analyticAt_map_value hψ L' hz.1) |>.differentiableAt)
    fun z _ => (analyticAt_id.meromorphicAt.fun_pow r).fun_mul
      ((meromorphicAt_xiField i L _).comp_analyticAt (hsub z)) |>.fun_mul
        (meromorphicAt_map_value hψ L' z)] with ε hε
  rw [hε, mul_left_comm ħ⁻¹]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.mul_sum _ _ _).symm)
  rw [← curveIntegral_const_mul]
  refine curveIntegral_congr fun t => ?_
  rw [xField, LinearMap.smul_apply, map_smul, smul_eq_mul]
  field_simp

/-- The integral in the formula for `x^-_{i,r}`. -/
theorem eventually_contour_xMinus
    (h : Encloses γ ((· + s) '' poleSet C ħ V) (poleSet C ħ W)) (i : I) (r : ℕ)
    (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ V false i),
        (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p + s, ε), z ^ r *
          φ (RationalSeries.value (xOp C ħ V false i) (z - s) v) * ψ (xiField C ħ W i z w) =
      ħ⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => z ^ r *
        φ (xField C ħ V false i (z - s) v) * ψ (xiField C ħ W i z w)) z) := by
  have hφ := exists_isGeneratingPoly_xOp (C := C) (ħ := ħ) (V := V) false i
  set L : Module.End ℂ V →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ v
  set L' : Module.End ℂ W →ₗ[ℂ] ℂ := ψ ∘ₗ LinearMap.applyₗ w
  have hsub (z : ℂ) : AnalyticAt ℂ (fun z => z - s) z := analyticAt_id.sub analyticAt_const
  filter_upwards [h.eventually_finsum (F := fun z => z ^ r *
      φ (RationalSeries.value (xOp C ħ V false i) (z - s) v) * ψ (xiField C ħ W i z w))
    ((GTL.finite_poles hφ).image (· + s)) (GTL.finite_poles (exists_isGeneratingPoly_xiOp i))
    (Set.image_mono (poles_xOp_subset hħ false i)) (poles_xiOp_subset hħ i)
    (fun z hz => by
      rw [Set.mem_union, not_or] at hz
      exact ((analyticAt_id.fun_pow r).fun_mul (AnalyticAt.fun_comp
        (g := fun z => L (RationalSeries.value (xOp C ħ V false i) z)) (f := fun z => z - s)
        (analyticAt_map_value hφ L (sub_notMem hz.1)) (hsub z))).fun_mul
          (analyticAt_xiField i L' hz.2) |>.differentiableAt)
    fun z _ => (analyticAt_id.meromorphicAt.fun_pow r).fun_mul
      ((meromorphicAt_map_value hφ L _).comp_analyticAt (hsub z)) |>.fun_mul
        (meromorphicAt_xiField i L' z)] with ε hε
  rw [finsum_mem_image (add_left_injective s).injOn] at hε
  rw [hε, mul_left_comm ħ⁻¹]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.mul_sum _ _ _).symm)
  rw [← curveIntegral_const_mul]
  refine curveIntegral_congr fun t => ?_
  rw [xField, LinearMap.smul_apply, map_smul, smul_eq_mul]
  field_simp

end Contour

/-- There are such curves, for example small circles. -/
theorem exists_contours [Finite I] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {s : ℂ}
    (hd : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W)) :
    ∃ (A B : Finset ℂ) (ε : ℝ),
      Encloses (fun p : A => circlePath p ε) ((· + s) '' poleSet C ħ V) (poleSet C ħ W) ∧
      Encloses (fun p : B => circlePath p ε) (poleSet C ħ W) ((· + s) '' poleSet C ħ V) := by
  have hV := (GTL.finite_poleSet (C := C) (ħ := ħ) (V := V)).image (· + s)
  have hW := GTL.finite_poleSet (C := C) (ħ := ħ) (V := W)
  have h₁ := eventually_encloses (A := hV.toFinset) hW.isClosed (by simpa using hd)
  have h₂ := eventually_encloses (A := hW.toFinset) hV.isClosed (by simpa using hd.symm)
  obtain ⟨ε, h₁, h₂⟩ := (h₁.and h₂).exists
  rw [Set.Finite.coe_toFinset] at h₁ h₂
  exact ⟨_, _, ε, h₁, h₂⟩

/-- **The definition of Gautam and Toledano Laredo.** For any closed curves `γ₁` and `γ₂`, of which
the first encloses the poles of `V` moved by `s` and the second those of `W`, and neither the
others, the deformed Drinfeld tensor product is given by the integrals along them. -/
theorem isDrinfeldTensor_iff_contours [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hħ : ħ ≠ 0)
    {s : ℂ} (hd : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W))
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {a₁ : ι₁ → ℂ} {a₂ : ι₂ → ℂ}
    {γ₁ : ∀ j, Path (a₁ j) (a₁ j)} {γ₂ : ∀ j, Path (a₂ j) (a₂ j)}
    (h₁ : Encloses γ₁ ((· + s) '' poleSet C ħ V) (poleSet C ħ W))
    (h₂ : Encloses γ₂ (poleSet C ħ W) ((· + s) '' poleSet C ħ V)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
    IsDrinfeldTensor C ħ s e ↔
      (∀ i r v w, xi C ħ i r • e (v ⊗ₜ w) =
        e (shiftedOp (xiOp C ħ V i) s r v ⊗ₜ w + v ⊗ₜ (xi C ħ i r • w) + ħ •
          ∑ p ∈ Finset.range r, shiftedOp (xiOp C ħ V i) s p v ⊗ₜ (xi C ħ i (r - 1 - p) • w))) ∧
      (∀ i r φ ψ v w, dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C ħ true i r • e (v ⊗ₜ w))) =
        φ (shiftedOp (xOp C ħ V true i) s r v) * ψ w + ħ⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ *
          ∑ j, ∫ᶜ z in γ₂ j, form (fun z => z ^ r * φ (xiField C ħ V i (z - s) v) *
            ψ (xField C ħ W true i z w)) z)) ∧
      ∀ i r φ ψ v w, dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (x C ħ false i r • e (v ⊗ₜ w))) =
        φ v * ψ (x C ħ false i r • w) + ħ⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ *
          ∑ j, ∫ᶜ z in γ₁ j, form (fun z => z ^ r * φ (xField C ħ V false i (z - s) v) *
            ψ (xiField C ħ W i z w)) z) := by
  have hp i r φ ψ v w := eventually_contour_xPlus hħ h₂ i r φ ψ v w
  have hm i r φ ψ v w := eventually_contour_xMinus hħ h₁ i r φ ψ v w
  constructor
  · intro h
    refine ⟨h.xi_apply, fun i r φ ψ v w => ?_, fun i r φ ψ v w => ?_⟩
    · obtain ⟨ε, h, h'⟩ := ((h.xPlus_apply i r φ ψ v w).and (hp i r φ ψ v w)).exists
      rw [h, h']
    · obtain ⟨ε, h, h'⟩ := ((h.xMinus_apply i r φ ψ v w).and (hm i r φ ψ v w)).exists
      rw [h, h']
  · rintro ⟨hxi, hplus, hminus⟩
    exact {
      finiteDimensional := ⟨inferInstance, inferInstance⟩
      disjoint_poleSet := hd
      xi_apply := hxi
      xPlus_apply := fun i r φ ψ v w => (hp i r φ ψ v w).mono fun ε h => by rw [hplus, h]
      xMinus_apply := fun i r φ ψ v w => (hm i r φ ψ v w).mono fun ε h => by rw [hminus, h] }

end Checks.YangianContours

/-
Completely positive slices of an isometry into a tensor product.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConePositive

/-!
# Completely positive slices

An isometry of a standard space into a tensor product `X ⊗ V`, cone into cone, has for every
vector `Ω` of the natural cone of `X` the slice `y ↦ v* (Ω ⊗ y)`. It is completely positive from
the natural cone of `V` to that of the standard space, and these slices have total ranges.

## Main results

* `FieldTheoryResults.ConformalNets.tensorVector_self_mem_naturalCone`: cone vectors tensored with the reference.
* `FieldTheoryResults.ConformalNets.slice_nonneg`: the slices are completely positive.
* `FieldTheoryResults.ConformalNets.slice_comp`: they intertwine what the second factor does.
* `FieldTheoryResults.ConformalNets.dense_span_slices`: their ranges are total.
-/

open Filter Topology TomitaTakesaki VonNeumannAlgebra
open HilbertTensor (inner_tensorVector map_tensorVector tensorCLM tensorCLM_apply)
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {X V H : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : VonNeumannAlgebra X} {M₁ : VonNeumannAlgebra V} {ξ : X} {η : V}

/-- A vector of the natural cone tensored with the reference vector is in the natural cone. -/
theorem tensorVector_self_mem_naturalCone (hξ : IsCyclicSeparating A ξ) (hη : IsCyclicSeparating M₁ η)
    (hΩ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ η)) {x : X}
    (hx : x ∈ hξ.naturalCone) : tensorVector x η ∈ hΩ.naturalCone := by
  refine hΩ.mem_naturalCone_iff.2 fun w hw => ?_
  have hc : Convex ℝ {x : X | 0 ≤ ⟪tensorVector x η, w⟫_ℂ} := fun p hp q hq s t hs ht _ => by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [← Complex.coe_smul s, ← Complex.coe_smul t, HilbertTensor.add_tensorVector,
      HilbertTensor.smul_tensorVector, HilbertTensor.smul_tensorVector, inner_add_left,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
    exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 hs) hp)
      (mul_nonneg (Complex.zero_le_real.2 ht) hq)
  refine (isClosed_Ici.preimage (((tensorCLM (H := X) (K := V)).flip η).continuous.inner
    continuous_const : Continuous fun x : X => ⟪tensorVector x η, w⟫_ℂ)).closure_subset_iff.2
      (convexHull_min ?_ hc) hx
  rintro _ ⟨a, ha, rfl⟩
  refine hΩ.inner_naturalCone_nonneg ?_ hw
  have h := hΩ.mul_conjOp_mem_naturalCone
    (map_mem_spatialTensor ha (one_mem M₁)) hΩ.self_mem_naturalCone
  convert h using 1
  rw [hΩ.conjOp_apply_self, map_tensorVector, J_tensorVector hξ hη hΩ, map_tensorVector,
    one_apply_eq_self, one_apply_eq_self, hη.J_self]
  rfl

/-- **The slices are completely positive.** -/
theorem slice_nonneg {M₂ : VonNeumannAlgebra H} {ζ : H} (hξ : IsCyclicSeparating A ξ)
    (hη : IsCyclicSeparating M₁ η) (hζ : IsCyclicSeparating M₂ ζ)
    (hΩ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ η))
    (v : H →ₗᵢ[ℂ] HilbertTensor X V) (hvc : ∀ u ∈ hζ.naturalCone, v u ∈ hΩ.naturalCone)
    (hvJ : ∀ u, v (hζ.subspace.J u) = hΩ.subspace.J (v u))
    (hvM : ∀ n ∈ M₂, ∃ m ∈ spatialTensor A M₁, ∀ u, v (n u) = m (v u))
    {x : X} (hx : x ∈ hξ.naturalCone) {P : Type} [Fintype P] (y : P → V →L[ℂ] V)
    (z : P → H →L[ℂ] H) (hy : ∀ p, y p ∈ M₁) (hz : ∀ p, z p ∈ M₂) :
    0 ≤ ∑ p, ∑ q, ⟪z p (hζ.subspace.J (z q ζ)),
      (v.toContinuousLinearMap.adjoint ∘L tensorCLM x) (y p (hη.subspace.J (y q η)))⟫_ℂ := by
  choose m hm hmv using fun p => hvM (z p) (hz p)
  let K := hΩ.subspace
  let Φ := tensorVector x η
  let Ψ := v ζ
  have hΦ : Φ ∈ hΩ.naturalCone := tensorVector_self_mem_naturalCone hξ hη hΩ hx
  have hΨ : Ψ ∈ hΩ.naturalCone := hvc ζ hζ.self_mem_naturalCone
  let a : P → HilbertTensor X V →L[ℂ] HilbertTensor X V := fun p => HilbertTensor.map 1 (y p)
  have ha : ∀ p, a p ∈ spatialTensor A M₁ := fun p => map_mem_spatialTensor (one_mem A) (hy p)
  let c : P → HilbertTensor X V →L[ℂ] HilbertTensor X V := fun p => star (a p) * m p
  have hc : ∀ p, c p ∈ spatialTensor A M₁ := fun p => mul_mem (star_mem (ha p)) (hm p)
  have hterm : ∀ p q, ⟪z p (hζ.subspace.J (z q ζ)),
      (v.toContinuousLinearMap.adjoint ∘L tensorCLM x) (y p (hη.subspace.J (y q η)))⟫_ℂ =
        ⟪c p (K.J (c q Ψ)), Φ⟫_ℂ := fun p q => by
    have hright : tensorVector x (y p (hη.subspace.J (y q η))) = a p (K.conjOp (a q) Φ) := by
      rw [StandardSubspace.conjOp_apply, hΩ.J_of_mem_naturalCone hΦ]
      show _ = a p (K.J (HilbertTensor.map 1 (y q) (tensorVector x η)))
      rw [map_tensorVector, J_tensorVector hξ hη hΩ, one_apply_eq_self,
        hξ.J_of_mem_naturalCone hx, map_tensorVector, one_apply_eq_self]
    rw [ContinuousLinearMap.comp_apply, tensorCLM_apply, ContinuousLinearMap.adjoint_inner_right,
      LinearIsometry.coe_toContinuousLinearMap, hmv, hvJ, hmv, hright,
      ← ContinuousLinearMap.adjoint_inner_left (a p), ← ContinuousLinearMap.star_eq_adjoint]
    -- the commutant moves through
    show ⟪c p (K.J (m q Ψ)), K.conjOp (a q) Φ⟫_ℂ = _
    have e1 : K.J (m q Ψ) = K.conjOp (m q) Ψ := by
      rw [StandardSubspace.conjOp_apply, hΩ.J_of_mem_naturalCone hΨ]
    have e2 : K.J (c q Ψ) = K.conjOp (c q) Ψ := by
      rw [StandardSubspace.conjOp_apply, hΩ.J_of_mem_naturalCone hΨ]
    rw [e2, e1, ← hΩ.conjOp_comm (hm q) (hc p), ← hΩ.conjOp_comm (hc q) (hc p)]
    show ⟪K.J (m q (K.J (c p Ψ))), K.J (a q (K.J Φ))⟫_ℂ =
      ⟪K.J (star (a q) (m q (K.J (c p Ψ)))), Φ⟫_ℂ
    conv_rhs => rw [← K.J_J Φ]
    rw [StandardSubspace.inner_J_J, StandardSubspace.inner_J_J,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [hterm]
  rw [show (∑ p, ∑ q, ⟪c p (K.J (c q Ψ)), Φ⟫_ℂ) =
    ⟪(∑ p, c p) (K.J ((∑ q, c q) Ψ)), Φ⟫_ℂ by
      simp only [sum_apply, map_sum, sum_inner]
      exact Finset.sum_comm]
  refine hΩ.inner_naturalCone_nonneg ?_ hΦ
  have h := hΩ.mul_conjOp_mem_naturalCone (a := ∑ p, c p) (sum_mem fun p _ => hc p) hΨ
  rwa [StandardSubspace.conjOp_apply, hΩ.J_of_mem_naturalCone hΨ] at h

/-- A slice intertwines what the isometry carries to the second factor. -/
theorem slice_comp (v : H →ₗᵢ[ℂ] HilbertTensor X V) {g : V →L[ℂ] V} {n : H →L[ℂ] H}
    (h : ∀ u, v (star n u) = HilbertTensor.map 1 (star g) (v u)) (x : X) :
    (v.toContinuousLinearMap.adjoint ∘L tensorCLM x) ∘L g =
      n ∘L (v.toContinuousLinearMap.adjoint ∘L tensorCLM x) := by
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, tensorCLM_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left n, ← ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.comp_apply, tensorCLM_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, h, ← star_one, ← HilbertTensor.star_map,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    map_tensorVector, one_apply_eq_self]

omit [CompleteSpace V] in
/-- **The slices at cone vectors have total ranges.** -/
theorem dense_span_slices (hξ : IsCyclicSeparating A ξ) (v : H →ₗᵢ[ℂ] HilbertTensor X V) :
    Dense (Submodule.span ℂ {u | ∃ x ∈ hξ.naturalCone, ∃ w,
      (v.toContinuousLinearMap.adjoint ∘L tensorCLM x) w = u} : Set H) := by
  let a := v.toContinuousLinearMap.adjoint
  have hd := HilbertTensor.dense_span_of_dense (dense_span_naturalCone hξ)
    (t := (Set.univ : Set V)) (by simp [Submodule.span_univ])
  have hsurj : Function.Surjective a := fun u => ⟨v u, adjoint_apply_isometry v u⟩
  refine (hsurj.denseRange.dense_image a.continuous hd).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, w, -, rfl⟩ := hz
    exact Submodule.subset_span ⟨x, hx, w, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [map_smul]; exact Submodule.smul_mem _ c hp

end FieldTheoryResults.ConformalNets

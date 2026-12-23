import Canon.Lemmas.Checks.CompactQuantumGroup.CompactOperators
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# `K(H) ⊗ A` is the minimal tensor product of the compact operators with `A`

The minimal tensor product of two C*-algebras, with or without units, is the completion of their
algebraic tensor product for the spatial norm: the norm of `∑ kᵢ ⊗ aᵢ` is the supremum of the norms
of `∑ π kᵢ ⊗ ρ aᵢ` over all pairs of representations `π`, `ρ` on Hilbert spaces.

* `CStarMinTensor.exists_compactTensor_completion`: `CStarMinTensor.compactTensor H A` is the
  completion for the spatial norm of the algebraic tensor product of the C*-algebra `K(H)` of
  compact operators with `A`.
* `CStarMinTensor.exists_compactTensor_equiv`: every such completion is `*`-isomorphic to it.
-/

noncomputable section

open Checks.CompactQuantumGroup
open scoped TensorProduct

universe u

/-- Two completions of a `*`-algebra for the same norm are `*`-isomorphic. -/
theorem exists_starAlgEquiv_of_norm_eq {X C D : Type*} [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D] (j : X →⋆ₙₐ[ℂ] C) (t : X →⋆ₙₐ[ℂ] D)
    (hj : DenseRange j) (ht : DenseRange t) (h : ∀ x, ‖j x‖ = ‖t x‖) :
    ∃ e : C ≃⋆ₐ[ℂ] D, ∀ x, e (j x) = t x := by
  let e := (LinearEquiv.refl ℂ X).extend (j : X →ₗ[ℂ] C) (t : X →ₗ[ℂ] D) hj
    ⟨1, fun x => ((one_mul _).trans (h x)).ge⟩ ht ⟨1, fun x => ((one_mul _).trans (h x).symm).ge⟩
  have he (x : X) : e (j x) = t x :=
    LinearEquiv.extend_eq _ (j : X →ₗ[ℂ] C) (t : X →ₗ[ℂ] D) _ _ _ _ x
  exact ⟨StarAlgEquiv.ofBijective (F := C →⋆ₙₐ[ℂ] D)
    { toFun := e
      map_smul' := map_smul e
      map_zero' := map_zero e
      map_add' := map_add e
      map_mul' := fun a b => hj.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
        (fun x y => by rw [← map_mul, he, he, he, map_mul]) a b
      map_star' := fun a => hj.induction_on a (isClosed_eq (by fun_prop) (by fun_prop))
        fun x => by rw [← map_star, he, he, map_star] } e.bijective, he⟩

namespace CStarMinTensor

variable {H A : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A]

/-- The elementary tensors of the compact operators lie in `K(H) ⊗ A`. -/
theorem tmul_mem_compactTensor (k : compactOperators H) (a : A) :
    tmul (k : H →L[ℂ] H) a ∈ compactTensor H A := by
  rw [← SetLike.mem_coe, coe_compactTensor]
  exact subset_closure (Submodule.subset_span ⟨k, a, rfl⟩)

variable (H A) in
/-- The linear map `k ⊗ a ↦ k ⊗ a` from the algebraic tensor product of the compact operators and
`A` to `B(H) ⊗ A`. -/
private def compactLinearMap : compactOperators H ⊗[ℂ] A →ₗ[ℂ] CStarMinTensor (H →L[ℂ] H) A :=
  (ofAlgTensor (H →L[ℂ] H) A).toAlgHom.toLinearMap ∘ₗ TensorProduct.map
    (NonUnitalStarSubalgebraClass.subtype (compactOperators H) : _ →ₗ[ℂ] _) LinearMap.id

private theorem compactLinearMap_tmul (k : compactOperators H) (a : A) :
    compactLinearMap H A (k ⊗ₜ a) = tmul (k : H →L[ℂ] H) a :=
  rfl

private theorem compactLinearMap_mul (x y : compactOperators H ⊗[ℂ] A) :
    compactLinearMap H A (x * y) = compactLinearMap H A x * compactLinearMap H A y := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]
  | tmul k a =>
    induction y using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add x z hx hz => rw [mul_add, map_add, map_add, mul_add, hx, hz]
    | tmul l b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, compactLinearMap_tmul, compactLinearMap_tmul,
        compactLinearMap_tmul, tmul_mul_tmul]
      rfl

private theorem compactLinearMap_star (x : compactOperators H ⊗[ℂ] A) :
    compactLinearMap H A (star x) = star (compactLinearMap H A x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [star_zero, map_zero, star_zero]
  | add x z hx hz => rw [star_add, map_add, map_add, star_add, hx, hz]
  | tmul k a =>
    rw [TensorProduct.star_tmul, compactLinearMap_tmul, compactLinearMap_tmul, star_tmul]
    rfl

private theorem compactLinearMap_mem (x : compactOperators H ⊗[ℂ] A) :
    compactLinearMap H A x ∈ compactTensor H A := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul k a => exact tmul_mem_compactTensor k a

/-- `K(H) ⊗ A` is the minimal tensor product of the C*-algebra `K` of compact operators on `H` with
`A`: the elementary tensors `k ⊗ a` give a `*`-homomorphism with dense range from the algebraic
tensor product, and the norm of the image of `∑ kᵢ ⊗ aᵢ` is the spatial norm, the supremum of the
norms of `∑ π kᵢ ⊗ ρ aᵢ` over all representations `π` of `K` and `ρ` of `A` on Hilbert spaces. -/
theorem exists_compactTensor_completion (K : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hK : ∀ T : H →L[ℂ] H, T ∈ K ↔ IsCompactOperator T) :
    ∃ j : K ⊗[ℂ] A →⋆ₙₐ[ℂ] compactTensor H A,
      (∀ k a, (j (k ⊗ₜ a) : CStarMinTensor (H →L[ℂ] H) A) = tmul (k : H →L[ℂ] H) a) ∧
      DenseRange j ∧ ∀ (n : ℕ) (k : Fin n → K) (a : Fin n → A),
        IsLUB {r : ℝ | ∃ (L M : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
            (_ : CompleteSpace L) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
            (_ : CompleteSpace M) (π : K →⋆ₙₐ[ℂ] (L →L[ℂ] L)) (ρ : A →⋆ₐ[ℂ] (M →L[ℂ] M)),
            r = ‖∑ i, TensorProduct.mapL (π (k i)) (ρ (a i))‖}
          ‖j (∑ i, k i ⊗ₜ a i)‖ := by
  obtain rfl : K = compactOperators H := SetLike.ext hK
  refine ⟨{ toFun := fun x => ⟨compactLinearMap H A x, compactLinearMap_mem x⟩
            map_smul' := fun c x => Subtype.ext (map_smul (compactLinearMap H A) c x)
            map_zero' := Subtype.ext (map_zero (compactLinearMap H A))
            map_add' := fun x y => Subtype.ext (map_add (compactLinearMap H A) x y)
            map_mul' := fun x y => Subtype.ext (compactLinearMap_mul x y)
            map_star' := fun x => Subtype.ext (compactLinearMap_star x) },
    fun _ _ => rfl, fun z => ?_, fun n k a => ?_⟩
  · have hz := z.2
    rw [← SetLike.mem_coe, coe_compactTensor] at hz
    refine closure_subtype.2 (closure_mono (fun w hw => ?_) hz)
    have hle : Submodule.span ℂ {z | ∃ (k : compactOperators H) (a : A),
        z = tmul (k : H →L[ℂ] H) a} ≤ LinearMap.range (compactLinearMap H A) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, a, rfl⟩
      exact ⟨k ⊗ₜ a, rfl⟩
    obtain ⟨x, rfl⟩ := hle hw
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · change IsLUB _ ‖compactLinearMap H A _‖
    rw [map_sum]
    exact isLUB_norm_sum_tmul k a

/-- A C*-algebra `D` in which the algebraic tensor product of the compact operators and `A` has
dense image and the spatial norm is `*`-isomorphic to `K(H) ⊗ A` by `k ⊗ a ↦ k ⊗ a`. -/
theorem exists_compactTensor_equiv (K : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H))
    (hK : ∀ T : H →L[ℂ] H, T ∈ K ↔ IsCompactOperator T) {D : Type*} [NonUnitalCStarAlgebra D]
    (t : K ⊗[ℂ] A →⋆ₙₐ[ℂ] D) (ht : DenseRange t) (h : ∀ (n : ℕ) (k : Fin n → K) (a : Fin n → A),
      IsLUB {r : ℝ | ∃ (L M : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
          (_ : CompleteSpace L) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
          (_ : CompleteSpace M) (π : K →⋆ₙₐ[ℂ] (L →L[ℂ] L)) (ρ : A →⋆ₐ[ℂ] (M →L[ℂ] M)),
          r = ‖∑ i, TensorProduct.mapL (π (k i)) (ρ (a i))‖}
        ‖t (∑ i, k i ⊗ₜ a i)‖) :
    ∃ e : D ≃⋆ₐ[ℂ] compactTensor H A,
      ∀ k a, (e (t (k ⊗ₜ a)) : CStarMinTensor (H →L[ℂ] H) A) = tmul (k : H →L[ℂ] H) a := by
  obtain rfl : K = compactOperators H := SetLike.ext hK
  obtain ⟨j, hj, hd, hn⟩ := exists_compactTensor_completion (A := A) (compactOperators H) hK
  have key (x) : ‖t x‖ = ‖j x‖ := by
    obtain ⟨n, k, a, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
    exact (h n k a).unique (hn n k a)
  obtain ⟨e, he⟩ := exists_starAlgEquiv_of_norm_eq t j ht hd key
  exact ⟨e, fun k a => by rw [he, hj]⟩

end CStarMinTensor

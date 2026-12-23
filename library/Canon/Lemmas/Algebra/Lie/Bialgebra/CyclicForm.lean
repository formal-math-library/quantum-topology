/-
The axioms of a Lie bialgebra with the co-Jacobi identity as a cyclic sum.
-/
import Canon.Algebra.Lie.Bialgebra.Defs

/-!
# Lie bialgebras by the cyclic co-Jacobi identity

The structure `LieBialgebra` asks that the cobracket has values in the span of the antisymmetric
tensors, and writes the co-Jacobi identity in the form of Leibniz. Where `2` is invertible this is
the definition with an antisymmetric cobracket and a cyclic sum.

## Main results

* `LieBialgebra.exists_cobracket_eq_iff`: a linear map `δ : L → L ⊗ L` is the cobracket of a Lie
  bialgebra exactly when it is antisymmetric, satisfies the cyclic co-Jacobi identity and is a
  cocycle.
-/

open TensorProduct

namespace LieBialgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {δ : L →ₗ[R] L ⊗[R] L}

/-- Where `2` is invertible, the tensors that the flip negates are those of the definition. -/
theorem mem_span_iff_comm_eq_neg (h2 : IsUnit (2 : R)) {t : L ⊗[R] L} :
    t ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ[R] b - b ⊗ₜ a} ↔
      TensorProduct.comm R L L t = -t := by
  refine ⟨fun ht => ?_, fun h => ?_⟩
  · have h : Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ[R] b - b ⊗ₜ a} ≤
        LinearMap.ker ((TensorProduct.comm R L L).toLinearMap + LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      simp
    exact eq_neg_of_add_eq_zero_left (h ht)
  have hs (s : L ⊗[R] L) : s - TensorProduct.comm R L L s ∈
      Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ[R] b - b ⊗ₜ a} := by
    induction s with
    | zero => simp
    | tmul a b => exact Submodule.subset_span ⟨a, b, by simp⟩
    | add s s' hs hs' => rw [map_add, add_sub_add_comm]; exact add_mem hs hs'
  have := hs t
  rw [h, sub_neg_eq_add, ← two_smul R] at this
  exact (Submodule.smul_mem_iff_of_isUnit _ h2).1 this

/-- Where `2` is invertible, a linear map `δ : L → L ⊗ L` is the cobracket of a Lie bialgebra
exactly when the flip negates its values, the cyclic permutations of `(δ ⊗ 1) δ x` have the sum
zero, and `δ ⁅x, y⁆ = x · δ y - y · δ x`. -/
theorem exists_cobracket_eq_iff (h2 : IsUnit (2 : R))
    {σ : (L ⊗[R] L) ⊗[R] L →ₗ[R] (L ⊗[R] L) ⊗[R] L}
    (hσ : ∀ a b c, σ (a ⊗ₜ b ⊗ₜ c) = b ⊗ₜ c ⊗ₜ a) :
    (∃ B : LieBialgebra R L, B.cobracket = δ) ↔
      (∀ x, TensorProduct.comm R L L (δ x) = -δ x) ∧
      (∀ x, δ.rTensor L (δ x) + σ (δ.rTensor L (δ x)) + σ (σ (δ.rTensor L (δ x))) = 0) ∧
      ∀ x y, δ ⁅x, y⁆ = ⁅x, δ y⁆ - ⁅y, δ x⁆ := by
  have h1 (t : L ⊗[R] L) :
      (TensorProduct.assoc R L L L).symm (δ.lTensor L (TensorProduct.comm R L L t)) =
        σ (σ (δ.rTensor L t)) := by
    induction t with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      induction δ a with
      | zero => simp
      | tmul c d => simp [hσ]
      | add s t hs ht => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hs, ht]
    | add s t hs ht => simp only [map_add, hs, ht]
  have h3 (m : (L ⊗[R] L) ⊗[R] L) :
      (TensorProduct.comm R L L).toLinearMap.rTensor L (σ (σ m)) =
        σ ((TensorProduct.comm R L L).toLinearMap.rTensor L m) := by
    refine LinearMap.congr_fun (f := (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ σ ∘ₗ σ)
      (g := σ ∘ₗ (TensorProduct.comm R L L).toLinearMap.rTensor L) ?_ m
    ext a b c
    simp [hσ]
  have hJ (hδ : ∀ x, TensorProduct.comm R L L (δ x) = -δ x) (x : L) :
      δ.lTensor L (δ x) = TensorProduct.assoc R L L L (δ.rTensor L (δ x)) +
        TensorProduct.assoc R L L L ((TensorProduct.comm R L L).toLinearMap.rTensor L
          ((TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)))) ↔
      δ.rTensor L (δ x) + σ (δ.rTensor L (δ x)) + σ (σ (δ.rTensor L (δ x))) = 0 := by
    have h4 : (TensorProduct.assoc R L L L).symm (δ.lTensor L (δ x)) =
        -σ (σ (δ.rTensor L (δ x))) := by
      rw [← h1, hδ, map_neg, map_neg, neg_neg]
    have h5 : (TensorProduct.comm R L L).toLinearMap.rTensor L (δ.rTensor L (δ x)) =
        -δ.rTensor L (δ x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.neg_apply,
        ← LinearMap.rTensor_neg]
      congr 2
      exact LinearMap.ext hδ
    rw [← (TensorProduct.assoc R L L L).symm.injective.eq_iff, map_add,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h4, map_neg, h3, h5, map_neg,
      neg_neg, eq_comm, eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨B, rfl⟩
    have hδ (x : L) := (mem_span_iff_comm_eq_neg h2).1 (B.cobracket_mem_span x)
    refine ⟨hδ, fun x => (hJ hδ x).1 (LinearMap.congr_fun B.coJacobi x), fun x y => ?_⟩
    have := LinearMap.congr_fun (congrArg (fun c : LieModule.Cohomology.twoCochain R L _ => c.1 x)
      B.cocycle) y
    exact (sub_eq_zero.1 this).symm
  · rintro ⟨hδ, hc, hl⟩
    refine ⟨⟨δ, fun x => (mem_span_iff_comm_eq_neg h2).2 (hδ x),
      LinearMap.ext fun x => (hJ hδ x).2 (hc x), ?_⟩, rfl⟩
    ext x y
    exact sub_eq_zero.2 (hl x y).symm

end LieBialgebra

/-
The tensor product of two irreducible nets is irreducible.
-/
import Canon.Lemmas.ConformalNet.FiniteSummands
import Canon.Lemmas.ConformalNet.TensorNet
import Canon.Lemmas.VonNeumann.SpatialTensor.Centre

/-!
# Tensor products of irreducible nets

A central element of the spatial tensor product of two factors is a scalar, so the tensor product
of two irreducible nets is irreducible.

## Main results

* `FieldTheoryResults.ConformalNets.isFactor_spatialTensor`: the spatial tensor product of two factors.
* `FieldTheoryResults.ConformalNets.isIrreducible_of_tensorProduct`: the statement for nets.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The spatial tensor product of two factors is a factor. -/
theorem isFactor_spatialTensor {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} (hM : M.IsFactor) (hN : N.IsFactor) :
    (spatialTensor M N).IsFactor := by
  refine ⟨Set.Subset.antisymm (fun c hc => ?_) (Set.range_subset_iff.2 fun k =>
    ⟨(spatialTensor M N).toStarSubalgebra.algebraMap_mem k,
      (spatialTensor M N).commutant.toStarSubalgebra.algebraMap_mem k⟩)⟩
  obtain ⟨k, hk⟩ := exists_mul_map_eq_smul hc.1 hc.2 (p := (1 : H →L[ℂ] H))
    (IsStarProjection.one (H →L[ℂ] H))
    (fun z hz hz' => by
      obtain ⟨l, hl⟩ := hM.inter_commutant.subset ⟨hz, hz'⟩
      exact ⟨l, by rw [mul_one, ← hl, Algebra.algebraMap_eq_smul_one]⟩)
    (q := (1 : K →L[ℂ] K))
    (fun z hz hz' => by
      obtain ⟨l, hl⟩ := hN.inter_commutant.subset ⟨hz, hz'⟩
      exact ⟨l, by rw [mul_one, ← hl, Algebra.algebraMap_eq_smul_one]⟩)
  refine ⟨k, ?_⟩
  rw [HilbertTensor.map_one, mul_one] at hk
  rw [hk, Algebra.algebraMap_eq_smul_one]

/-- **A tensor product of two irreducible nets is irreducible.** -/
theorem isIrreducible_of_tensorProduct {A B T : Net} (τ : Net.TensorProduct A B T)
    (hA : A.IsIrreducible) (hB : B.IsIrreducible) : T.IsIrreducible := by
  obtain ⟨U, hU, -⟩ := Net.exists_tensorProduct_alg A B
  have key : ∀ (I : Interval) (R : VonNeumannAlgCat.{0}), R = tensorAlg (A.alg I) (B.alg I) →
      R.alg.IsFactor := by
    rintro I _ rfl
    exact isFactor_spatialTensor (hA I) (hB I)
  have hUirr : U.IsIrreducible := fun I => key I _ (hU I)
  have h : ∀ I, ∃ φ : (T.alg I).Elements →⋆ₐ[ℂ] (U.alg I).Elements, Function.Bijective φ :=
    fun I => by
      rw [hU I]
      exact ⟨(τ.iso I).toStarAlgHom, τ.bijective I⟩
  choose φ hφ using h
  exact Net.isIrreducible_of_bijective φ hφ hUirr

end FieldTheoryResults.ConformalNets

end

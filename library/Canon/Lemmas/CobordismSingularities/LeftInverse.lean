import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Left inverses of families of injective linear maps

A continuous or smooth family of injective linear maps between coordinate spaces has a continuous
or smooth family of left inverses.

## Main definitions

* `CobordismSingularities.transposeMap`: the transpose of a linear map of coordinate spaces.
* `CobordismSingularities.leftInverse`: the left inverse of an injective linear map that vanishes on
  the vectors orthogonal to its range.

## Main results

* `CobordismSingularities.exists_continuous_leftInverse`,
  `CobordismSingularities.exists_contDiff_leftInverse`.
-/

open Function Set
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities

variable {r R : ℕ}

/-- The transpose of a linear map of coordinate spaces. -/
def transposeMap (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) : (Fin R → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, A (Pi.single i 1) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) j

/-- The coordinates of the transpose. -/
theorem transposeMap_apply (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) (w : Fin R → ℝ) (i : Fin r) :
    transposeMap A w i = ∑ j, A (Pi.single i 1) j * w j := by
  simp [transposeMap]

/-- The left inverse of an injective linear map that vanishes on the vectors orthogonal to its
range. -/
def leftInverse (A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ) : (Fin R → ℝ) →L[ℝ] Fin r → ℝ :=
  ((transposeMap A).comp A).inverse.comp (transposeMap A)

/-- An injective linear map followed by its transpose is injective. -/
theorem injective_transposeMap_comp {A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : Injective A) :
    Injective ((transposeMap A).comp A) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hexp : ∀ j, A v j = ∑ i, v i * A (Pi.single i 1) j := fun j => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    simp only [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (v i), ← smul_eq_mul, Pi.single_smul, map_smul]
    simp
  have hsq : ∑ j, A v j * A v j = 0 := by
    calc ∑ j, A v j * A v j = ∑ j, ∑ i, v i * (A (Pi.single i 1) j * A v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => arg 1; rw [hexp j]
          rw [Finset.sum_mul]
          simp only [mul_assoc]
      _ = ∑ i, v i * (transposeMap A).comp A v i := by
          rw [Finset.sum_comm]
          simp [transposeMap_apply, Finset.mul_sum]
      _ = 0 := by simp [hv]
  have h0 : ∀ j, A v j = 0 := fun j => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 hsq j (Finset.mem_univ j))
  exact hA ((funext h0).trans (map_zero A).symm)

/-- An injective linear map followed by its transpose is an isomorphism. -/
theorem exists_equiv_transposeMap_comp {A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : Injective A) :
    ∃ e : (Fin r → ℝ) ≃L[ℝ] Fin r → ℝ,
      (e : (Fin r → ℝ) →L[ℝ] Fin r → ℝ) = (transposeMap A).comp A :=
  ⟨(LinearEquiv.ofInjectiveEndo ((transposeMap A).comp A).toLinearMap
    (injective_transposeMap_comp hA)).toContinuousLinearEquiv, rfl⟩

/-- The left inverse of an injective linear map is one. -/
theorem leftInverse_apply {A : (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : Injective A) (v : Fin r → ℝ) :
    leftInverse A (A v) = v := by
  obtain ⟨e, he⟩ := exists_equiv_transposeMap_comp hA
  change ((transposeMap A).comp A).inverse ((transposeMap A).comp A v) = v
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

/-- A continuous family of injective linear maps between coordinate spaces has a continuous
family of left inverses. -/
theorem exists_continuous_leftInverse {P : Type*} [TopologicalSpace P]
    {A : P → (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : Continuous A) (hinj : ∀ p, Injective (A p)) :
    ∃ L : P → (Fin R → ℝ) →L[ℝ] Fin r → ℝ, Continuous L ∧ ∀ p v, L p (A p v) = v := by
  have hT : Continuous fun p => transposeMap (A p) := continuous_clm_apply.2 fun w =>
    continuous_pi fun i => by
      simp only [transposeMap_apply]
      exact continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp (hA.clm_apply continuous_const))).mul continuous_const
  refine ⟨fun p => leftInverse (A p), ?_, fun p => leftInverse_apply (hinj p)⟩
  refine Continuous.clm_comp (continuous_iff_continuousAt.2 fun p => ?_) hT
  obtain ⟨e, he⟩ := exists_equiv_transposeMap_comp (hinj p)
  have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e).continuousAt
  rw [he] at h
  exact ContinuousAt.comp' h (hT.clm_comp hA).continuousAt

/-- A smooth family of injective linear maps between coordinate spaces has a smooth family of left
inverses. -/
theorem exists_contDiff_leftInverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → (Fin r → ℝ) →L[ℝ] Fin R → ℝ} (hA : ContDiff ℝ ∞ A) (hinj : ∀ p, Injective (A p)) :
    ∃ L : P → (Fin R → ℝ) →L[ℝ] Fin r → ℝ, ContDiff ℝ ∞ L ∧ ∀ p v, L p (A p v) = v := by
  have hT : ContDiff ℝ ∞ fun p => transposeMap (A p) := contDiff_clm_apply_iff.2 fun w =>
    contDiff_pi.2 fun i => by
      simp only [transposeMap_apply]
      exact ContDiff.sum fun j _ =>
        ((contDiff_apply ℝ ℝ j).comp (hA.clm_apply contDiff_const)).mul contDiff_const
  refine ⟨fun p => leftInverse (A p), ?_, fun p => leftInverse_apply (hinj p)⟩
  refine ContDiff.clm_comp (contDiff_iff_contDiffAt.2 fun p => ?_) hT
  obtain ⟨e, he⟩ := exists_equiv_transposeMap_comp (hinj p)
  have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at h
  exact h.comp p (hT.clm_comp hA).contDiffAt

end CobordismSingularities

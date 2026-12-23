import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# The free Lie algebra as the primitive elements of the free algebra

The free Lie algebra may be introduced as the Lie algebra of the primitive elements of the free
algebra, for the coproduct that makes the variables primitive. Over a field of characteristic zero
the map of the free Lie algebra to the noncommutative polynomials has exactly these elements as
values, and it sends the homogeneous part of degree `n` onto the primitive elements that are
homogeneous of degree `n`.
-/

open TensorProduct

namespace Checks.FreeLie

attribute [local instance] LieRing.ofAssociativeRing

open FreeLieAlgebra

variable {K : Type*} [Field K] {X : Type*}

/-- The noncommutative polynomials of the elements of the free Lie algebra are the Lie
polynomials. -/
theorem range_toFreeAlgebra :
    (toFreeAlgebra K X).range =
      LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K)) := by
  apply le_antisymm
  · set L := LieSubalgebra.lieSpan K (FreeAlgebra K X) (Set.range (FreeAlgebra.ι K (X := X)))
    have h : toFreeAlgebra K X = L.incl.comp (lift K fun x =>
        (⟨FreeAlgebra.ι K x, LieSubalgebra.subset_lieSpan (Set.mem_range_self x)⟩ : L)) := by
      refine FreeLieAlgebra.hom_ext fun x => ?_
      simp [toFreeAlgebra]
    rintro _ ⟨u, rfl⟩
    have h1 := DFunLike.congr_fun h u
    exact h1 ▸ (lift K _ u : L).2
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨of K x, toFreeAlgebra_of x⟩

/-- Over a field of characteristic zero the homogeneous part of degree `n` of the free Lie algebra
is the space of the noncommutative polynomials `p` that are homogeneous of degree `n` and
primitive, `Δ p = p ⊗ 1 + 1 ⊗ p`. -/
theorem mem_map_gradedPart_iff [CharZero K] (n : ℕ) (p : FreeAlgebra K X) :
    p ∈ (gradedPart K X n).map (toFreeAlgebra K X : FreeLieAlgebra K X →ₗ[K] FreeAlgebra K X) ↔
      p ∈ FreeAlgebra.gradedPart K X n ∧
        Associator.freeComul K X p = p ⊗ₜ[K] 1 + 1 ⊗ₜ[K] p := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨toFreeAlgebra_mem_gradedPart hu, KV.freeComul_eq_of_mem_lieSpan ?_⟩
    rw [← range_toFreeAlgebra]
    exact ⟨u, rfl⟩
  · rintro ⟨hp, h⟩
    have h1 := KV.mem_lieSpan_of_freeComul_eq hp h
    rw [← range_toFreeAlgebra] at h1
    obtain ⟨u, rfl⟩ := h1
    have hu : u ∈ ⨆ n, gradedPart K X n := by rw [iSup_gradedPart]; exact Submodule.mem_top
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hu
    refine ⟨f n, hf n, ?_⟩
    apply (FreeAlgebra.basisFreeMonoid K X).repr.injective
    ext w
    by_cases hw : w.length = n
    · simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single n]
      · intro m _ hmn
        exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (toFreeAlgebra_mem_gradedPart (hf m))
          (hw.trans_ne hmn.symm)
      · intro hn
        rw [Finsupp.notMem_support_iff.mp hn, map_zero, map_zero, Finsupp.zero_apply]
    · rw [FreeAlgebra.repr_eq_zero_of_mem_gradedPart hp hw]
      exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart (toFreeAlgebra_mem_gradedPart (hf n)) hw

end Checks.FreeLie

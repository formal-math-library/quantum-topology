/-
Finite dimension of a direct sum of vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Direct sums of vector spaces of finite dimension

A direct sum of vector spaces over a field is of finite dimension exactly when every summand is
of finite dimension and all but finitely many summands are zero.

## Main result

* `ModuleCat.finite_directSum_iff`: the statement above, for a family of objects of the category
  of vector spaces.
-/

open CategoryTheory

universe u v w

/-- A family of vector spaces has finitely many non-zero members, each of finite dimension,
exactly when its direct sum is of finite dimension. -/
theorem ModuleCat.finite_directSum_iff {k : Type u} [Field k] {ι : Type v} [DecidableEq ι]
    (V : ι → ModuleCat.{w} k) :
    ({i | ¬ Limits.IsZero (V i)}.Finite ∧ ∀ i, FiniteDimensional k (V i)) ↔
      Module.Finite k (DirectSum ι fun i => V i) := by
  have hzero : ∀ i, Limits.IsZero (V i) ↔ Subsingleton (V i) := fun i =>
    ModuleCat.isZero_iff_subsingleton
  constructor
  · rintro ⟨hfin, hfd⟩
    refine ⟨?_⟩
    -- the direct sum is spanned by the finitely many non-zero summands
    have htop : (⊤ : Submodule k (DirectSum ι fun i => V i)) =
        ⨆ i ∈ hfin.toFinset, LinearMap.range (DirectSum.lof k ι (fun i => V i) i) := by
      refine le_antisymm ?_ le_top
      have h : (⨆ i, LinearMap.range (DirectSum.lof k ι (fun i => V i) i)) = ⊤ :=
        DFinsupp.iSup_range_lsingle (R := k) (M := fun i => V i)
      rw [← h]
      refine iSup_le fun i => ?_
      by_cases hi : Limits.IsZero (V i)
      · rw [hzero] at hi
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0, map_zero]
        exact Submodule.zero_mem _
      · exact le_biSup (fun i => LinearMap.range (DirectSum.lof k ι (fun i => V i) i))
          (hfin.mem_toFinset.2 hi)
    rw [htop]
    refine Submodule.fg_biSup _ _ fun i _ => ?_
    rw [LinearMap.range_eq_map]
    exact ((hfd i).1).map _
  · intro h
    have hfd : ∀ i, FiniteDimensional k (V i) := fun i =>
      Module.Finite.of_surjective (DirectSum.component k ι (fun i => V i) i) fun b =>
        ⟨DirectSum.lof k ι (fun i => V i) i b,
          DirectSum.component.lof_self (M := fun i => V i) k i b⟩
    refine ⟨?_, hfd⟩
    -- a non-zero vector in each non-zero summand: these vectors are linearly independent
    have hex : ∀ i : {i | ¬ Limits.IsZero (V i)}, ∃ x : V i, x ≠ 0 := fun i => by
      have hi : ¬ Subsingleton (V i) := fun hs => i.2 ((hzero i).2 hs)
      rw [not_subsingleton_iff_nontrivial] at hi
      exact exists_ne 0
    choose x hx using hex
    have hli : LinearIndependent k fun i : {i | ¬ Limits.IsZero (V i)} =>
        DirectSum.lof k ι (fun i => V i) i (x i) := by
      rw [linearIndependent_iff']
      intro s g hg j hj
      have h1 := congrArg (DirectSum.component k ι (fun i => V i) j) hg
      rw [map_sum, map_zero, Finset.sum_eq_single j] at h1
      · rw [map_smul, DirectSum.component.lof_self (R := k) (M := fun i => V i)] at h1
        exact (smul_eq_zero.1 h1).resolve_right (hx j)
      · intro i _ hij
        rw [map_smul, DirectSum.component.of (R := k) (M := fun i => V i),
          dif_neg fun h => hij (Subtype.ext h), smul_zero]
      · intro hj'
        exact absurd hj hj'
    exact Set.finite_coe_iff.1 hli.finite_of_isNoetherian

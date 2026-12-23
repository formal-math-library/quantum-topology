/-
Weak solutions of a compact perturbation of a symmetric operator of index zero are solutions.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Weak solutions and compact perturbations

Let `T : P → Y` be symmetric with respect to an injective map `j : P → Y` into a Hilbert space
and Fredholm of index zero, and `L` symmetric and compact.  Then `T + L` is Fredholm of index
zero, so the image under `j` of its kernel, which is orthogonal to its range, is the whole
orthogonal complement of the range, and every weak solution of `T + L` is a solution.

## Main results

* `LongNeck.orthogonal_range_eq_of_index_eq_zero`: the complement of the range of a symmetric
  operator of index zero.
* `LongNeck.exists_eq_of_forall_inner`: weak solutions of `T + L` are solutions.
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap (IsFredholm)
open Module

noncomputable section

namespace LongNeck

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [CompleteSpace Y] {j T L : P →L[ℝ] Y}

/-- The orthogonal complement of the range of a symmetric operator of index zero is the image of
its kernel. -/
theorem orthogonal_range_eq_of_index_eq_zero (hj : Function.Injective j) (hT : IsFredholm T)
    (hi : T.toLinearMap.index = 0) (hsym : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) :
    (T.range : Submodule ℝ Y)ᗮ = T.ker.map (j : P →ₗ[ℝ] Y) := by
  have : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
  have := hT.finite_ker
  let q : (Y ⧸ (T.range : Submodule ℝ Y)) ≃ₗ[ℝ] (T.range : Submodule ℝ Y)ᗮ :=
    Submodule.quotientEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal _)
  have : FiniteDimensional ℝ (Y ⧸ (T.range : Submodule ℝ Y)) := hT.finite_coker
  have : FiniteDimensional ℝ (T.range : Submodule ℝ Y)ᗮ := q.finiteDimensional
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.mem_orthogonal _ _ |>.2 fun y hy => ?_
    obtain ⟨b, rfl⟩ := hy
    show ⟪T b, j a⟫ = 0
    rw [hsym, show T a = 0 from ha, inner_zero_right]
  · rw [← (T.ker.equivMapOfInjective (j : P →ₗ[ℝ] Y) hj).finrank_eq, ← q.finrank_eq]
    rw [LinearMap.index_eq_finrank_sub, sub_eq_zero] at hi
    exact_mod_cast hi

/-- **Weak solutions are solutions.**  If `T` is symmetric and Fredholm of index zero and `L` is
symmetric and compact, a weak solution of `T + L` is a solution. -/
theorem exists_eq_of_forall_inner [CompleteSpace P] (hj : Function.Injective j)
    (hT : IsFredholm T) (hi : T.toLinearMap.index = 0) (hL : IsCompactOperator L)
    (hTs : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) (hLs : ∀ a b, ⟪L a, j b⟫ = ⟪j a, L b⟫) {v k : Y}
    (hweak : ∀ b, ⟪v, T b + L b⟫ = ⟪k, j b⟫) : ∃ a, j a = v ∧ T a + L a = k := by
  obtain ⟨hS, hSi⟩ := FloerAnalysis.isFredholm_add_compact hT hL
  have hsym : ∀ a b, ⟪(T + L) a, j b⟫ = ⟪j a, (T + L) b⟫ := fun a b => by
    simp only [add_apply, inner_add_left, inner_add_right, hTs, hLs]
  have horth := orthogonal_range_eq_of_index_eq_zero hj hS (hSi.trans hi) hsym
  have : CompleteSpace (T + L).range := hS.isClosed_range.completeSpace_coe
  obtain ⟨y, ⟨a, rfl⟩, z, hz, hk⟩ := Submodule.mem_sup.1
    (((T + L).range : Submodule ℝ Y).sup_orthogonal_of_hasOrthogonalProjection ▸
      Submodule.mem_top (x := k))
  rw [horth] at hz
  obtain ⟨n, hn, rfl⟩ := hz
  have hn0 : (T + L) n = 0 := hn
  have hjn : j n = 0 := by
    have h1 := hweak n
    rw [show T n + L n = (T + L) n from rfl, hn0, inner_zero_right, ← hk, inner_add_left] at h1
    have h2 : ⟪(T + L) a, j n⟫ = 0 := by rw [hsym, hn0, inner_zero_right]
    rw [show ((T + L).toLinearMap a) = (T + L) a from rfl, h2, zero_add] at h1
    exact inner_self_eq_zero.1 h1.symm
  rw [show ((j : P →ₗ[ℝ] Y) n) = j n from rfl, hjn, add_zero] at hk
  have hmem : v - j a ∈ ((T + L).range : Submodule ℝ Y)ᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun y hy => ?_
    obtain ⟨b, rfl⟩ := hy
    show ⟪v - j a, (T + L) b⟫ = 0
    rw [inner_sub_left, sub_eq_zero, ← hsym, add_apply, hweak, ← hk]
    rfl
  rw [horth] at hmem
  obtain ⟨m, hm, hmv⟩ := hmem
  have hm0 : (T + L) m = 0 := hm
  refine ⟨a + m, ?_, ?_⟩
  · rw [map_add, show j m = v - j a from hmv, add_sub_cancel]
  · rw [show T (a + m) + L (a + m) = (T + L) (a + m) from rfl, map_add, hm0, add_zero]
    exact hk

end LongNeck

end

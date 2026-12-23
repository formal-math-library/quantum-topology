/-
Complex bases of a real vector space with a complex structure.
-/
import Canon.Lemmas.BareCurves.Linear.SplitFrame
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex bases of a space with a complex structure

## Main result

* `BareCurves.exists_isInvertible_coordMap`: a vector belongs to a complex basis whose other vectors
  lie in a given subspace that spans the space over the complex numbers.
-/

open Function Module

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {J : E →L[ℝ] E}
  (hJ : ∀ e, J (J e) = -e)
include hJ

/-- The vector depends complex linearly on its coordinates. -/
theorem coordMap_I_smul (f : Fin n → E) (z : Fin n → ℂ) :
    coordMap f (fun k => J (f k)) (Complex.I • z) = J (coordMap f (fun k => J (f k)) z) := by
  simp [coordMap_apply, hJ, add_comm]

/-- One more vector that is complex independent of the vectors `f`. -/
theorem injective_coordMap_vecCons {f : Fin n → E} (hf : Injective (coordMap f fun k => J (f k)))
    {v : E} (hv : v ∉ (coordMap f fun k => J (f k)).range) :
    Injective (coordMap (Matrix.vecCons v f) fun k => J (Matrix.vecCons v f k)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [coordMap_apply, Fin.sum_univ_succ] at hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hz
  set y : Fin n → ℂ := fun k => -z k.succ with hy
  have h1 : (z 0).re • v + (z 0).im • J v = coordMap f (fun k => J (f k)) y := by
    rw [eq_neg_of_add_eq_zero_left hz, coordMap_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hy]
    abel
  have h2 : ((z 0).re ^ 2 + (z 0).im ^ 2) • v =
      coordMap f (fun k => J (f k)) ((z 0).re • y - (z 0).im • Complex.I • y) := by
    rw [map_sub, map_smul, map_smul, coordMap_I_smul hJ, ← h1, map_add, map_smul, map_smul, hJ]
    module
  have h3 : (z 0).re ^ 2 + (z 0).im ^ 2 = 0 := by
    by_contra h3
    refine hv ((Submodule.smul_mem_iff _ h3).1 ?_)
    rw [h2]
    exact LinearMap.mem_range_self _ _
  have h4 : z 0 = 0 := Complex.ext (by simp; nlinarith [sq_nonneg (z 0).im])
    (by simp; nlinarith [sq_nonneg (z 0).re])
  rw [h4] at h1
  have h5 : y = 0 := hf (by rw [← h1]; simp)
  funext k
  refine Fin.cases h4 (fun k => ?_) k
  exact neg_eq_zero.1 (congrFun h5 k)

/-- Vectors outside the complex span of few vectors. -/
theorem exists_notMem_range_coordMap {V : Submodule ℝ E}
    (hV : V ⊔ V.map J.toLinearMap = ⊤) (f : Fin n → E) (hn : 2 * n < finrank ℝ E) :
    ∃ v ∈ V, v ∉ (coordMap f fun k => J (f k)).range := by
  by_contra! h
  have h1 : (coordMap f fun k => J (f k)).range = ⊤ := top_le_iff.1 (hV ▸ sup_le h ?_)
  · have h2 := LinearMap.finrank_range_le (coordMap f fun k => J (f k)).toLinearMap
    have h3 : finrank ℝ (Fin n → ℂ) = 2 * n := by simp [finrank_pi_fintype, mul_comm]
    rw [h3] at h2
    have h4 : finrank ℝ (coordMap f fun k => J (f k)).range = finrank ℝ E := by rw [h1, finrank_top]
    omega
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, rfl⟩ := h v hv
    exact ⟨Complex.I • z, coordMap_I_smul hJ f z⟩

/-- **A vector belongs to a complex basis** whose other vectors lie in a given subspace `V` with
`V + J V` the whole space. -/
theorem exists_isInvertible_coordMap [FiniteDimensional ℝ E] (hE : finrank ℝ E = 6)
    {V : Submodule ℝ E} (hV : V ⊔ V.map J.toLinearMap = ⊤) {t : E} (ht : t ≠ 0) :
    ∃ a ∈ V, ∃ b ∈ V, (coordMap ![a, b, t] fun k => J (![a, b, t] k)).IsInvertible := by
  have h0 : Injective (coordMap ![t] fun k => J (![t] k)) :=
    injective_coordMap_vecCons hJ (f := ![]) (injective_of_subsingleton _) (by
      rintro ⟨z, rfl⟩
      exact ht (by simp [coordMap_apply]))
  obtain ⟨b, hb, hb'⟩ := exists_notMem_range_coordMap hJ hV ![t] (by omega)
  obtain ⟨a, ha, ha'⟩ := exists_notMem_range_coordMap hJ hV ![b, t] (by omega)
  have h1 := injective_coordMap_vecCons hJ (injective_coordMap_vecCons hJ h0 hb') ha'
  have h2 : finrank ℝ (Fin 3 → ℂ) = finrank ℝ E := by simp [finrank_pi_fintype, hE]
  exact ⟨a, ha, b, hb, (LinearEquiv.ofInjectiveOfFinrankEq
    (coordMap ![a, b, t] fun k => J (![a, b, t] k)).toLinearMap h1 h2).toContinuousLinearEquiv, rfl⟩

end BareCurves

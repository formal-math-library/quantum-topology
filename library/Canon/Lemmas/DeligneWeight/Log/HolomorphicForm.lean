/-
Holomorphic forms on a complex manifold in complex charts.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Contraction
import Canon.Lemmas.DeligneWeight.Forms.Chart
import Canon.Lemmas.DeligneWeight.Log.Local

/-!
# Holomorphic forms in complex charts

A smooth form of degree `k` on a complex manifold is holomorphic if it has type `(k, 0)` and its
exterior derivative has type `(k + 1, 0)`.  In a complex chart its values are complex alternating
maps that depend holomorphically on the point.

## Main results

* `FurtherNotions.DeligneWeight.exists_restrictForm_apply_eq`: forms of type `(k, 0)` are complex
  alternating maps.
* `FurtherNotions.DeligneWeight.IsComplexChart.eventually_differentiableAt`: holomorphic forms in
  complex charts.
-/

open Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (complexStructure)

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k : ℕ}

/-- A real alternating map without antiholomorphic factors is complex linear in each vector. -/
theorem map_update_smul_of_mem_antiLT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η : E [⋀^Fin k]→L[ℝ] ℂ} (h : η ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k) (v : Fin k → E) (i : Fin k)
    (c : ℂ) (x : E) : η (Function.update v i (c • x)) = c • η (Function.update v i x) := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have h0 (w : Fin (k + 1) → E) (y : E) : η (Function.update w 0 (Complex.I • y)) =
        Complex.I • η (Function.update w 0 y) := by
      have h1 := DFunLike.congr_fun (mem_antiLT_one.1 h y) fun j => w j.succ
      have h2 (y : E) : Function.update w 0 y = Matrix.vecCons y fun j => w j.succ := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [h2, h2]
      exact h1
    have h1 (y : E) : η (Function.update v i (Complex.I • y)) =
        Complex.I • η (Function.update v i y) := by
      have h2 (y : E) : η (Function.update v i y) = Equiv.Perm.sign (Equiv.swap 0 i) •
          η (Function.update (v ∘ Equiv.swap 0 i) 0 y) := by
        have h3 := η.toAlternatingMap.map_perm (Function.update v i y) (Equiv.swap 0 i)
        rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at h3
        have h4 := congrArg (Equiv.Perm.sign (Equiv.swap 0 i) • ·) h3
        simp only [smul_smul, Int.units_mul_self, one_smul] at h4
        exact h4.symm
      rw [h2, h0, h2 y, smul_comm]
    have h2 : c • x = c.re • x + c.im • Complex.I • x := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [h2, η.map_update_add, η.map_update_smul, η.map_update_smul, h1, ← Complex.coe_smul,
      ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

/-- A real alternating map without antiholomorphic factors is a complex one. -/
theorem exists_restrictForm_eq {η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    (h : η ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k) : ∃ g, restrictForm d k g = η :=
  ⟨{ toFun := η
     map_update_add' := fun v i x y => η.toAlternatingMap.map_update_add' v i x y
     map_update_smul' := fun {inst} v i c x => by
       obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
       exact map_update_smul_of_mem_antiLT h v i c x
     cont := η.cont
     map_eq_zero_of_eq' := η.map_eq_zero_of_eq' }, rfl⟩

/-- The complex alternating map that is given by a real one without antiholomorphic factors depends
linearly on it. -/
theorem exists_restrictForm_apply_eq (d k : ℕ) : ∃ L : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ]
    (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ,
      ∀ η ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k, restrictForm d k (L η) = η := by
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℂ) ℂ) :=
    FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℂ) ℂ →ₗ[ℝ]
        MultilinearMap ℝ (fun _ : Fin k => Fin d → ℂ) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : FiniteDimensional ℝ ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    FiniteDimensional.of_injective (ContinuousAlternatingMap.toContinuousMultilinearMapLI
      (𝕜 := ℝ) (E := Fin d → ℂ) (F := ℂ) (ι := Fin k)).toLinearMap
        ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  have : FiniteDimensional ℂ ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let R : ((Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) →ₗ[ℂ] (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ :=
    { toFun := restrictForm d k
      map_add' := map_add _
      map_smul' := fun _ _ => rfl }
  obtain ⟨L, hL⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun g g' h => by
    ext v
    exact DFunLike.congr_fun h v)
  refine ⟨LinearMap.toContinuousLinearMap L, fun η hη => ?_⟩
  obtain ⟨g, rfl⟩ := exists_restrictForm_eq hη
  exact congrArg (restrictForm d k) (LinearMap.congr_fun hL g)

/-- **Holomorphic forms in complex charts.** -/
theorem IsComplexChart.eventually_differentiableAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] [IsManifold (𝓡 (2 * d)) ∞ M]
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : IsComplexChart e) {x : M} (hx : x ∈ e.source)
    {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ}
    (hη : ∀ᶠ y in 𝓝 x, IsSmoothFormAt (𝓡 (2 * d)) η y)
    (h : ∀ᶠ y in 𝓝 x, (η y : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ) ∈
      holFiltration (complexStructure d) k k)
    (h' : ∀ᶠ y in 𝓝 x, (Manifold.extDeriv (𝓡 (2 * d)) η y :
      EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin (k + 1)]→L[ℝ] ℂ) ∈
        holFiltration (complexStructure d) (k + 1 : ℕ) (k + 1)) :
    ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (inChart e η) z ∧
      inChart e η z ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k := by
  have key {n : ℕ} {θ : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin n]→L[ℝ] ℂ}
      (h : ∀ᶠ y in 𝓝 x, (θ y : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin n]→L[ℝ] ℂ) ∈
        holFiltration (complexStructure d) n n) :
      ∀ᶠ z in 𝓝 (e x), inChart e θ z ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 n := by
    filter_upwards [(e.eventually_nhds' _ hx).2 h, e.open_target.mem_nhds (e.map_source hx)]
      with z hz hzt
    rw [holFiltration, show ((n : ℤ) + 1 - n).toNat = 1 by omega] at hz
    exact compContinuousLinearMap_mem_antiLT (he.mfderiv_symm_smul hzt) hz
  filter_upwards [(key h).eventually_nhds, key h', (e.eventually_nhds' _ hx).2 hη,
    e.open_target.mem_nhds (e.map_source hx)] with z hz hz' hzη hzt
  refine ⟨differentiableAt_of_mem_antiLT_one
    ((he.contDiffAt_inChart hzt hzη).differentiableAt (by simp)) hz ?_, hz.self_of_nhds⟩
  rwa [he.extDeriv_inChart hzt hzη]

end FurtherNotions.DeligneWeight

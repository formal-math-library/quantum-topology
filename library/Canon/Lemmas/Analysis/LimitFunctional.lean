/-
Pointwise limits of linear functionals along an ultrafilter.
-/
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Limits of linear functionals

Linear functionals on a subspace that are bounded at each vector have a pointwise limit along every
ultrafilter. It is extended to the whole space.

## Main result

* `exists_linearMap_tendsto`: the limit.
-/

open Filter Topology

/-- **Pointwise limits of linear functionals** along an ultrafilter. -/
theorem exists_linearMap_tendsto {E ι : Type*} [AddCommGroup E] [Module ℝ E] (U : Ultrafilter ι)
    {V : Submodule ℝ E} (F : ι → V →ₗ[ℝ] ℝ) (h : ∀ x, ∃ C, ∀ᶠ i in U, |F i x| ≤ C) :
    ∃ T : E →ₗ[ℝ] ℝ, ∀ x : V, Tendsto (fun i => F i x) U (𝓝 (T x)) := by
  have h1 (x : V) : ∃ c, Tendsto (fun i => F i x) U (𝓝 c) := by
    obtain ⟨C, hC⟩ := h x
    obtain ⟨c, -, hc⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      (U.map fun i => F i x) (le_principal_iff.2 (hC.mono fun i hi => abs_le.1 hi))
    exact ⟨c, hc⟩
  choose T hT using h1
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend (p := V)
    { toFun := T
      map_add' := fun x y => tendsto_nhds_unique (hT (x + y)) <| by
        simpa only [map_add] using (hT x).add (hT y)
      map_smul' := fun c x => tendsto_nhds_unique (hT (c • x)) <| by
        simpa only [map_smul, RingHom.id_apply] using (hT x).const_smul c }
  refine ⟨T', fun x => ?_⟩
  have h2 : T' x = T x := congrArg (fun L => L x) hT'
  exact h2 ▸ hT x

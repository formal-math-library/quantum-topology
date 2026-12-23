/-
The orientation of a complex curve.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# The orientation of a complex curve

The real derivatives of holomorphic changes of coordinates have positive determinant, so the
frame `1, i` orients a complex curve.

## Main results

* `FloerAnalysis.Diag.exists_complexPositive_orientation`: a complex curve is oriented by `1, i`.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

/-- The real derivative of a change of holomorphic coordinates is the complex one. -/
theorem tangentCoordChange_apply_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {x y z : S}
    (h : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).source ∩ (extChartAt 𝓘(ℝ, ℂ) y).source) (v : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) x y z v = tangentCoordChange 𝓘(ℂ) x y z v := by
  have hℝ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) h
  have hℂ := (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ))
    (x := x) (y := y) (z := z) (by simpa using h)).restrictScalars ℝ
  simp only [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at hℝ hℂ
  exact DFunLike.congr_fun (hℝ.unique hℂ) v

/-- A Riemann surface has an orientation for which `1, i` is a positive frame at every point. -/
theorem exists_complexPositive_orientation (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) S, ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation := by
  refine ⟨⟨fun _ => (Complex.basisOneI.reindex
    (finCongr Complex.finrank_real_complex.symm)).orientation, fun x₀ => ?_⟩, fun _ => rfl⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) x₀] with x hx
  have hx' := mem_extChartAt_source (I := 𝓘(ℂ)) x
  let L : ℂ ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofLinearMap (tangentCoordChange 𝓘(ℂ) x x₀ x).toLinearMap
      (tangentCoordChange 𝓘(ℂ) x₀ x x).toLinearMap
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩).trans (tangentCoordChange_self hx))
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx', hx⟩, hx'⟩).trans (tangentCoordChange_self hx'))
  refine ⟨L.restrictScalars ℝ, fun v =>
    (tangentCoordChange_apply_eq ⟨mem_extChartAt_source x, by simpa using hx⟩ v).symm, ?_⟩
  set b := Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)
  refine (Module.Basis.orientation_map b (L.restrictScalars ℝ)).symm.trans ?_
  refine (b.orientation_eq_iff_det_pos _).2 ?_ |>.symm
  rw [Module.Basis.coe_map, ← LinearEquiv.coe_coe, Module.Basis.det_comp, Module.Basis.det_self,
    mul_one]
  show 0 < LinearMap.det (L.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (LinearEquiv.isUnit_det' L).ne_zero

end FloerAnalysis.Diag

end

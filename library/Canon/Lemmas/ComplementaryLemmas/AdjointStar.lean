/-
The Hodge star of a form with values in the adjoint bundle.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.StarSmooth

/-!
# The Hodge star and the adjoint bundle

The Hodge star acts on the differential forms with values in the adjoint bundle of a matrix bundle.

## Main result

* `ComplementaryLemmas.Donaldson.hodgeStar_mem_adjointForms`.
-/

open Gauge Module Set
open scoped Manifold ContDiff Bundle

noncomputable section

namespace ComplementaryLemmas.Donaldson

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M) {k : ℕ}

/-- The star at a point only depends on the form there. -/
theorem hodgeStar_congr_point (l : ℕ) {η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] V}
    {x : M} (h : η x = ζ x) : Manifold.hodgeStar g o l η x = Manifold.hodgeStar g o l ζ x := by
  simp only [Manifold.hodgeStar, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, h]

/-- The values of the star lie in every subspace that contains the values of the form. -/
theorem hodgeStar_apply_mem (S : Submodule ℝ V) (l : ℕ)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] V} {x : M} (h : ∀ v, η x v ∈ S)
    (v : Fin l → TangentSpace (𝓡 n) x) : Manifold.hodgeStar g o l η x v ∈ S := by
  simp only [Manifold.hodgeStar, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply]
    exact S.smul_mem _ (S.sum_mem fun f _ => S.smul_mem _ (h _))
  · exact S.zero_mem

variable [NeZero n] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : MatrixBundle (𝓡 n) M G}

/-- **The star acts on the forms with values in the adjoint bundle.** -/
theorem hodgeStar_mem_adjointForms
    {a : P.ι → (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝔸} (ha : a ∈ P.adjointForms k)
    (l : ℕ) : (fun i => Manifold.hodgeStar g o l (a i)) ∈ P.adjointForms l := by
  refine ⟨fun i x₀ z hz => ?_, fun i x v => hodgeStar_apply_mem g o _ l (ha.2.1 i x) v,
    fun i x hx => ?_, fun i j x hx v => ?_⟩
  · have hn : P.chartDomain i x₀ ∈ nhds z := by
      refine Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds hz.1) ?_
      exact (continuousOn_extChartAt_symm x₀).continuousAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz.1)
        |>.preimage_mem_nhds ((P.isOpen_baseSet i).mem_nhds hz.2)
    exact ((Manifold.contDiffWithinAt_formInChartB_hodgeStar x₀ hz.1
      ((ha.1 i x₀ z hz).contDiffAt hn).contDiffWithinAt l).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz.1)).contDiffWithinAt
  · refine (hodgeStar_congr_point g o l (ζ := 0) (ha.2.2.1 i x hx)).trans ?_
    rw [map_zero, Pi.zero_apply]
  · let L : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 (P.transition j i x) ∘L
      (ContinuousLinearMap.mul ℝ 𝔸).flip (P.transition i j x)
    have h : a j x = L.compContinuousAlternatingMap (a i x) := by
      ext w
      exact (ha.2.2.2 i j x hx w).trans (mul_assoc _ _ _)
    have h1 := (hodgeStar_congr_point g o l
      (ζ := fun y => L.compContinuousAlternatingMap (a i y)) h).trans
        (Manifold.hodgeStar_comp_apply L (a i) l x)
    exact (congrArg (fun b => b v) h1).trans (mul_assoc _ _ _).symm

end ComplementaryLemmas.Donaldson

end

/-
Integrals over finite manifolds of dimension zero.
-/
import Canon.Manifold.Integral
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Integrals over manifolds of dimension zero

The integral of a form of degree zero over a finite manifold of dimension zero is the sum of its
values with the signs of the orientation.
-/

open scoped Manifold ContDiff
open Module MeasureTheory

noncomputable section

namespace Manifold

/-- The integral over a finite manifold of dimension zero is the signed sum of the values. -/
theorem integral_eq_sum_of_dim_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [Fintype M] (o : Orientation (𝓡 0) M)
    (α : (x : M) → TangentSpace (𝓡 0) x [⋀^Fin 0]→L[ℝ] ℝ) :
    integral (𝓡 0) o α = ∑ x, frameSign (o.toFun x) (chartFrame (𝓡 0) x x) * α x ![] := by
  have h0 : 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0)) := finrank_euclideanSpace_fin.symm
  rw [integral, dif_pos h0, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hu : (extChartAt (𝓡 0) c).target = Set.univ :=
    Set.eq_univ_of_forall fun y =>
      Subsingleton.elim (extChartAt (𝓡 0) c c) y ▸ mem_extChartAt_target c
  have hμ : (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).addHaar Set.univ = 1 := by
    have he : parallelepiped (finBasis ℝ (EuclideanSpace ℝ (Fin 0))) = Set.univ :=
      Set.eq_univ_of_forall fun y => by
        rw [Subsingleton.elim y 0]
        exact ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp⟩
    rw [← he]; exact (finBasis ℝ _).addHaar_self
  have hρ : (chartPartition (𝓡 0) M).1 c c = 1 := by
    have hsum := (chartPartition (𝓡 0) M).1.sum_eq_one (Set.mem_univ c)
    rw [finsum_eq_single _ c] at hsum
    · exact hsum
    intro x hx
    by_contra hne
    have hs : c ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) x).source :=
      (chartPartition (𝓡 0) M).2 x (subset_tsupport _ hne)
    exact hx ((chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn (mem_chart_source _ x) hs
      (Subsingleton.elim _ _))
  have hc : ∀ y, (extChartAt (𝓡 0) c).symm y = c := fun y => by
    rw [Subsingleton.elim y (extChartAt (𝓡 0) c c)]
    exact (extChartAt (𝓡 0) c).left_inv (mem_extChartAt_source c)
  rw [hu, Measure.restrict_univ, integral_unique, Measure.real, hμ, ENNReal.toReal_one,
    one_smul]
  generalize hz : (extChartAt (𝓡 0) c).symm _ = z
  obtain rfl : z = c := hz.symm.trans (hc _)
  rw [hρ, one_mul, smul_eq_mul]
  congr 2
  exact funext fun i => i.elim0

end Manifold

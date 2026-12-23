import Canon.Geometry.Hyperbolic.CirclePacking
import Mathlib.Topology.Instances.Int
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

namespace CirclePackingWidening.NerveOffPlane

open CirclePacking

/-- The circles of radius `1` about `0` and about `2` in `ℤ`, tangent at `1`. -/
def intPair : CirclePacking ℤ (Fin 2) where
  center := ![0, 2]
  radius _ := 1
  radius_pos _ := one_pos
  exterior_nonempty i := ⟨5, by
    fin_cases i <;>
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Int.dist_eq] <;> norm_num⟩
  pairwise_disjoint i j hij := by
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx hy
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h1 : |(x : ℝ) - ((0 : ℤ) : ℝ)| < 1 := hx
      have h2 : |(x : ℝ) - ((2 : ℤ) : ℝ)| < 1 := hy
      push_cast at h1 h2
      rw [abs_lt] at h1 h2
      linarith [h1.2, h2.1]
    · have h1 : |(x : ℝ) - ((2 : ℤ) : ℝ)| < 1 := hx
      have h2 : |(x : ℝ) - ((0 : ℤ) : ℝ)| < 1 := hy
      push_cast at h1 h2
      rw [abs_lt] at h1 h2
      linarith [h1.1, h2.2]
    · exact hij rfl

/-- The nerve of the packing `intPair` of `ℤ` has the edge joining its two circles (they meet at
the point `1`). -/
theorem intPair_nerve_adj : intPair.nerve.Adj 0 1 := by
  rw [nerve, SimpleGraph.fromRel_adj]
  refine ⟨by decide, Or.inl ⟨1, ?_, ?_⟩⟩
  · show dist (1 : ℤ) 0 = 1
    rw [Int.dist_eq]
    norm_num
  · show dist (1 : ℤ) 2 = 1
    rw [Int.dist_eq]
    norm_num

/-- The source's standing assumption fails on `ℤ`: it is homeomorphic neither to the plane `ℂ`
nor to the unit sphere of Euclidean `3`-space (both are connected; `ℤ` is discrete with two
points at least, so it is not). -/
theorem int_not_plane_or_sphere :
    IsEmpty (ℤ ≃ₜ ℂ) ∧ IsEmpty (ℤ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hZ : ¬ ConnectedSpace ℤ := fun _ => by
    have : Subsingleton ℤ := PreconnectedSpace.trivial_of_discrete
    exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
  refine ⟨⟨fun e => hZ (e.symm.surjective.connectedSpace e.symm.continuous)⟩, ⟨fun e => ?_⟩⟩
  have hS : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace hS
  exact hZ (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The intervals of radius `1` about `0` and about `2` on the line `ℝ`, tangent at `1`. -/
def linePair : CirclePacking ℝ (Fin 2) where
  center := ![0, 2]
  radius _ := 1
  radius_pos _ := one_pos
  exterior_nonempty i := ⟨5, by
    fin_cases i <;>
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq] <;> norm_num⟩
  pairwise_disjoint i j hij := by
    show Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx hy
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h1 : |x - 0| < 1 := hx
      have h2 : |x - 2| < 1 := hy
      rw [abs_lt] at h1 h2
      linarith [h1.2, h2.1]
    · have h1 : |x - 2| < 1 := hx
      have h2 : |x - 0| < 1 := hy
      rw [abs_lt] at h1 h2
      linarith [h1.1, h2.2]
    · exact hij rfl

/-- The nerve of the packing `linePair` of `ℝ` has the edge joining its two intervals. -/
theorem linePair_nerve_adj : linePair.nerve.Adj 0 1 := by
  rw [nerve, SimpleGraph.fromRel_adj]
  refine ⟨by decide, Or.inl ⟨1, ?_, ?_⟩⟩
  · show dist (1 : ℝ) 0 = 1
    rw [Real.dist_eq]
    norm_num
  · show dist (1 : ℝ) 2 = 1
    rw [Real.dist_eq]
    norm_num

/-- The realised nerve of the packing `linePair` of the line contains the point of tangency `1`,
the midpoint of the segment between the centres `0` and `2`. -/
theorem one_mem_linePair_nerveRealization : (1 : ℝ) ∈ linePair.nerveRealization := by
  simp only [nerveRealization, Set.mem_union, Set.mem_iUnion]
  refine Or.inr ⟨0, 1, linePair_nerve_adj, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1
  norm_num

/-- The source's standing assumption for the realisation fails on the line: `ℝ` is a real normed
space of dimension `1`, not the plane. -/
theorem line_not_plane : Module.finrank ℝ ℝ ≠ 2 := by
  rw [Module.finrank_self]
  norm_num

end CirclePackingWidening.NerveOffPlane

import Canon.Geometry.Hyperbolic.CirclePacking
import Mathlib.Topology.Instances.Int
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

namespace CirclePackingWidening.OnIntegers

open CirclePacking

/-- The circles of radius `1` about `0` and about `2` in `ℤ`: their open discs are `{0}` and
`{2}`, and they meet at `1`. -/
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

/-- The packing `intPair` on `ℤ` has centres `0`, `2`, first radius `1`, and its two ⸤circles⸥
meet at the point `1`: they are tangent. -/
theorem intPair_tangent :
    intPair.center 0 = 0 ∧ intPair.center 1 = 2 ∧ intPair.radius 0 = 1 ∧
      (1 : ℤ) ∈ Metric.sphere (intPair.center 0) (intPair.radius 0) ∩
        Metric.sphere (intPair.center 1) (intPair.radius 1) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · show dist (1 : ℤ) 0 = 1
    rw [Int.dist_eq]
    norm_num
  · show dist (1 : ℤ) 2 = 1
    rw [Int.dist_eq]
    norm_num

/-- The ⸤circle⸥ of radius `1` about `0` in `ℤ` is the two-point set `{-1, 1}`: not a circle. -/
theorem intPair_sphere_zero : Metric.sphere (intPair.center 0) (intPair.radius 0) = {-1, 1} := by
  ext x
  simp only [intPair, Matrix.cons_val_zero, Metric.mem_sphere, Int.dist_eq, Int.cast_zero,
    sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
    · right; exact_mod_cast h
    · left; exact_mod_cast h
  · rintro (rfl | rfl) <;> simp

/-- The integers are not connected. -/
theorem not_connectedSpace_int : ¬ ConnectedSpace ℤ := by
  intro h
  have : Subsingleton ℤ := PreconnectedSpace.trivial_of_discrete
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- The source's standing assumption fails on `ℤ`: it is homeomorphic neither to the plane `ℂ`
nor to the unit sphere of Euclidean `3`-space (both are connected, `ℤ` is not). -/
theorem int_not_plane_or_sphere :
    IsEmpty (ℤ ≃ₜ ℂ) ∧ IsEmpty (ℤ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨⟨fun e => not_connectedSpace_int
    (e.symm.surjective.connectedSpace e.symm.continuous)⟩, ⟨fun e => ?_⟩⟩
  have hS : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace hS
  exact not_connectedSpace_int (e.symm.surjective.connectedSpace e.symm.continuous)

end CirclePackingWidening.OnIntegers

/-
The centres of the punctures of the periodic punctured space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The half-integral lattice

The punctured torus is read periodically in Euclidean space, with punctures at the points all of
whose coordinates are half an odd integer.

## Main definitions

* `PuncturedTorus.intVec k`: the integer vector `k`.
* `PuncturedTorus.centre x`: the puncture in the unit cell of `x`.
* `PuncturedTorus.puncDist x`: the distance of `x` from it.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace PuncturedTorus

variable {n : ℕ}

/-- The vector with the given integers as coordinates. -/
def intVec (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (k i : ℝ)

@[simp] theorem intVec_apply (k : Fin n → ℤ) (i : Fin n) : intVec k i = k i := rfl

/-- The puncture in the unit cell of `x`. -/
def centre (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => (⌊x i⌋ : ℝ) + 1 / 2

@[simp] theorem centre_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    centre x i = (⌊x i⌋ : ℝ) + 1 / 2 := rfl

/-- The distance of `x` from the puncture in its unit cell. -/
def puncDist (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - centre x‖

theorem puncDist_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ puncDist x :=
  norm_nonneg _

theorem centre_add_intVec (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    centre (x + intVec k) = centre x + intVec k := by
  ext i
  simp [add_right_comm]

theorem puncDist_add_intVec (x : EuclideanSpace ℝ (Fin n)) (k : Fin n → ℤ) :
    puncDist (x + intVec k) = puncDist x := by
  simp only [puncDist, centre_add_intVec]
  congr 1
  abel

theorem puncDist_sq (x : EuclideanSpace ℝ (Fin n)) :
    puncDist x ^ 2 = ∑ i, (Int.fract (x i) - 1 / 2) ^ 2 := by
  rw [puncDist, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, centre_apply, ← Int.self_sub_floor, sub_sub]

theorem continuous_puncDist : Continuous (puncDist (n := n)) := by
  have h : (puncDist (n := n)) = fun x => Real.sqrt (∑ i, (Int.fract (x i) - 1 / 2) ^ 2) :=
    funext fun x => by rw [← puncDist_sq, Real.sqrt_sq (puncDist_nonneg x)]
  have hg : Continuous fun s : ℝ => (Int.fract s - 1 / 2) ^ 2 :=
    ContinuousOn.comp_fract'' (f := fun s : ℝ => (s - 1 / 2) ^ 2) (by fun_prop) (by norm_num)
  rw [h]
  exact Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ =>
    hg.comp (EuclideanSpace.proj i).continuous

/-- A point at distance less than one half from a puncture has this puncture in its cell. -/
theorem centre_eq {x c : EuclideanSpace ℝ (Fin n)} {k : Fin n → ℤ}
    (hc : ∀ i, c i = (k i : ℝ) + 1 / 2) (hx : ‖x - c‖ < 1 / 2) : centre x = c := by
  ext i
  have h : |x i - c i| < 1 / 2 := by
    have := PiLp.norm_apply_le (x - c) i
    simp only [Real.norm_eq_abs, PiLp.sub_apply] at this
    exact this.trans_lt hx
  rw [abs_lt, hc i] at h
  rw [centre_apply, hc i, Int.floor_eq_iff.2 (⟨by linarith, by linarith⟩ : (k i : ℝ) ≤ x i ∧ _)]

/-- Inside the balls of radius one half the puncture is locally constant. -/
theorem eventually_centre_eq {x : EuclideanSpace ℝ (Fin n)} (hx : puncDist x < 1 / 2) :
    ∀ᶠ y in 𝓝 x, centre y = centre x := by
  have hc : Continuous fun y => ‖y - centre x‖ := by fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hx] with y hy
  exact centre_eq (k := fun i => ⌊x i⌋) (fun i => rfl) hy

/-- Every point is an integral translate of a point of the unit cube. -/
theorem exists_sub_intVec_mem (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y : EuclideanSpace ℝ (Fin n), ∃ k : Fin n → ℤ,
      (∀ i, y i ∈ Icc (0 : ℝ) 1) ∧ x = y + intVec k :=
  ⟨x - intVec (fun i => ⌊x i⌋), fun i => ⌊x i⌋, fun i => by
    simp only [PiLp.sub_apply, intVec_apply, Int.self_sub_floor, mem_Icc]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩,
    (sub_add_cancel _ _).symm⟩

/-- The unit cube is compact. -/
theorem isCompact_unitCube :
    IsCompact {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Icc (0 : ℝ) 1} := by
  have h : {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Icc (0 : ℝ) 1} =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' univ.pi fun _ => Icc (0 : ℝ) 1 := by
    ext y
    exact ⟨fun h => ⟨_, fun i _ => h i, (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply y⟩,
      by rintro ⟨z, hz, rfl⟩ i; exact hz i trivial⟩
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

end PuncturedTorus

end

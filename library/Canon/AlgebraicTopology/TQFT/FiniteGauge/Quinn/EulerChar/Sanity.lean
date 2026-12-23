import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn.EulerChar
import Canon.Models.EulerCharContractible
import Canon.Models.EulerCharUnion
import Canon.Models.TwicePuncturedEulerChar
import Canon.Models.TwicePuncturedVanishing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Equiv

/-!
# Tests for the Euler characteristic and the relative Euler characteristic

The Euler characteristic is `1` for a contractible space, the number of points for a finite
discrete space, `0` for the circle and `-1` for the plane without two points; it is invariant
under homotopy equivalences and additive on the disjoint union of two circles. For the discrete
space of the natural numbers, whose homology in degree `0` has infinite dimension, it is `0`.
When the homology vanishes from some degree on, it is the finite alternating sum of the Betti
numbers, `b₀ - b₁ + b₂` when the homology vanishes from degree `3` on.

With an empty source the relative Euler characteristic is the Euler characteristic, as for a
closed surface; relative to the whole space it is `0`; it is invariant under homeomorphisms of
pairs; for a contractible space relative to a contractible subspace it is `0`; for finite
discrete spaces it is the difference of the numbers of points.

Examples: the disc with empty source, `1`; the square relative to one edge, `0`; the cylinder
over the circle relative to its incoming circle, the identity bordism, `0`; the plane without
two points, the interior of a pair of pants, with empty source, `-1`; the interval relative to
its two endpoints, `-1`; the circle with empty source, `0`; two points relative to one of them,
`1`.
-/

namespace AlgebraicTopology.RelativeEulerCharSanity

open EulerCharModels

/-- The unit interval is contractible. -/
theorem contractibleSpace_unitInterval : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩

/-- The slice `{p | p.2 = b}` of a product is homeomorphic to the first factor. -/
def sliceHomeomorph (A : Type) {B : Type} [TopologicalSpace A] [TopologicalSpace B] (b : B) :
    {p : A × B | p.2 = b} ≃ₜ A where
  toFun p := p.1.1
  invFun a := ⟨(a, b), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

section EulerChar

variable {X : Type} [TopologicalSpace X]

/-- Example. A contractible space has Euler characteristic `1`. -/
theorem eulerChar_contractible [ContractibleSpace X] : eulerChar X = 1 :=
  eulerChar_of_contractible X

/-- Example. The Euler characteristic of a finite discrete space is its number of points. -/
theorem eulerChar_fintype [TotallyDisconnectedSpace X] [Fintype X] :
    eulerChar X = Fintype.card X :=
  eulerChar_eq_card X

/-- Example. The space of two points has Euler characteristic `2`. -/
theorem eulerChar_bool : eulerChar Bool = 2 := by
  rw [eulerChar_eq_card]
  rfl

/-- Example. The empty space has Euler characteristic `0`. -/
theorem eulerChar_empty : eulerChar Empty = 0 :=
  eulerChar_of_isEmpty Empty

/-- Example. The circle has Euler characteristic `0`. -/
theorem eulerChar_circle_eq : eulerChar Circle = 0 :=
  eulerChar_circle

/-- Example. The plane without two points has Euler characteristic `-1`. -/
theorem eulerChar_twicePunctured_eq_neg_one : eulerChar {z : ℂ // z ≠ -1 ∧ z ≠ 1} = -1 :=
  eulerChar_twicePunctured

/-- Property. Homotopy equivalent spaces have the same Euler characteristic. -/
theorem eulerChar_eq_of_homotopyEquiv {Y : Type} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : eulerChar X = eulerChar Y :=
  eulerChar_congr_of_homotopyEquiv e

/-- Example. The disjoint union of two circles has Euler characteristic `0 + 0`, and the
disjoint union of a circle and two points has Euler characteristic `0 + 2`. -/
theorem eulerChar_sum_circle :
    eulerChar (Circle ⊕ Circle) = 0 ∧ eulerChar (Circle ⊕ Bool) = 2 := by
  constructor
  · rw [eulerChar_sum hasFiniteHomology_circle hasFiniteHomology_circle, eulerChar_circle,
      add_zero]
  · rw [eulerChar_sum hasFiniteHomology_circle ((hasFiniteHomology_of_fintype Bool).mono
      (by norm_num)), eulerChar_circle, zero_add, eulerChar_bool]

/-- Example. The discrete space of the natural numbers, whose homology in degree `0` has
infinite dimension, has Euler characteristic `0`, by the convention for infinite dimensions. -/
theorem eulerChar_nat : eulerChar ℕ = 0 := by
  classical
  rw [eulerChar_eq_sum ℕ {0} fun k hk => finrank_HQ_eq_zero ℕ
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℚ) k QQ
      (TopCat.of ℕ) (Finset.notMem_singleton.1 hk)), Finset.sum_singleton]
  have e := (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ) QQ
    (TopCat.of ℕ) ≪≫ ModuleCat.coprodIsoDirectSum (fun _ : ℕ => QQ)).toLinearEquiv
  rw [LinearEquiv.finrank_eq e, Module.finrank, rank_directSum]
  simp

/-- **The alternating sum of the Betti numbers.** When the rational homology of `X` has
dimension `0` in every degree `k ≥ n`, the Euler characteristic of `X` is the finite alternating
sum `∑_{k < n} (-1)^k dim H_k(X; ℚ)`. -/
theorem eulerChar_eq_sum_range (n : ℕ) (h : ∀ k, n ≤ k → Module.finrank ℚ (HQ k X) = 0) :
    eulerChar X = ∑ k ∈ Finset.range n, (-1) ^ k * (Module.finrank ℚ (HQ k X) : ℤ) :=
  eulerChar_eq_sum X (Finset.range n) fun k hk => h k (by simpa using hk)

/-- When the rational homology of `X` has dimension `0` from degree `3` on, as for a surface,
the Euler characteristic is `b₀ - b₁ + b₂`: the second Betti number counts, and with the sign
`+`. -/
theorem eulerChar_eq_sub_add (h : ∀ k, 3 ≤ k → Module.finrank ℚ (HQ k X) = 0) :
    eulerChar X = Module.finrank ℚ (HQ 0 X) - Module.finrank ℚ (HQ 1 X) +
      Module.finrank ℚ (HQ 2 X) := by
  rw [eulerChar_eq_sum_range 3 h, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

end EulerChar

section General

variable {X : Type} [TopologicalSpace X]

/-- Property. With an empty source the relative Euler characteristic is the Euler
characteristic of the space, as for a closed surface. -/
theorem relativeEulerChar_empty : relativeEulerChar (∅ : Set X) = eulerChar X := by
  rw [relativeEulerChar, eulerChar_of_isEmpty ↥(∅ : Set X), sub_zero]

/-- Property. The relative Euler characteristic of a space relative to itself is `0`. -/
theorem relativeEulerChar_univ : relativeEulerChar (Set.univ : Set X) = 0 := by
  rw [relativeEulerChar, eulerChar_congr_of_homeomorph (Homeomorph.Set.univ X), sub_self]

/-- Property. A homeomorphism of pairs preserves the relative Euler characteristic. -/
theorem relativeEulerChar_image {X' : Type} [TopologicalSpace X'] (e : X ≃ₜ X') (Y : Set X) :
    relativeEulerChar (e '' Y) = relativeEulerChar Y := by
  rw [relativeEulerChar, relativeEulerChar, eulerChar_congr_of_homeomorph e,
    eulerChar_congr_of_homeomorph (e.image Y)]

/-- Property. The relative Euler characteristic of a contractible space relative to a
contractible subspace is `0`. -/
theorem relativeEulerChar_of_contractible [ContractibleSpace X] (Y : Set X)
    [ContractibleSpace Y] : relativeEulerChar Y = 0 := by
  rw [relativeEulerChar, eulerChar_of_contractible, eulerChar_of_contractible, sub_self]

/-- Property. For a finite discrete space and a subset of it, the relative Euler
characteristic is the number of points of the space minus the number of points of the
subset. -/
theorem relativeEulerChar_of_fintype [TotallyDisconnectedSpace X] [Fintype X] (Y : Set X)
    [Fintype Y] : relativeEulerChar Y = (Fintype.card X : ℤ) - Fintype.card Y := by
  rw [relativeEulerChar, eulerChar_eq_card, eulerChar_eq_card]

end General

/-- Example. The closed unit disc, a bordism from the empty curve to the circle, has relative
Euler characteristic `1`. -/
theorem relativeEulerChar_disc :
    relativeEulerChar (∅ : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) = 1 := by
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rw [relativeEulerChar_empty, eulerChar_of_contractible]

/-- Example. The unit square relative to its edge `[0, 1] × {0}` has relative Euler
characteristic `0`. -/
theorem relativeEulerChar_square :
    relativeEulerChar {p : unitInterval × unitInterval | p.2 = 0} = 0 := by
  have := contractibleSpace_unitInterval
  have : ContractibleSpace {p : unitInterval × unitInterval | p.2 = 0} :=
    (sliceHomeomorph unitInterval (0 : unitInterval)).contractibleSpace
  exact relativeEulerChar_of_contractible _

/-- Example. The cylinder over the circle relative to its incoming circle `S¹ × {0}`, the
identity bordism of the circle, has relative Euler characteristic `0`. -/
theorem relativeEulerChar_cylinder :
    relativeEulerChar {p : Circle × unitInterval | p.2 = 0} = 0 := by
  have := contractibleSpace_unitInterval
  have e : ContinuousMap.HomotopyEquiv (Circle × unitInterval) Circle :=
    ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      (ContractibleSpace.hequiv unitInterval Unit).some).trans
        (Homeomorph.prodPUnit Circle).toHomotopyEquiv
  rw [relativeEulerChar, eulerChar_congr_of_homotopyEquiv e,
    eulerChar_congr_of_homeomorph (sliceHomeomorph Circle (0 : unitInterval)), sub_self]

/-- Example. The circle with empty source has relative Euler characteristic `0`. -/
theorem relativeEulerChar_circle : relativeEulerChar (∅ : Set Circle) = 0 := by
  rw [relativeEulerChar_empty, eulerChar_circle]

/-- Example. The plane without two points, the interior of a pair of pants, with empty source
has relative Euler characteristic `-1`. -/
theorem relativeEulerChar_twicePunctured :
    relativeEulerChar (∅ : Set {z : ℂ // z ≠ -1 ∧ z ≠ 1}) = -1 := by
  rw [relativeEulerChar_empty]
  exact eulerChar_twicePunctured

/-- Example. The unit interval relative to its two endpoints has relative Euler characteristic
`-1`. -/
theorem relativeEulerChar_interval : relativeEulerChar ({0, 1} : Set unitInterval) = -1 :=
  relativeEulerChar_endpoints

/-- Example. The space of two points relative to one of them has relative Euler characteristic
`1`. -/
theorem relativeEulerChar_bool : relativeEulerChar ({true} : Set Bool) = 1 := by
  rw [relativeEulerChar_of_fintype]
  simp

end AlgebraicTopology.RelativeEulerCharSanity

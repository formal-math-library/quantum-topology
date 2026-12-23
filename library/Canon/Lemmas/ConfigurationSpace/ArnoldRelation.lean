/-
The three-term relation between the classes of three non-vanishing functions.
-/
import Canon.Lemmas.ConfigurationSpace.AvoidSections

/-!
# The three-term relation

In the cohomology ring, classes of degree one anticommute and the classes of directions of
functions square to zero.  For functions `a`, `b` without zeros whose difference has no zero
either, the classes of `a`, `b` and `b - a` satisfy the cyclic three-term relation: after
dividing by `a` it is the vanishing of the second cohomology of the plane without `0` and `1`.

## Main results

* `AlgebraicTopology.directionClass_three_term`: the relation.
-/

universe w

open CategoryTheory Simplicial Opposite DirectSum

noncomputable section

namespace AlgebraicTopology

variable (R : Type w) [CommRing R]

/-- A class of degree one as an element of the cohomology ring. -/
abbrev ofDegreeOne {Y : Type} [TopologicalSpace Y] (a : singularCohomologyB R Y R 1) :
    ⨁ n, singularCohomologyB R Y R n :=
  DirectSum.of (fun k => singularCohomologyB R Y R k) 1 a

variable {Y : Type} [TopologicalSpace Y]

/-- Classes of degree one anticommute. -/
theorem ofDegreeOne_mul_comm (a b : singularCohomologyB R Y R 1) :
    ofDegreeOne R a * ofDegreeOne R b = -(ofDegreeOne R b * ofDegreeOne R a) := by
  have hf : (LinearMap.mul R R).flip = LinearMap.mul R R :=
    LinearMap.ext fun x => LinearMap.ext fun y => mul_comm _ _
  have key := gradedMonoid_mk_cupProductB_comm (LinearMap.mul R R) a b
  rw [hf, one_mul, pow_one, neg_one_zsmul] at key
  refine (DirectSum.of_mul_of _ _).trans ((DirectSum.of_eq_of_gradedMonoid_eq key).trans ?_)
  rw [map_neg]
  exact congrArg Neg.neg (DirectSum.of_mul_of _ _).symm

/-- The class of a direction squares to zero in the ring. -/
theorem ofDegreeOne_directionClass_mul_self (h : C(Y, ℂ)) (hne : ∀ y, h y ≠ 0) :
    ofDegreeOne R (directionClass R h hne) * ofDegreeOne R (directionClass R h hne) = 0 := by
  refine (DirectSum.of_mul_of _ _).trans ?_
  exact (congrArg _ (cupProductB_directionClass_self R h hne)).trans (map_zero _)

/-- The sections `0` and `1` over a point. -/
def zeroOneSections : Fin 2 → C(PUnit, ℂ) := fun j => ContinuousMap.const PUnit (j : ℂ)

/-- The sections `0` and `1` are disjoint. -/
theorem zeroOneSections_ne :
    ∀ i j, i ≠ j → ∀ x, zeroOneSections i x ≠ zeroOneSections j x := by
  intro i j hij _ h
  exact hij (Fin.val_injective (Nat.cast_injective h))

/-- The plane without `0` and `1` has no cohomology in degree two. -/
theorem subsingleton_avoid_zero_one :
    Subsingleton (singularCohomologyB R (AvoidSections zeroOneSections) R (1 + 1)) := by
  have := subsingleton_singularCohomology_of_subsingleton R PUnit R (n := 1 + 1) (by decide)
  have := subsingleton_singularCohomology_of_subsingleton R PUnit R one_ne_zero
  exact (AvoidSections.bijective_avoidSum R zeroOneSections zeroOneSections_ne 1).2.subsingleton

/-- If `t` avoids `0` and `1`, the classes of `t` and of `t - 1` have product zero. -/
theorem cupProductB_directionClass_sub_one (t : C(Y, ℂ)) (h0 : ∀ y, t y ≠ 0)
    (h1 : ∀ y, t y - 1 ≠ 0) :
    cupProductB (LinearMap.mul R R) (directionClass R t h0)
      (directionClass R (t - 1) h1) = 0 := by
  let g : C(Y, AvoidSections zeroOneSections) :=
    ⟨fun y => ⟨(PUnit.unit, t y), fun j => by
      fin_cases j
      · simpa [zeroOneSections] using h0 y
      · simpa [zeroOneSections, sub_eq_zero] using h1 y⟩, by fun_prop⟩
  have e0 : directionClass R t h0 =
      singularCohomologyB.map R R 1 g (AvoidSections.cls R zeroOneSections 0) := by
    rw [AvoidSections.cls, map_directionClass]
    refine directionClass_congr R fun y => ?_
    show t y = t y - ((0 : ℕ) : ℂ)
    simp
  have e1 : directionClass R (t - 1) h1 =
      singularCohomologyB.map R R 1 g (AvoidSections.cls R zeroOneSections 1) := by
    rw [AvoidSections.cls, map_directionClass]
    refine directionClass_congr R fun y => ?_
    show t y - 1 = t y - ((1 : ℕ) : ℂ)
    simp
  have := subsingleton_avoid_zero_one R
  rw [e0, e1, ← singularCohomologyB.map_cupProductB, Subsingleton.elim (cupProductB
    (LinearMap.mul R R) (AvoidSections.cls R zeroOneSections 0)
    (AvoidSections.cls R zeroOneSections 1)) 0, map_zero]

/-- **The three-term relation** between the classes of `a`, `c = b - a` and `b`. -/
theorem directionClass_three_term {a b c : C(Y, ℂ)} (ha : ∀ y, a y ≠ 0) (hb : ∀ y, b y ≠ 0)
    (hc : ∀ y, c y ≠ 0) (habc : ∀ y, c y = b y - a y) :
    ofDegreeOne R (directionClass R a ha) * ofDegreeOne R (directionClass R c hc) +
        ofDegreeOne R (directionClass R c hc) * ofDegreeOne R (directionClass R b hb) +
        ofDegreeOne R (directionClass R b hb) * ofDegreeOne R (directionClass R a ha) = 0 := by
  let t : C(Y, ℂ) := ⟨fun y => b y / a y, b.continuous.div a.continuous ha⟩
  have ht0 : ∀ y, t y ≠ 0 := fun y => div_ne_zero (hb y) (ha y)
  have ht1 : ∀ y, t y - 1 ≠ 0 := fun y => by
    show b y / a y - 1 ≠ 0
    rw [div_sub_one (ha y), ← habc]
    exact div_ne_zero (hc y) (ha y)
  have eb : directionClass R b hb = directionClass R a ha + directionClass R t ht0 := by
    rw [← directionClass_mul R a t ha ht0]
    exact directionClass_congr R fun y => (mul_div_cancel₀ (b y) (ha y)).symm
  have ec : directionClass R c hc = directionClass R a ha + directionClass R (t - 1) ht1 := by
    rw [← directionClass_mul R a (t - 1) ha ht1]
    refine directionClass_congr R fun y => ?_
    show c y = a y * (b y / a y - 1)
    rw [habc, mul_sub, mul_div_cancel₀ _ (ha y), mul_one]
  have hzero : ofDegreeOne R (directionClass R (t - 1) ht1) *
      ofDegreeOne R (directionClass R t ht0) = 0 := by
    rw [ofDegreeOne_mul_comm, neg_eq_zero]
    refine (DirectSum.of_mul_of _ _).trans ?_
    exact (congrArg _ (cupProductB_directionClass_sub_one R t ht0 ht1)).trans (map_zero _)
  have hsq := ofDegreeOne_directionClass_mul_self R a ha
  have hca := ofDegreeOne_mul_comm R (directionClass R t ht0) (directionClass R a ha)
  have hcb := ofDegreeOne_mul_comm R (directionClass R (t - 1) ht1) (directionClass R a ha)
  rw [eb, ec]
  simp only [ofDegreeOne, map_add, add_mul, mul_add] at hzero hsq hca hcb ⊢
  rw [hzero, hsq, hca, hcb]
  abel

end AlgebraicTopology

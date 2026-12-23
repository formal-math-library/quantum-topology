import Canon.AlgebraicTopology.BettiNumber
import Canon.AlgebraicTopology.HomologySphere
import Canon.Manifold3.LensSpace
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.SingularHomology.HurewiczCyclic
import Canon.Lemmas.SingularHomology.Rank
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Tests for Betti numbers

Values and properties of `AlgebraicTopology.bettiNumber`, a cardinal.

* The Betti number is the rank of the `ℤ`-module `H_n(X; ℤ)`, the supremum of the cardinals of
  its linearly independent families.  Its natural number, given by `Cardinal.toNat`, is the
  `finrank` of `H_n(X; ℤ)`, and also the dimension of `H_n(X; k)` over any field `k` of
  characteristic zero, such as `ℚ` and `ℝ`.
* It may be infinite: `β_0` of the discrete space `ℕ` is `ℵ₀`, and `β_1` of an infinite
  disjoint union of circles is at least `ℵ₀`.
* Torsion does not count: the lens spaces `L(p, q)`, whose first homology group is cyclic of
  order `p`, have `β_1 = 0`.
* From homotopy invariance and the computation of `H_0`: the zeroth Betti number is the cardinal
  of the set of path components, contractible and totally disconnected spaces have no higher
  Betti numbers, and homotopy equivalent spaces have the same Betti numbers.
* From the Hurewicz theorem: the first Betti number is the rank of the abelianised fundamental
  group, so that `β_1` is `1` for the circle, `2` for the torus, `0` for the spheres `S^2` and
  `S^3`, and `1` for `S^1 × S^2` and for the solid torus `S^1 × D^2`.
* From the Mayer-Vietoris sequence: the sphere `S^d`, `d ≥ 1`, has `β_0 = β_d = 1` and no other
  Betti numbers.  In particular `β_3 = 1` for the closed 3-manifold `S^3`, while `β_3 = 0` for
  the closed 3-ball and for the solid torus, which have boundary.
-/

namespace AlgebraicTopology.BettiNumberSanity

universe u v

section Properties

variable (X : Type u) [TopologicalSpace X]

/-- The Betti number is the rank of the `ℤ`-module `H_n(X; ℤ)`, the supremum of the cardinals of
its `ℤ`-linearly independent families. -/
theorem eq_rank (n : ℕ) :
    bettiNumber n X = Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  bettiNumber_eq_rank n X

/-- The Betti number is the rank of the singular homology module `singularHomology ℤ n X`. -/
theorem eq_rank_singularHomology (n : ℕ) :
    bettiNumber n X = Module.rank ℤ (singularHomology ℤ n X) :=
  bettiNumber_eq_rank n X

/-- Every family of `ℤ`-linearly independent classes in `H_n(X; ℤ)` has at most `β_n(X)`
members. -/
theorem mk_le_of_linearIndependent (n : ℕ) {ι : Type u}
    (c : ι → ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (hc : LinearIndependent ℤ c) :
    Cardinal.mk ι ≤ bettiNumber n X := by
  rw [bettiNumber_eq_rank]
  exact hc.cardinal_le_rank

/-- The natural number of the Betti number is the `finrank` of `H_n(X; ℤ)`: the rank when it is
finite, and `0` otherwise. -/
theorem toNat_eq_finrank (n : ℕ) :
    (bettiNumber n X).toNat = Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ)
      n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  toNat_bettiNumber n X

/-- When `H_n(X; ℤ)` is finitely generated, the Betti number is finite, equal to the `finrank`
of `H_n(X; ℤ)`. -/
theorem eq_finrank_of_finite (n : ℕ)
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))] :
    bettiNumber n X = Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  bettiNumber_eq_finrank_of_linearEquiv (LinearEquiv.refl ℤ _)

/-- The natural number of the Betti number is the dimension of the rational homology
`H_n(X; ℚ)`. -/
theorem toNat_eq_finrank_homology_rat (n : ℕ) :
    (bettiNumber n X).toNat = Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)) :=
  (finrank_homology_of_charZero ℚ X n).symm

/-- The natural number of the Betti number is the dimension of the real homology
`H_n(X; ℝ)`. -/
theorem toNat_eq_finrank_homology_real (n : ℕ) :
    (bettiNumber n X).toNat = Module.finrank ℝ
      (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)) :=
  (finrank_homology_of_charZero ℝ X n).symm

/-- `β_0(X)` is the cardinal of the set of path components of `X`. -/
theorem zero_eq_mk : bettiNumber 0 X = Cardinal.mk (ZerothHomotopy X) :=
  bettiNumber_zero_eq_mk_zerothHomotopy X

/-- A path connected space has `β_0 = 1`. -/
theorem zero_of_pathConnected [PathConnectedSpace X] : bettiNumber 0 X = 1 :=
  bettiNumber_zero_of_pathConnectedSpace X

/-- Homotopy equivalent spaces have the same Betti numbers. -/
theorem eq_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) : bettiNumber n X = bettiNumber n Y :=
  bettiNumber_eq_of_homotopyEquiv n e

/-- Homeomorphic spaces have the same Betti numbers. -/
theorem eq_of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : X ≃ₜ Y) : bettiNumber n X = bettiNumber n Y :=
  eq_of_homotopyEquiv n e.toHomotopyEquiv

/-- A contractible space has no Betti numbers in positive degrees. -/
theorem succ_of_contractible [ContractibleSpace X] (n : ℕ) : bettiNumber (n + 1) X = 0 :=
  bettiNumber_of_contractibleSpace n.succ_ne_zero X

/-- A totally disconnected space has no Betti numbers in positive degrees. -/
theorem succ_of_totallyDisconnected [TotallyDisconnectedSpace X] (n : ℕ) :
    bettiNumber (n + 1) X = 0 :=
  bettiNumber_of_totallyDisconnectedSpace n.succ_ne_zero X

/-- For a path connected space whose fundamental group is isomorphic to a commutative group
`G`, the first Betti number is the rank of `G`, up to the lift of universes. -/
theorem lift_one_eq_lift_rank_of_mulEquiv [PathConnectedSpace X] {x : X} {G : Type v}
    [CommGroup G] (e : FundamentalGroup X x ≃* G) :
    Cardinal.lift.{v} (bettiNumber 1 X) = Cardinal.lift.{u} (Module.rank ℤ (Additive G)) :=
  lift_bettiNumber_eq_lift_rank_of_linearEquiv
    (Hurewicz.homologyOneLinearEquivOfMulEquiv ULift.moduleEquiv e)

/-- For a path connected space whose fundamental group is isomorphic to a commutative group
`G`, the natural number of the first Betti number is the `finrank` of `G`. -/
theorem toNat_one_eq_finrank_of_mulEquiv [PathConnectedSpace X] {x : X} {G : Type v}
    [CommGroup G] (e : FundamentalGroup X x ≃* G) :
    (bettiNumber 1 X).toNat = Module.finrank ℤ (Additive G) :=
  toNat_bettiNumber_eq_finrank_of_linearEquiv
    (Hurewicz.homologyOneLinearEquivOfMulEquiv ULift.moduleEquiv e)

/-- A simply connected space has `β_1 = 0`. -/
theorem one_of_simplyConnected [SimplyConnectedSpace X] : bettiNumber 1 X = 0 :=
  have := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := X)
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
  bettiNumber_eq_zero_of_subsingleton 1 X

end Properties

section Values

/-- The point has `β_0 = 1`. -/
theorem zero_unit : bettiNumber 0 Unit = 1 :=
  zero_of_pathConnected Unit

/-- The point has `β_1 = 0`. -/
theorem one_unit : bettiNumber 1 Unit = 0 :=
  succ_of_totallyDisconnected Unit 0

/-- The point has `β_2 = 0`. -/
theorem two_unit : bettiNumber 2 Unit = 0 :=
  succ_of_totallyDisconnected Unit 1

/-- The point has `β_3 = 0`. -/
theorem three_unit : bettiNumber 3 Unit = 0 :=
  succ_of_totallyDisconnected Unit 2

/-- The empty space has `β_0 = 0`. -/
theorem zero_empty : bettiNumber 0 Empty = 0 := by
  rw [bettiNumber_zero_of_totallyDisconnectedSpace, Cardinal.mk_eq_zero]

/-- The two-point discrete space has `β_0 = 2`. -/
theorem zero_bool : bettiNumber 0 Bool = 2 := by
  rw [bettiNumber_zero_of_totallyDisconnectedSpace, Cardinal.mk_bool]

/-- The real line has `β_0 = 1`. -/
theorem zero_real : bettiNumber 0 ℝ = 1 :=
  zero_of_pathConnected ℝ

/-- The real line has `β_1 = 0`. -/
theorem one_real : bettiNumber 1 ℝ = 0 :=
  succ_of_contractible ℝ 0

/-- The closed unit ball of `ℝ³` about any point is connected: `β_0 = 1`. -/
theorem zero_closedBall (c : EuclideanSpace ℝ (Fin 3)) :
    bettiNumber 0 (Metric.closedBall c 1) = 1 := by
  have : ContractibleSpace (Metric.closedBall c 1) :=
    (convex_closedBall c 1).contractibleSpace ⟨c, Metric.mem_closedBall_self zero_le_one⟩
  exact zero_of_pathConnected _

/-- The closed unit ball of `ℝ³`, a compact 3-manifold with boundary, has `β_3 = 0`. -/
theorem three_closedBall (c : EuclideanSpace ℝ (Fin 3)) :
    bettiNumber 3 (Metric.closedBall c 1) = 0 := by
  have : ContractibleSpace (Metric.closedBall c 1) :=
    (convex_closedBall c 1).contractibleSpace ⟨c, Metric.mem_closedBall_self zero_le_one⟩
  exact succ_of_contractible _ 2

/-- The circle has `β_0 = 1`. -/
theorem zero_circle : bettiNumber 0 Circle = 1 :=
  zero_of_pathConnected Circle

/-- The circle has `β_1 = 1`. -/
theorem one_circle : bettiNumber 1 Circle = 1 := by
  rw [bettiNumber_eq_finrank_of_linearEquiv (Hurewicz.circleHomologyOneEquiv
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv), Module.finrank_self,
    Nat.cast_one]

/-- The torus has `β_1 = 2`. -/
theorem one_torus : bettiNumber 1 (Circle × Circle) = 2 := by
  rw [bettiNumber_eq_finrank_of_linearEquiv (Hurewicz.homologyOneTorusLinearEquiv
    ULift.moduleEquiv), Module.finrank_prod, Module.finrank_self]
  norm_num

/-- The sphere `S^2`, the unit sphere of `ℝ³` about any point, has `β_1 = 0`. -/
theorem one_sphere_two (c : EuclideanSpace ℝ (Fin 3)) : bettiNumber 1 (Metric.sphere c 1) = 0 :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := (Metric.sphereHomeomorphSphereZero c 1).toHomotopyEquiv.simplyConnectedSpace
  one_of_simplyConnected _

/-- The sphere `S^3`, the unit sphere of `ℝ⁴` about any point, a closed 3-manifold, has
`β_0 = 1`. -/
theorem zero_sphere_three (c : EuclideanSpace ℝ (Fin 4)) :
    bettiNumber 0 (Metric.sphere c 1) = 1 :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (Metric.sphereHomeomorphSphereZero c 1).toHomotopyEquiv.simplyConnectedSpace
  zero_of_pathConnected _

/-- The sphere `S^3` has `β_1 = 0`. -/
theorem one_sphere_three (c : EuclideanSpace ℝ (Fin 4)) :
    bettiNumber 1 (Metric.sphere c 1) = 0 :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (Metric.sphereHomeomorphSphereZero c 1).toHomotopyEquiv.simplyConnectedSpace
  one_of_simplyConnected _

/-- The closed 3-manifold `S^1 × S^2` has `β_1 = 1`. -/
theorem one_circle_prod_sphere (c : EuclideanSpace ℝ (Fin 3)) :
    bettiNumber 1 (Circle × Metric.sphere c 1) = 1 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := (Metric.sphereHomeomorphSphereZero c 1).toHomotopyEquiv.simplyConnectedSpace
  rw [bettiNumber_eq_finrank_of_linearEquiv (Hurewicz.homologyOneCircleProdEquiv
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    (Classical.arbitrary (Metric.sphere c 1))), Module.finrank_self, Nat.cast_one]

/-- The solid torus `S^1 × D^2` has `β_1 = 1`. -/
theorem one_circle_prod_closedBall (c : ℂ) :
    bettiNumber 1 (Circle × Metric.closedBall c 1) = 1 := by
  have : ContractibleSpace (Metric.closedBall c 1) :=
    (convex_closedBall c 1).contractibleSpace ⟨c, Metric.mem_closedBall_self zero_le_one⟩
  rw [bettiNumber_eq_finrank_of_linearEquiv (Hurewicz.homologyOneCircleProdEquiv
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    (⟨c, Metric.mem_closedBall_self zero_le_one⟩ : Metric.closedBall c 1)),
    Module.finrank_self, Nat.cast_one]

/-- The sphere `S^(d+1)`, the unit sphere of `ℝ^(d+2)` about any point, has top Betti number
`β_(d+1) = 1`. -/
theorem succ_sphere (d : ℕ) (c : EuclideanSpace ℝ (Fin (d + 1 + 1))) :
    bettiNumber (d + 1) (Metric.sphere c 1) = 1 := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ))
    d.succ_ne_zero
  rw [eq_of_homeomorph (d + 1) (Metric.sphereHomeomorphSphereZero c 1),
    bettiNumber_eq_finrank_of_linearEquiv (e.trans ULift.moduleEquiv), Module.finrank_self,
    Nat.cast_one]

/-- The sphere `S^d`, the unit sphere of `ℝ^(d+1)` about any point, has `β_k = 0` in every
degree `k` other than `0` and `d`. -/
theorem sphere_of_ne {k d : ℕ} (hk : k ≠ 0) (hkd : k ≠ d)
    (c : EuclideanSpace ℝ (Fin (d + 1))) : bettiNumber k (Metric.sphere c 1) = 0 := by
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ)) hk hkd
  rw [eq_of_homeomorph k (Metric.sphereHomeomorphSphereZero c 1)]
  exact bettiNumber_eq_zero_of_subsingleton k _

/-- The sphere `S^2` has `β_2 = 1`. -/
theorem two_sphere_two (c : EuclideanSpace ℝ (Fin 3)) : bettiNumber 2 (Metric.sphere c 1) = 1 :=
  succ_sphere 1 c

/-- The sphere `S^3` has `β_2 = 0`. -/
theorem two_sphere_three (c : EuclideanSpace ℝ (Fin 4)) :
    bettiNumber 2 (Metric.sphere c 1) = 0 :=
  sphere_of_ne (by norm_num) (by norm_num) c

/-- The sphere `S^3`, a closed 3-manifold, has `β_3 = 1`. -/
theorem three_sphere_three (c : EuclideanSpace ℝ (Fin 4)) :
    bettiNumber 3 (Metric.sphere c 1) = 1 :=
  succ_sphere 2 c

/-- The circle has `β_k = 0` for `k ≥ 2`. -/
theorem add_two_circle (k : ℕ) : bettiNumber (k + 2) Circle = 0 := by
  rw [eq_of_homeomorph (k + 2) Circle.homeomorphEuclideanSphere]
  exact sphere_of_ne (d := 1) (by omega) (by omega) 0

/-- The solid torus `S^1 × D^2`, a compact 3-manifold with boundary, has `β_3 = 0`. -/
theorem three_circle_prod_closedBall (c : ℂ) :
    bettiNumber 3 (Circle × Metric.closedBall c 1) = 0 := by
  have : ContractibleSpace (Metric.closedBall c 1) :=
    (convex_closedBall c 1).contractibleSpace ⟨c, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit (Metric.closedBall c 1)
  rw [eq_of_homotopyEquiv 3 (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr h).trans
    (Homeomorph.prodPUnit Circle).toHomotopyEquiv)]
  exact add_two_circle 1

/-- The lens space `L(p, q)`, a closed 3-manifold whose first homology group is cyclic of order
`p`, has `β_1 = 0`: torsion does not count. -/
theorem one_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    bettiNumber 1 (Manifold3.LensSpace p q) = 0 := by
  obtain ⟨e⟩ := Hurewicz.nonempty_homologyOne_linearEquiv_zmod_of_cyclic
    (f := Manifold3.LensSpace.mk p q) (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hpq
    fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p q)
  refine (bettiNumber_eq_rank_of_linearEquiv e).trans (rank_eq_zero_iff.2 fun z => ⟨p, ?_, ?_⟩)
  · exact_mod_cast hp.ne'
  · rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- Real projective 3-space `L(2, 1)`, whose first homology group has two elements, has
`β_1 = 0`. -/
theorem one_lensSpace_two_one : bettiNumber 1 (Manifold3.LensSpace 2 1) = 0 :=
  one_lensSpace 2 two_pos 1 isCoprime_one_right

/-- An infinite Betti number: the discrete space `ℕ` has countably many path components, and
`β_0 = ℵ₀`. -/
theorem zero_nat : bettiNumber 0 ℕ = Cardinal.aleph0 := by
  rw [bettiNumber_zero_of_totallyDisconnectedSpace, Cardinal.mk_nat]

/-- The natural number of an infinite Betti number is `0`: so it is for `β_0` of the discrete
space `ℕ`. -/
theorem toNat_zero_nat : (bettiNumber 0 ℕ).toNat = 0 := by
  rw [zero_nat, Cardinal.aleph0_toNat]

/-- An infinite Betti number in a positive degree: in `ℕ × S¹`, a disjoint union of infinitely
many circles, the circles carry linearly independent classes, so `β_1` is infinite. -/
theorem aleph0_le_one_nat_prod_circle : Cardinal.aleph0 ≤ bettiNumber 1 (ℕ × Circle) := by
  rw [bettiNumber_eq_rank]
  refine aleph0_le_rank_singularHomology_of_sections (ι := ℕ) _ one_ne_zero
    (fun i => ⟨fun z => (i, z), by fun_prop⟩)
    (fun j => ⟨fun x => if x.1 = j then x.2 else 1, continuous_prod_of_discrete_left.2 fun a => by
      by_cases h : a = j <;> simp only [h, if_true, if_false] <;> fun_prop⟩)
    (fun i y => if_pos rfl) (fun i j hij => ⟨1, fun y => if_neg hij⟩)
    ((Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv).symm 1) fun r hr => ?_
  simpa using congrArg (Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv) hr

/-- The first Betti number of an infinite disjoint union of circles is not a natural number. -/
theorem one_nat_prod_circle_ne_natCast (m : ℕ) : bettiNumber 1 (ℕ × Circle) ≠ m := fun h =>
  (Cardinal.natCast_lt_aleph0 (n := m)).not_ge (h ▸ aleph0_le_one_nat_prod_circle)

end Values

end AlgebraicTopology.BettiNumberSanity

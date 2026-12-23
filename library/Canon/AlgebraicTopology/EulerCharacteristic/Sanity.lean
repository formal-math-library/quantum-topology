import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.CWComplex.EulerPoincare
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UnitInterval

/-!
# Tests for the Euler characteristic

Values of `AlgebraicTopology.eulerCharacteristic`: the reduction to a finite alternating sum of
Betti numbers; the agreement with Mathlib's `HomologicalComplex.homologyEulerChar` of the singular
chain complex; invariance under homotopy equivalences; the empty space, points, finite discrete
spaces, the infinite discrete space `ℕ` (a default value) and contractible spaces (Euclidean
spaces, balls, the interval); the spheres, with `χ(S^d) = 1 + (-1)^d`, so that `χ(S¹) = 0`,
`χ(S²) = 2` and `χ(S³) = 0`; the annulus; multiplicativity for products with a contractible
factor and for the spheres of the Hopf fibration; the consequences that a two-point space
and the `2`-sphere are not homotopy equivalent to a point; the Euler–Poincaré formula: the
Euler characteristic of a finite CW complex is the alternating sum of its numbers of cells;
inclusion–exclusion, `χ(X) = χ(U) + χ(V) - χ(U ∩ V)`, for a space covered by the interiors of two
sets with finitely generated homology; Künneth multiplicativity `χ(C × S^d) = χ(C) · χ(S^d)` for
a finite CW complex `C`, and for two spheres; the values `χ(S¹ × S¹) = 0` of the torus and
`χ(S² × S²) = 4`; the consequence that the sphere `S²` and the torus are not homotopy
equivalent; a pair of spaces, `S¹` and `S³`, with the same Euler characteristic and
different Betti numbers; and the independence of the field of coefficients: for every field `k`
of characteristic zero and every space, and for every field `k` and every finite CW complex, the
alternating sum of the dimensions of the homology with coefficients in `k` is the Euler
characteristic.
-/

namespace AlgebraicTopology.EulerCharacteristicSanity

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Link with Betti numbers: when the natural number `bₙ(X)` of the `n`-th Betti number is `0`
for all `n ≥ N`, the Euler characteristic is the alternating sum `∑_{n < N} (-1)ⁿ bₙ(X)`. -/
theorem eulerCharacteristic_finite_alternating_sum (N : ℕ)
    (h : ∀ n, N ≤ n → (bettiNumber n X).toNat = 0) :
    eulerCharacteristic X =
      ∑ n ∈ Finset.range N, (-1) ^ n * ((bettiNumber n X).toNat : ℤ) := by
  unfold eulerCharacteristic
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hN
  exact hn (by simp [h n (not_lt.1 hN)])

open CategoryTheory in
/-- Link with Mathlib: `eulerCharacteristic X` is the homological Euler characteristic
`HomologicalComplex.homologyEulerChar` of the integral singular chain complex of `X`. -/
theorem eulerCharacteristic_eq_homologyEulerChar (X : Type u) [TopologicalSpace X] :
    eulerCharacteristic X =
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyEulerChar := by
  unfold eulerCharacteristic HomologicalComplex.homologyEulerChar GradedObject.eulerChar
  refine finsum_congr fun n => ?_
  rw [toNat_bettiNumber]
  simp [singularHomologyFunctor]
  rfl

/-- With homology in degrees `0`, `1`, `2` only, `χ = b₀ - b₁ + b₂`: the middle Betti number
enters with a minus sign. -/
theorem eulerCharacteristic_three_terms (h : ∀ n, 3 ≤ n → (bettiNumber n X).toNat = 0) :
    eulerCharacteristic X = ((bettiNumber 0 X).toNat : ℤ) - ((bettiNumber 1 X).toNat : ℤ) +
      ((bettiNumber 2 X).toNat : ℤ) := by
  rw [eulerCharacteristic_finite_alternating_sum 3 h]
  simp [Finset.sum_range_succ]
  ring

/-- With homology in degree `0` only, `χ = b₀`. -/
theorem eulerCharacteristic_one_term (h : ∀ n, n ≠ 0 → (bettiNumber n X).toNat = 0) :
    eulerCharacteristic X = (bettiNumber 0 X).toNat := by
  rw [eulerCharacteristic_finite_alternating_sum 1 fun n hn => h n (by omega)]
  simp

/-- The Euler characteristic is a homotopy invariant. -/
theorem eulerCharacteristic_homotopy_invariant (e : ContinuousMap.HomotopyEquiv X Y) :
    eulerCharacteristic X = eulerCharacteristic Y := by
  unfold eulerCharacteristic
  simp only [bettiNumber_eq_of_homotopyEquiv _ e]

/-- The Euler characteristic is a topological invariant. -/
theorem eulerCharacteristic_homeomorph_invariant (e : X ≃ₜ Y) :
    eulerCharacteristic X = eulerCharacteristic Y :=
  eulerCharacteristic_homotopy_invariant e.toHomotopyEquiv

/-- The Euler characteristic of a contractible space is `1`. -/
theorem eulerCharacteristic_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : eulerCharacteristic X = 1 := by
  rw [eulerCharacteristic_one_term fun n hn => by
    rw [bettiNumber_of_contractibleSpace hn X, map_zero],
    bettiNumber_zero_of_pathConnectedSpace, map_one, Nat.cast_one]

/-- The Euler characteristic of a finite discrete space is its number of points. -/
theorem eulerCharacteristic_finite_discrete (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] [Finite X] : eulerCharacteristic X = Nat.card X := by
  rw [eulerCharacteristic_one_term fun n hn => by
    rw [bettiNumber_of_totallyDisconnectedSpace hn X, map_zero],
    toNat_bettiNumber_zero_of_totallyDisconnectedSpace]

/-- The Euler characteristic of the empty space is `0`. -/
theorem eulerCharacteristic_empty : eulerCharacteristic Empty = 0 := by
  rw [eulerCharacteristic_finite_discrete, Nat.card_of_isEmpty, Nat.cast_zero]

/-- The Euler characteristic of a point is `1`. -/
theorem eulerCharacteristic_point : eulerCharacteristic Unit = 1 :=
  eulerCharacteristic_contractible Unit

/-- The Euler characteristic of the real line is `1`. -/
theorem eulerCharacteristic_real : eulerCharacteristic ℝ = 1 :=
  eulerCharacteristic_contractible ℝ

/-- The Euler characteristic of Euclidean `n`-space is `1`. -/
theorem eulerCharacteristic_euclideanSpace (n : ℕ) :
    eulerCharacteristic (EuclideanSpace ℝ (Fin n)) = 1 :=
  eulerCharacteristic_contractible _

/-- The Euler characteristic of the closed unit `n`-ball is `1`. -/
theorem eulerCharacteristic_closedBall (n : ℕ) :
    eulerCharacteristic (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = 1 :=
  haveI : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  eulerCharacteristic_contractible _

/-- The Euler characteristic of the interval `[0, 1]` is `1`. -/
theorem eulerCharacteristic_unitInterval : eulerCharacteristic unitInterval = 1 :=
  haveI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  eulerCharacteristic_contractible _

/-- The Euler characteristic of the discrete space with `n` points is `n`. -/
theorem eulerCharacteristic_fin (n : ℕ) : eulerCharacteristic (Fin n) = n := by
  rw [eulerCharacteristic_finite_discrete, Nat.card_fin]

/-- The Euler characteristic of a two-point discrete space is `2`. -/
theorem eulerCharacteristic_bool : eulerCharacteristic Bool = 2 := by
  rw [eulerCharacteristic_finite_discrete, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.cast_ofNat]

/-- Outside the domain of the definition: the discrete space `ℕ` has a zeroth homology group of
infinite rank, which counts as rank `0`, and its Euler characteristic is `0`. -/
theorem eulerCharacteristic_nat : eulerCharacteristic ℕ = 0 := by
  rw [eulerCharacteristic_one_term fun n hn => by
    rw [bettiNumber_of_totallyDisconnectedSpace hn ℕ, map_zero],
    toNat_bettiNumber_zero_of_totallyDisconnectedSpace, Nat.card_eq_zero_of_infinite,
    Nat.cast_zero]

/-- The Euler characteristic tells a two-point space from a point: they are not homotopy
equivalent. -/
theorem not_homotopyEquiv_bool_unit : ¬ Nonempty (ContinuousMap.HomotopyEquiv Bool Unit) := by
  rintro ⟨e⟩
  have h := eulerCharacteristic_homotopy_invariant e
  rw [eulerCharacteristic_bool, eulerCharacteristic_point] at h
  omega

/-- The Betti numbers of the sphere `S^(d+1)` are `1` in degrees `0` and `d + 1`, and `0`
otherwise. -/
theorem bettiNumber_sphere_succ (d k : ℕ) :
    (bettiNumber k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)).toNat
      = if k = 0 ∨ k = d + 1 then 1 else 0 :=
  (toNat_bettiNumber k _).trans (finrank_singularHomology_sphere_succ ULift.moduleEquiv d k)

/-- The Euler characteristic of the two-point sphere `S⁰` is `2`. -/
theorem eulerCharacteristic_sphere_zero :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) = 2 := by
  have hb : ∀ k, (bettiNumber k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)).toNat
      = if k = 0 then 2 else 0 :=
    fun k => (toNat_bettiNumber k _).trans
      (finrank_singularHomology_sphere_zero ULift.moduleEquiv k)
  rw [eulerCharacteristic_one_term fun n hn => by rw [hb, if_neg hn], hb, if_pos rfl]
  norm_num

/-- The Euler characteristic of the sphere `S^(d+1)` is `1 - (-1)^d`, that is
`1 + (-1)^(d+1)`. -/
theorem eulerCharacteristic_sphere_succ (d : ℕ) :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1 + 1))) 1)
      = 1 + (-1) ^ (d + 1) := by
  rw [eulerCharacteristic_finite_alternating_sum (d + 2) fun n hn => by
    rw [bettiNumber_sphere_succ, if_neg (by omega)], Finset.sum_range_succ,
    Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun n hn => by
    rw [bettiNumber_sphere_succ, if_neg (by
      have := Finset.mem_range.1 hn
      omega), Nat.cast_zero, mul_zero]]
  rw [bettiNumber_sphere_succ, if_pos (Or.inl rfl), bettiNumber_sphere_succ,
    if_pos (Or.inr rfl)]
  norm_num

/-- The Euler characteristic of the sphere `S^d` is `1 + (-1)^d`: it is `2` for even `d` and
`0` for odd `d`. -/
theorem eulerCharacteristic_sphere (d : ℕ) :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      = 1 + (-1) ^ d := by
  cases d with
  | zero =>
    rw [eulerCharacteristic_sphere_zero]
    norm_num
  | succ d => exact eulerCharacteristic_sphere_succ d

/-- The Euler characteristic of the circle `S¹` is `0`. -/
theorem eulerCharacteristic_sphere_one :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  rw [eulerCharacteristic_sphere 1]
  norm_num

/-- The Euler characteristic of the sphere `S²` is `2`. -/
theorem eulerCharacteristic_sphere_two :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  rw [eulerCharacteristic_sphere 2]
  norm_num

/-- The Euler characteristic of the sphere `S³` is `0`. -/
theorem eulerCharacteristic_sphere_three :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 := by
  rw [eulerCharacteristic_sphere 3]
  norm_num

/-- The Euler characteristic of the unit circle of the complex plane is `0`. -/
theorem eulerCharacteristic_circle : eulerCharacteristic Circle = 0 := by
  rw [eulerCharacteristic_homeomorph_invariant Circle.homeomorphEuclideanSphere,
    eulerCharacteristic_sphere_one]

/-- The Euler characteristic of the annulus `S¹ × [0, 1]` is `0`. -/
theorem eulerCharacteristic_annulus : eulerCharacteristic (Circle × unitInterval) = 0 := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have e : ContinuousMap.HomotopyEquiv (Circle × unitInterval) Circle :=
    ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      (ContractibleSpace.hequiv_unit unitInterval).some).trans
      (Homeomorph.prodPUnit Circle).toHomotopyEquiv
  rw [eulerCharacteristic_homotopy_invariant e, eulerCharacteristic_circle]

/-- Multiplicativity for a product with a contractible factor: `χ(X × Y) = χ(X) · χ(Y)` when
`Y` is contractible. -/
theorem eulerCharacteristic_prod_of_contractibleSpace (X Y : Type u) [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] :
    eulerCharacteristic (X × Y) = eulerCharacteristic X * eulerCharacteristic Y := by
  have e : ContinuousMap.HomotopyEquiv (X × Y) X :=
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
      (ContractibleSpace.hequiv_unit Y).some).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv
  rw [eulerCharacteristic_homotopy_invariant e, eulerCharacteristic_contractible Y, mul_one]

/-- The Euler characteristics of the three spheres of the Hopf fibration `S³ → S⁷ → S⁴`
multiply, both sides being `0 = 0 · 2`. -/
theorem eulerCharacteristic_hopf_fibration :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) =
      eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) *
        eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  rw [eulerCharacteristic_sphere 7, eulerCharacteristic_sphere 3, eulerCharacteristic_sphere 4]
  norm_num

/-- The Euler characteristic of the sphere `S⁴` is `2`. -/
theorem eulerCharacteristic_sphere_four :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) = 2 := by
  rw [eulerCharacteristic_sphere 4]
  norm_num

/-- The Euler characteristic tells the sphere `S²` from a point: it is not contractible. -/
theorem not_contractibleSpace_sphere_two :
    ¬ ContractibleSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  have h1 := eulerCharacteristic_contractible (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [eulerCharacteristic_sphere_two] at h1
  omega

/-- The Euler–Poincaré formula: the Euler characteristic of a Hausdorff space with a finite CW
structure is the alternating sum of its numbers of cells. -/
theorem eulerCharacteristic_cwComplex (X : Type u) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.RelCWComplex.Finite (Set.univ : Set X)] :
    eulerCharacteristic X = ∑ᶠ n : ℕ,
      (-1 : ℤ) ^ n * (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set X) n) : ℤ) := by
  unfold eulerCharacteristic
  simp only [toNat_bettiNumber]
  exact Topology.CWComplex.finsum_finrank_singularHomology_univ

/-- The Euler–Poincaré formula for a finite CW complex `C` inside a Hausdorff space: its Euler
characteristic is the alternating sum of its numbers of cells. -/
theorem eulerCharacteristic_cwComplex_subset {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [Topology.CWComplex C] [Topology.RelCWComplex.Finite C] :
    eulerCharacteristic C = ∑ᶠ n : ℕ,
      (-1 : ℤ) ^ n * (Nat.card (Topology.RelCWComplex.cell C n) : ℤ) := by
  unfold eulerCharacteristic
  simp only [toNat_bettiNumber]
  exact Topology.CWComplex.finsum_finrank_singularHomology C

/-- Every field of characteristic zero gives the same number, on every space: for a field `k` of
characteristic zero the Euler characteristic of `X` is the alternating sum of the dimensions
`dim_k Hₙ(X; k)` of the singular homology of `X` with coefficients in `k`. -/
theorem eulerCharacteristic_eq_finsum_finrank_of_charZero (k : Type v) [Field k] [CharZero k]
    (X : Type u) [TopologicalSpace X] :
    eulerCharacteristic X = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{max u v} k) n).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)) : ℤ) := by
  unfold eulerCharacteristic
  exact finsum_congr fun n => congrArg (fun m : ℕ => (-1 : ℤ) ^ n * (m : ℤ))
    (finrank_homology_of_charZero k X n).symm

/-- The Euler characteristic is the alternating sum of the dimensions of the rational homology
groups `Hₙ(X; ℚ)`, for every space `X`. -/
theorem eulerCharacteristic_eq_finsum_finrank_rat (X : Type u) [TopologicalSpace X] :
    eulerCharacteristic X = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank ℚ
        (((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj
          (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of X)) : ℤ) :=
  eulerCharacteristic_eq_finsum_finrank_of_charZero ℚ X

/-- Every field of coefficients gives the same number on a finite CW complex: for every field
`k`, the alternating sum of the dimensions `dim_k Hₙ(C; k)` of the singular homology of a finite
CW complex `C` with coefficients in `k` is the Euler characteristic of `C`. -/
theorem eulerCharacteristic_cwComplex_subset_field (k : Type v) [Field k] {X : Type u}
    [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C]
    [Topology.RelCWComplex.Finite C] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{max u v} k) n).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of C)) : ℤ) = eulerCharacteristic C := by
  rw [eulerCharacteristic_cwComplex_subset]
  exact Topology.CWComplex.finsum_finrank_homology k C

/-- Every field of coefficients gives the same number on a Hausdorff space `X` with a finite CW
structure: for every field `k`, the alternating sum of the dimensions `dim_k Hₙ(X; k)` is the
Euler characteristic of `X`. -/
theorem eulerCharacteristic_cwComplex_field (k : Type v) [Field k] (X : Type u)
    [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.Finite (Set.univ : Set X)] :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{max u v} k) n).obj
          (ModuleCat.of k (ULift.{u} k))).obj (TopCat.of X)) : ℤ) = eulerCharacteristic X := by
  rw [eulerCharacteristic_homeomorph_invariant (Homeomorph.Set.univ X).symm,
    ← eulerCharacteristic_cwComplex_subset_field k (Set.univ : Set X)]
  refine finsum_congr fun n => ?_
  rw [(singularHomologyLinearEquivOfHomeomorph (ModuleCat.of k (ULift.{u} k)) n
    (Homeomorph.Set.univ X)).finrank_eq]

/-- The Betti numbers of a Hausdorff space with a CW structure with finitely many cells in each
dimension vanish in the degrees in and above which there are no cells. -/
theorem bettiNumber_cwComplex_eq_zero (X : Type u) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.RelCWComplex.FiniteType (Set.univ : Set X)]
    (k : ℕ) (hk : ∀ j, k ≤ j → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set X) j)) :
    bettiNumber k X = 0 :=
  have := Topology.CWComplex.subsingleton_singularHomology_univ_of_isEmpty_cell k hk
  bettiNumber_eq_zero_of_subsingleton k X

/-- Inclusion–exclusion.  Let the interiors of two subsets `U` and `V` of a space `X` cover `X`,
and let the homology groups with integer coefficients of `U`, of `V` and of `U ∩ V` be finitely
generated in every degree and zero from some degree `N` on.  Then
`χ(X) = χ(U) + χ(V) - χ(U ∩ V)`. -/
theorem eulerCharacteristic_union {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hUV : interior U ∪ interior V = Set.univ) (N : ℕ)
    (hU : ∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of U)))
    (hV : ∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of V)))
    (hI : ∀ n, Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(U ∩ V))))
    (hU0 : ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of U)))
    (hV0 : ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of V)))
    (hI0 : ∀ n, N ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(U ∩ V)))) :
    eulerCharacteristic X =
      eulerCharacteristic U + eulerCharacteristic V - eulerCharacteristic ↥(U ∩ V) :=
  (eulerCharacteristic_eq_add_sub_of_cover U V hUV N hU hV hI hU0 hV0 hI0).2.2

/-- Künneth multiplicativity for the product of a finite CW complex `C` and a sphere:
`χ(C × S^d) = χ(C) · χ(S^d)`. -/
theorem eulerCharacteristic_cwComplex_prod_sphere {X : Type u} [TopologicalSpace X] [T2Space X]
    (C : Set X) [Topology.CWComplex C] [Topology.RelCWComplex.Finite C] (d : ℕ) :
    eulerCharacteristic (C × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      eulerCharacteristic C *
        eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_cwComplex C
  rw [(hN.prod_sphere d).2, eulerCharacteristic_sphere]

/-- Künneth multiplicativity for a product of two spheres:
`χ(S^a × S^b) = χ(S^a) · χ(S^b)`. -/
theorem eulerCharacteristic_sphere_prod_sphere (a b : ℕ) :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) =
      eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1) *
        eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) := by
  rw [((isHomologyFinite_sphere a).prod_sphere b).2, eulerCharacteristic_sphere b]

/-- The Euler characteristic of the torus `S¹ × S¹` is `0`. -/
theorem eulerCharacteristic_torus : eulerCharacteristic (Circle × Circle) = 0 := by
  rw [eulerCharacteristic_homeomorph_invariant
    (Circle.homeomorphEuclideanSphere.prodCongr Circle.homeomorphEuclideanSphere),
    eulerCharacteristic_sphere_prod_sphere 1 1, eulerCharacteristic_sphere_one, mul_zero]

/-- The Euler characteristic tells the sphere `S²` from the torus `S¹ × S¹`: they are not
homotopy equivalent. -/
theorem not_homotopyEquiv_sphere_two_torus :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Circle × Circle)) := by
  rintro ⟨e⟩
  have h := eulerCharacteristic_homotopy_invariant e
  rw [eulerCharacteristic_sphere_two, eulerCharacteristic_torus] at h
  omega

/-- The Euler characteristic of `S² × S²` is `4 = 2 · 2`. -/
theorem eulerCharacteristic_sphere_two_prod_sphere_two :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 := by
  rw [eulerCharacteristic_sphere_prod_sphere 2 2, eulerCharacteristic_sphere_two]
  norm_num

/-- Homology is a strictly stronger invariant than the Euler characteristic: the circle and the
sphere `S³` have the same Euler characteristic, but different first Betti numbers. -/
theorem eulerCharacteristic_eq_and_bettiNumber_ne :
    eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        eulerCharacteristic (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      bettiNumber 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠
        bettiNumber 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨by rw [eulerCharacteristic_sphere_one, eulerCharacteristic_sphere_three], fun h => ?_⟩
  have h' := congrArg Cardinal.toNat h
  rw [bettiNumber_sphere_succ 0 1, bettiNumber_sphere_succ 2 1] at h'
  simp at h'

end AlgebraicTopology.EulerCharacteristicSanity

import Canon.Cluster.FeedAVariety
import Canon.Cluster.FeedPoints
import Canon.Cluster.FeedXVariety
import Canon.Lemmas.Cluster.FeedExamples
import Canon.Lemmas.Cluster.MaxPlus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the positive real and tropical points of a cluster ensemble

The tests are in four parts: the points with values in a semifield and their gluing
(`Cluster.FeedPointsSanity`), the map `p` (`Cluster.FeedPointMapSanity`), the positive real
points with the diffeomorphisms `α` and `β` (`Cluster.FeedPositivePointsSanity`), and the three
components of `Cluster.RationalFeed.ensemblePoints` (`Cluster.EnsemblePointsSanity`).

## The points with values in a semifield

* The mutations on points: the exchange relation `A_k * A_k' = ∏_{ε_kj > 0} A_j ^ ε_kj +
  ∏_{ε_kj < 0} A_j ^ (-ε_kj)` of the source, the formula
  `X_j' = X_j * X_k ^ [ε_jk]_+ * (1 + X_k) ^ (-ε_jk)`, and the piecewise linear formulas to which
  they come in the tropical semifields.
* The gluing: the point with coordinates `a` of one torus and its image under a mutation or a
  relabelling are one point of `A(P)`; each torus maps bijectively to `A(P)`; the same for
  `X(P)`.
* Values in the tropical semifield of the integers for the feed of type `B₂`, whose exchange
  matrix is not skew-symmetric, so that the rows and the columns of the matrix are told apart.
* The pentagon: five mutations of the feed of type `A₂` lead back to the first torus with the
  two coordinates exchanged, for every semifield.
* The feed of type `A₁`: the tropical integer points are the integers, the mutation is the
  change of sign, and the same coordinates in the two tori do not give the same point.  The
  feed on the empty set has one point.

## The map `p`

* The monomial map of the tori: a homomorphism for the product of coordinates, linear on the
  tropical points, `a ↦ (∑_j ε_ij a_j)_i`, and trivial for a feed with exchange matrix `0`.
* The map `p : A(P) → X(P)` is the monomial map of the feed on the torus at the end of every
  feed cluster transformation; values for the feed of type `B₂` in the tropical semifield of
  the integers, computed in two tori, with the row `(0, 1)` and the row `(-2, 0)` of the
  exchange matrix told apart from its columns.
* The feed of type `A₁`: the map `p` is constant, so neither injective nor surjective.  The
  feed of type `A₂`: the map `p` is bijective for every semifield.  The feed of type `B₂`: on
  the tropical integer points the map `p` is injective and not surjective.

## The positive real points

* The semifield of positive real numbers has the usual sum and product: on positive real
  points the mutations are the mutations `Cluster.RationalFeed.mutateA` and
  `Cluster.RationalFeed.mutateX` of the tori over the field of real numbers.
* The values of `α` and `β`: the logarithms of the coordinates in the torus of the feed cluster
  transformation.  From one torus to its mutation they change by
  `y_k' = log (exp (∑_j [ε_kj]_+ y_j) + exp (∑_j [-ε_kj]_+ y_j)) - y_k` for `α` and by
  `y_k' = -y_k`, `y_j' = y_j + [ε_jk]_+ y_k - ε_jk log (1 + exp y_k)` for `β`; the tropical
  formulas have the maximum in the place of `log (exp _ + exp _)`.
* The changes of coordinates are smooth maps of `ℝ^I`; `A(ℝ>0)` and `X(ℝ>0)` are smooth
  manifolds homeomorphic to `ℝ^I`, and `p` is a smooth map, linear in the coordinates `α`, `β`.
* Values for the feeds of the types `B₂` and `A₁`.  Without the logarithm the coordinates do
  not give a bijection with `ℝ^I`, and the `α` of two tori are different maps.

## The components

* The first component at a feed cluster transformation is the pair of the logarithms of the
  coordinates of its torus; the second and the third are the monomial map in every torus.
* Values for the feed of type `B₂`, and the `α` of two different tori are different maps.
-/

namespace Cluster.FeedPointsSanity

open RationalFeed RationalFeed.ensemblePoints RationalFeed.ClusterTransformation
  ClusterAlgebra

universe u v

section Steps

variable {J : Type*} {P : Type*} [CoefficientSemifield P]

/-- In a semifield, the product distributes over the sum on the left as well. -/
theorem mul_add' (a b c : P) : a * (b + c) = a * b + a * c := by
  rw [mul_comm, CoefficientSemifield.add_mul, mul_comm b, mul_comm c]

/-- The coordinate at the direction of the mutation of a point of a feed `A`-torus. -/
theorem mutateAPoint_self [Fintype J] (g : RationalFeed J) (k : J) (a : J → P) :
    mutateAPoint g k a k =
      (a k)⁻¹ * (∏ j, a j ^ (g.ε k j).toNat + ∏ j, a j ^ (-g.ε k j).toNat) := by
  simp only [mutateAPoint, Function.update_self, finprod_eq_prod_of_fintype]

/-- The mutation keeps the coordinates other than the one at the direction. -/
theorem mutateAPoint_of_ne [Finite J] (g : RationalFeed J) {k j : J} (h : j ≠ k) (a : J → P) :
    mutateAPoint g k a j = a j := by
  simp only [mutateAPoint, Function.update_apply, if_neg h]

/-- The exchange relation of the source: `A_k * A_k' = ∏_{j : ε_kj > 0} A_j ^ ε_kj +
∏_{j : ε_kj < 0} A_j ^ (-ε_kj)`, with integer exponents and products over the indices `j` with
`ε_kj > 0` and with `ε_kj < 0`. -/
theorem mul_mutateAPoint_self [Fintype J] (g : RationalFeed J) (k : J) (a : J → P) :
    a k * mutateAPoint g k a k =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < g.ε k j), a j ^ g.ε k j +
        ∏ j ∈ Finset.univ.filter (fun j => g.ε k j < 0), a j ^ (-g.ε k j) := by
  have key : ∀ (y : P) (n : ℤ), y ^ n.toNat = if 0 < n then y ^ n else 1 := fun y n => by
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  rw [mutateAPoint_self, ← mul_assoc, mul_inv_cancel, one_mul, Finset.prod_filter,
    Finset.prod_filter]
  congr 1
  · exact Finset.prod_congr rfl fun j _ => key _ _
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [key]
    simp only [Left.neg_pos_iff]

/-- The coordinate at the direction of the mutation of a point of a feed `X`-torus. -/
theorem mutateXPoint_self [Finite J] (g : RationalFeed J) (k : J) (x : J → P) :
    mutateXPoint g k x k = (x k)⁻¹ := by
  simp only [mutateXPoint, if_true]

/-- The other coordinates of the mutation of a point of a feed `X`-torus, in one formula for
the two signs of `ε j k`: `X_j' = X_j * X_k ^ [ε_jk]_+ * (1 + X_k) ^ (-ε_jk)`. -/
theorem mutateXPoint_of_ne [Finite J] (g : RationalFeed J) {k j : J} (h : j ≠ k) (x : J → P) :
    mutateXPoint g k x j = x j * x k ^ (g.ε j k).toNat * (1 + x k) ^ (-g.ε j k) := by
  simp only [mutateXPoint, if_neg h]
  rcases lt_trichotomy (g.ε j k) 0 with hε | hε | hε
  · rw [Int.sign_eq_neg_one_of_neg hε, neg_neg, zpow_one, Int.toNat_of_nonpos hε.le, pow_zero,
      mul_one]
  · rw [hε]
    simp
  · have h1 : 1 + (x k)⁻¹ = (1 + x k) * (x k)⁻¹ := by
      rw [CoefficientSemifield.add_mul, mul_inv_cancel, one_mul, add_comm]
    rw [Int.sign_eq_one_of_pos hε, zpow_neg_one, h1, mul_zpow, inv_zpow', neg_neg,
      ← zpow_natCast, Int.toNat_of_nonneg hε.le, mul_assoc, mul_comm (x k ^ g.ε j k)]

/-- If `ε j k` is positive, `X_j' = X_j * (1 + X_k⁻¹) ^ (-ε_jk)`. -/
theorem mutateXPoint_of_pos [Finite J] (g : RationalFeed J) {k j : J} (h : j ≠ k)
    (hε : 0 < g.ε j k) (x : J → P) :
    mutateXPoint g k x j = x j * (1 + (x k)⁻¹) ^ (-g.ε j k) := by
  simp only [mutateXPoint, if_neg h]
  rw [Int.sign_eq_one_of_pos hε, zpow_neg_one]

/-- If `ε j k` is not positive, `X_j' = X_j * (1 + X_k) ^ (-ε_jk)`. -/
theorem mutateXPoint_of_nonpos [Finite J] (g : RationalFeed J) {k j : J} (h : j ≠ k)
    (hε : g.ε j k ≤ 0) (x : J → P) :
    mutateXPoint g k x j = x j * (1 + x k) ^ (-g.ε j k) := by
  rw [mutateXPoint_of_ne g h, Int.toNat_of_nonpos hε, pow_zero, mul_one]

end Steps

section Tropical

/-- The tropical semifields of the source: in `Tropical Aᵒᵈ` the product is the sum of `A` and
the sum is the maximum of `A`. -/
theorem maxPlus_mul_add {A : Type*} [AddCommGroup A] [LinearOrder A] (a b : A) :
    maxPlus a * maxPlus b = maxPlus (a + b) ∧ maxPlus a + maxPlus b = maxPlus (max a b) :=
  ⟨maxPlus_mul a b, maxPlus_add a b⟩

variable {J : Type*} {A : Type*} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]

/-- In a tropical semifield the mutation of the feed `A`-tori is piecewise linear:
`a_k' = max (∑_j [ε_kj]_+ a_j) (∑_j [-ε_kj]_+ a_j) - a_k`. -/
theorem mutateAPoint_maxPlus [Fintype J] (g : RationalFeed J) (k : J) (a : J → A) :
    mutateAPoint g k (fun j => maxPlus (a j)) k =
      maxPlus (max (∑ j, (g.ε k j).toNat • a j) (∑ j, (-g.ε k j).toNat • a j) - a k) := by
  rw [mutateAPoint_self]
  simp only [maxPlus_pow, prod_maxPlus, maxPlus_add, maxPlus_inv, maxPlus_mul]
  rw [neg_add_eq_sub]

/-- In a tropical semifield the mutation of the feed `X`-tori is piecewise linear:
`x_j' = x_j + [ε_jk]_+ x_k - ε_jk max (0, x_k)` for `j ≠ k`. -/
theorem mutateXPoint_maxPlus [Finite J] (g : RationalFeed J) {k j : J} (h : j ≠ k) (x : J → A) :
    mutateXPoint g k (fun j => maxPlus (x j)) j =
      maxPlus (x j + (g.ε j k).toNat • x k + (-g.ε j k) • max 0 (x k)) := by
  rw [mutateXPoint_of_ne g h, ← maxPlus_zero]
  simp only [maxPlus_pow, maxPlus_add, maxPlus_zpow, maxPlus_mul]

/-- In a tropical semifield the mutation of the feed `X`-tori changes the sign of the
coordinate at the direction. -/
theorem mutateXPoint_maxPlus_self [Finite J] (g : RationalFeed J) (k : J) (x : J → A) :
    mutateXPoint g k (fun j => maxPlus (x j)) k = maxPlus (-x k) := by
  rw [mutateXPoint_self, maxPlus_inv]

end Tropical

section Gluing

variable {I : Type u} [Finite I] {f g : RationalFeed I} {P : Type v} [CoefficientSemifield P]

/-- Two points of tori are one point of `A(P)` exactly if the bijection of the tori given by
the one feed cluster transformation backwards followed by the other carries the one to the
other. -/
theorem aPoint_eq_aPoint_iff {g' : RationalFeed I} (c : ClusterTransformation f g)
    (c' : ClusterTransformation f g') (a a' : I → P) :
    c.aPoint a = c'.aPoint a' ↔ c'.aPointEquiv P ((c.aPointEquiv P).symm a) = a' :=
  Quotient.eq (r := aSetoid f P)

/-- Two points of tori are one point of `X(P)` exactly if the bijection of the tori given by
the one feed cluster transformation backwards followed by the other carries the one to the
other. -/
theorem xPoint_eq_xPoint_iff {g' : RationalFeed I} (c : ClusterTransformation f g)
    (c' : ClusterTransformation f g') (x x' : I → P) :
    c.xPoint x = c'.xPoint x' ↔ c'.xPointEquiv P ((c.xPointEquiv P).symm x) = x' :=
  Quotient.eq (r := xSetoid f P)

/-- Gluing along a mutation: a point of the torus at the end of `c` and its image under the
mutation `μ_k`, a point of the torus at the end of `c` followed by `μ_k`, are one point of
`A(P)`. -/
theorem aPoint_mutate (c : ClusterTransformation f g) (k : I) (a : I → P) :
    (c.mutate k).aPoint (mutateAPoint g k a) = c.aPoint a := by
  refine ((aPoint_eq_aPoint_iff c (c.mutate k) a _).2 ?_).symm
  change mutateAPoint g k (c.aPointEquiv P ((c.aPointEquiv P).symm a)) = _
  rw [Equiv.apply_symm_apply]

/-- Gluing along a mutation: a point of the torus at the end of `c` and its image under the
mutation `μ_k`, a point of the torus at the end of `c` followed by `μ_k`, are one point of
`X(P)`. -/
theorem xPoint_mutate (c : ClusterTransformation f g) (k : I) (x : I → P) :
    (c.mutate k).xPoint (mutateXPoint g k x) = c.xPoint x := by
  refine ((xPoint_eq_xPoint_iff c (c.mutate k) x _).2 ?_).symm
  change mutateXPoint g k (c.xPointEquiv P ((c.xPointEquiv P).symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- Gluing along a relabelling `σ`: the point with the coordinate `a j` at `σ j` in the torus
of the relabelled feed is the point with the coordinates `a` of `A(P)`. -/
theorem aPoint_relabel {g' : RationalFeed I} (c : ClusterTransformation f g) (σ : I ≃ I)
    (h : IsRelabelling σ g g') (a : I → P) :
    (c.relabel σ h).aPoint (a ∘ σ.symm) = c.aPoint a := by
  refine ((aPoint_eq_aPoint_iff c (c.relabel σ h) a _).2 ?_).symm
  change c.aPointEquiv P ((c.aPointEquiv P).symm a) ∘ σ.symm = _
  rw [Equiv.apply_symm_apply]

/-- Gluing along a relabelling `σ`: the point with the coordinate `x j` at `σ j` in the torus
of the relabelled feed is the point with the coordinates `x` of `X(P)`. -/
theorem xPoint_relabel {g' : RationalFeed I} (c : ClusterTransformation f g) (σ : I ≃ I)
    (h : IsRelabelling σ g g') (x : I → P) :
    (c.relabel σ h).xPoint (x ∘ σ.symm) = c.xPoint x := by
  refine ((xPoint_eq_xPoint_iff c (c.relabel σ h) x _).2 ?_).symm
  change c.xPointEquiv P ((c.xPointEquiv P).symm x) ∘ σ.symm = _
  rw [Equiv.apply_symm_apply]

/-- Each torus maps bijectively to `A(P)`: the set `A(P)` is the set of points of the torus at
the end of any feed cluster transformation, as in the source. -/
theorem bijective_aPoint (c : ClusterTransformation f g) :
    Function.Bijective (c.aPoint : (I → P) → aPoints f P) := by
  refine ⟨fun a a' h => ?_, fun p => ?_⟩
  · have h' := (aPoint_eq_aPoint_iff c c a a').1 h
    rwa [Equiv.apply_symm_apply] at h'
  · induction p using Quotient.inductionOn with
    | _ p =>
      refine ⟨c.aPointEquiv P ((p.2.1.aPointEquiv P).symm p.2.2), ?_⟩
      refine (aPoint_eq_aPoint_iff c p.2.1 _ p.2.2).2 ?_
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Each torus maps bijectively to `X(P)`: the set `X(P)` is the set of points of the torus at
the end of any feed cluster transformation, as in the source. -/
theorem bijective_xPoint (c : ClusterTransformation f g) :
    Function.Bijective (c.xPoint : (I → P) → xPoints f P) := by
  refine ⟨fun x x' h => ?_, fun p => ?_⟩
  · have h' := (xPoint_eq_xPoint_iff c c x x').1 h
    rwa [Equiv.apply_symm_apply] at h'
  · induction p using Quotient.inductionOn with
    | _ p =>
      refine ⟨c.xPointEquiv P ((p.2.1.xPointEquiv P).symm p.2.2), ?_⟩
      refine (xPoint_eq_xPoint_iff c p.2.1 _ p.2.2).2 ?_
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Gluing

section Values

/-- A pair of elements of a tropical semifield. -/
theorem maxPlus_pair {A : Type*} (a b : A) :
    ![maxPlus a, maxPlus b] = fun j => maxPlus (![a, b] j) := by
  funext j
  fin_cases j <;> rfl

/-- Value: in the tropical semifield of the integers, the mutation in the direction `0` of the
feed `A`-torus of the feed of type `B₂` carries `(2, 5)` to `(max (5, 0) - 2, 5) = (3, 5)`; the
exponents are in the row `(0, 1)` of the exchange matrix, not in the column `(0, -2)`. -/
theorem mutateAPoint_typeB2_zero :
    mutateAPoint typeB2 0 ![maxPlus (2 : ℤ), maxPlus 5] = ![maxPlus 3, maxPlus 5] := by
  funext j
  fin_cases j
  · change mutateAPoint typeB2 0 ![maxPlus (2 : ℤ), maxPlus 5] 0 = maxPlus 3
    rw [maxPlus_pair, mutateAPoint_maxPlus]
    simp [typeB2, Fin.sum_univ_two]
  · exact mutateAPoint_of_ne typeB2 (by decide) _

/-- Value: the mutation in the direction `1` of the feed `A`-torus of the feed of type `B₂`
carries `(2, 5)` to `(2, max (0, 2 * 2) - 5) = (2, -1)`, in the tropical semifield of the
integers. -/
theorem mutateAPoint_typeB2_one :
    mutateAPoint typeB2 1 ![maxPlus (2 : ℤ), maxPlus 5] = ![maxPlus 2, maxPlus (-1)] := by
  funext j
  fin_cases j
  · exact mutateAPoint_of_ne typeB2 (by decide) _
  · change mutateAPoint typeB2 1 ![maxPlus (2 : ℤ), maxPlus 5] 1 = maxPlus (-1)
    rw [maxPlus_pair, mutateAPoint_maxPlus]
    simp [typeB2, Fin.sum_univ_two]

/-- Value: in the tropical semifield of the integers, the mutation in the direction `0` of the
feed `X`-torus of the feed of type `B₂` carries `(2, 5)` to `(-2, 5 + 2 * max (0, 2)) =
(-2, 9)`; the exponent is the entry `ε 1 0 = -2` of the exchange matrix, not `ε 0 1 = 1`. -/
theorem mutateXPoint_typeB2_zero :
    mutateXPoint typeB2 0 ![maxPlus (2 : ℤ), maxPlus 5] = ![maxPlus (-2), maxPlus 9] := by
  funext j
  fin_cases j
  · change mutateXPoint typeB2 0 ![maxPlus (2 : ℤ), maxPlus 5] 0 = maxPlus (-2)
    rw [maxPlus_pair, mutateXPoint_maxPlus_self]
    rfl
  · change mutateXPoint typeB2 0 ![maxPlus (2 : ℤ), maxPlus 5] 1 = maxPlus 9
    rw [maxPlus_pair, mutateXPoint_maxPlus typeB2 (by decide)]
    simp [typeB2]

/-- Value: the mutation in the direction `0` of the feed `X`-torus of the feed of type `B₂`
carries `(-2, 5)` to `(2, 5 + 2 * max (0, -2)) = (2, 5)`, in the tropical semifield of the
integers. -/
theorem mutateXPoint_typeB2_zero_neg :
    mutateXPoint typeB2 0 ![maxPlus (-2 : ℤ), maxPlus 5] = ![maxPlus 2, maxPlus 5] := by
  funext j
  fin_cases j
  · change mutateXPoint typeB2 0 ![maxPlus (-2 : ℤ), maxPlus 5] 0 = maxPlus 2
    rw [maxPlus_pair, mutateXPoint_maxPlus_self]
    rfl
  · change mutateXPoint typeB2 0 ![maxPlus (-2 : ℤ), maxPlus 5] 1 = maxPlus 5
    rw [maxPlus_pair, mutateXPoint_maxPlus typeB2 (by decide)]
    simp [typeB2]

/-- Value: the mutation in the direction `1` of the feed `X`-torus of the feed of type `B₂`
carries `(2, -5)` to `(2 - 5 - max (0, -5), 5) = (-3, 5)`, in the tropical semifield of the
integers. -/
theorem mutateXPoint_typeB2_one :
    mutateXPoint typeB2 1 ![maxPlus (2 : ℤ), maxPlus (-5)] = ![maxPlus (-3), maxPlus 5] := by
  funext j
  fin_cases j
  · change mutateXPoint typeB2 1 ![maxPlus (2 : ℤ), maxPlus (-5)] 0 = maxPlus (-3)
    rw [maxPlus_pair, mutateXPoint_maxPlus typeB2 (by decide)]
    simp [typeB2]
  · change mutateXPoint typeB2 1 ![maxPlus (2 : ℤ), maxPlus (-5)] 1 = maxPlus 5
    rw [maxPlus_pair, mutateXPoint_maxPlus_self]
    rfl

/-- Value: the tropical integer point `(2, 5)` of the torus of the feed of type `B₂` is the
point `(3, 5)` of the torus of its mutation in the direction `0`, in `A(ℤ^t)`. -/
theorem aPoint_typeB2_mutate_zero :
    ((nil (f := typeB2)).mutate 0).aPoint ![maxPlus (3 : ℤ), maxPlus 5] =
      (nil (f := typeB2)).aPoint ![maxPlus 2, maxPlus 5] := by
  rw [← aPoint_mutate nil 0, mutateAPoint_typeB2_zero]

/-- Value: the tropical integer point `(2, 5)` of the torus of the feed of type `B₂` is the
point `(-2, 9)` of the torus of its mutation in the direction `0`, in `X(ℤ^t)`. -/
theorem xPoint_typeB2_mutate_zero :
    ((nil (f := typeB2)).mutate 0).xPoint ![maxPlus (-2 : ℤ), maxPlus 9] =
      (nil (f := typeB2)).xPoint ![maxPlus 2, maxPlus 5] := by
  rw [← xPoint_mutate nil 0, mutateXPoint_typeB2_zero]

/-- The same coordinates in two tori do not give the same point of `A(ℤ^t)`: the tori are not
glued by the identity. -/
theorem aPoint_typeB2_mutate_zero_ne :
    ((nil (f := typeB2)).mutate 0).aPoint ![maxPlus (2 : ℤ), maxPlus 5] ≠
      (nil (f := typeB2)).aPoint ![maxPlus 2, maxPlus 5] := by
  rw [← aPoint_typeB2_mutate_zero]
  intro h
  have h0 := congrFun ((bijective_aPoint _).1 h) 0
  exact absurd (maxPlus_injective h0) (by decide)

/-- The same coordinates in two tori do not give the same point of `X(ℤ^t)`: the tori are not
glued by the identity. -/
theorem xPoint_typeB2_mutate_zero_ne :
    ((nil (f := typeB2)).mutate 0).xPoint ![maxPlus (2 : ℤ), maxPlus 5] ≠
      (nil (f := typeB2)).xPoint ![maxPlus 2, maxPlus 5] := by
  rw [← xPoint_typeB2_mutate_zero]
  intro h
  have h0 := congrFun ((bijective_xPoint _).1 h) 0
  exact absurd (maxPlus_injective h0) (by decide)

/-- Value, through the mutated exchange matrix: the point `(2, 5)` of the torus of the feed of
type `B₂` is the point `(3, max (2 * 3, 0) - 5) = (3, 1)` of the torus reached by the mutations
in the directions `0` and `1`, in `A(ℤ^t)`. -/
theorem aPoint_typeB2_mutate_zero_one :
    (((nil (f := typeB2)).mutate 0).mutate 1).aPoint ![maxPlus (3 : ℤ), maxPlus 1] =
      (nil (f := typeB2)).aPoint ![maxPlus 2, maxPlus 5] := by
  rw [← aPoint_typeB2_mutate_zero, ← aPoint_mutate (nil.mutate 0) 1]
  congr 1
  funext j
  fin_cases j
  · exact (mutateAPoint_of_ne (mutation typeB2 0) (k := 1) (j := 0) (by decide)
      ![maxPlus (3 : ℤ), maxPlus 5]).symm
  · change maxPlus (1 : ℤ) = mutateAPoint (mutation typeB2 0) 1 ![maxPlus (3 : ℤ), maxPlus 5] 1
    rw [maxPlus_pair, mutateAPoint_maxPlus, Fin.sum_univ_two, Fin.sum_univ_two,
      ε_self_eq_zero, mutation_ε_eq_neg typeB2 (Or.inr rfl)]
    simp [typeB2]

/-- The feed of type `A₁`: the tropical integer points of its cluster `A`-space are the
integers, by the coordinate of the torus of the feed. -/
theorem bijective_aPoint_typeA1 :
    Function.Bijective fun n : ℤ => (nil (f := typeA1)).aPoint ![maxPlus n] := by
  refine (bijective_aPoint nil).comp ⟨fun m n h => ?_, fun a => ?_⟩
  · exact maxPlus_injective (congrFun h 0)
  · obtain ⟨n, hn⟩ := maxPlus_surjective (a 0)
    refine ⟨n, funext fun j => ?_⟩
    fin_cases j
    exact hn

/-- The feed of type `A₁`: in the tropical semifield of the integers the mutation is the change
of sign, `a' = max (0, 0) - a`. -/
theorem aPoint_typeA1_mutate (n : ℤ) :
    ((nil (f := typeA1)).mutate 0).aPoint ![maxPlus (-n)] =
      (nil (f := typeA1)).aPoint ![maxPlus n] := by
  rw [← aPoint_mutate nil 0]
  congr 1
  funext j
  fin_cases j
  change maxPlus (-n) = mutateAPoint typeA1 0 ![maxPlus n] 0
  have e : ![maxPlus n] = fun j => maxPlus (![n] j) := by
    funext j
    fin_cases j
    rfl
  rw [e, mutateAPoint_maxPlus]
  simp [typeA1]

/-- The feed of type `A₁`: the coordinate `1` in the torus of the feed and in the torus of its
mutation gives two points of `A(ℤ^t)`. -/
theorem aPoint_typeA1_mutate_ne :
    ((nil (f := typeA1)).mutate 0).aPoint ![maxPlus (1 : ℤ)] ≠
      (nil (f := typeA1)).aPoint ![maxPlus 1] := by
  rw [← aPoint_typeA1_mutate 1]
  intro h
  have h0 := congrFun ((bijective_aPoint _).1 h) 0
  exact absurd (maxPlus_injective h0) (by decide)

/-- The feed on the empty set: `A(P)` and `X(P)` have one point each. -/
theorem subsingleton_points_typeEmpty (P : Type*) [CoefficientSemifield P] :
    Subsingleton (aPoints typeEmpty P) ∧ Nonempty (aPoints typeEmpty P) ∧
      Subsingleton (xPoints typeEmpty P) ∧ Nonempty (xPoints typeEmpty P) := by
  refine ⟨⟨fun p q => ?_⟩, ⟨nil.aPoint Fin.elim0⟩, ⟨fun p q => ?_⟩, ⟨nil.xPoint Fin.elim0⟩⟩
  · obtain ⟨a, rfl⟩ := (bijective_aPoint nil).2 p
    obtain ⟨b, rfl⟩ := (bijective_aPoint nil).2 q
    exact congrArg _ (Subsingleton.elim a b)
  · obtain ⟨a, rfl⟩ := (bijective_xPoint nil).2 p
    obtain ⟨b, rfl⟩ := (bijective_xPoint nil).2 q
    exact congrArg _ (Subsingleton.elim a b)

/-- The set `A(ℤ^t)` of the feed of type `A₁` has more than one point. -/
theorem not_subsingleton_aPoints_typeA1 :
    ¬ Subsingleton (aPoints typeA1 (Tropical ℤᵒᵈ)) := fun h =>
  aPoint_typeA1_mutate_ne (h.elim _ _)

end Values

section Pentagon

variable {P : Type*} [CoefficientSemifield P]

/-- The mutation in the direction `0` of a feed `A`-torus of rank two with `ε 0 1 = ±1`. -/
theorem mutateAPoint_zero_of_abs (g : RationalFeed (Fin 2)) (h : g.ε 0 1 = 1 ∨ g.ε 0 1 = -1)
    (a : Fin 2 → P) : mutateAPoint g 0 a = ![(a 0)⁻¹ * (a 1 + 1), a 1] := by
  funext j
  fin_cases j
  · change mutateAPoint g 0 a 0 = (a 0)⁻¹ * (a 1 + 1)
    rw [mutateAPoint_self, Fin.prod_univ_two, Fin.prod_univ_two, ε_self_eq_zero]
    rcases h with h | h <;> simp [h, add_comm]
  · exact mutateAPoint_of_ne g (by decide) a

/-- The mutation in the direction `1` of a feed `A`-torus of rank two with `ε 1 0 = ±1`. -/
theorem mutateAPoint_one_of_abs (g : RationalFeed (Fin 2)) (h : g.ε 1 0 = 1 ∨ g.ε 1 0 = -1)
    (a : Fin 2 → P) : mutateAPoint g 1 a = ![a 0, (a 1)⁻¹ * (a 0 + 1)] := by
  funext j
  fin_cases j
  · exact mutateAPoint_of_ne g (by decide) a
  · change mutateAPoint g 1 a 1 = (a 1)⁻¹ * (a 0 + 1)
    rw [mutateAPoint_self, Fin.prod_univ_two, Fin.prod_univ_two, ε_self_eq_zero]
    rcases h with h | h <;> simp [h, add_comm]

/-- The mutation of a feed of rank two with `ε 0 1 = ±1` and `ε 1 0 = ±1` is such a feed. -/
theorem mutation_abs (g : RationalFeed (Fin 2)) (k : Fin 2)
    (h : (g.ε 0 1 = 1 ∨ g.ε 0 1 = -1) ∧ (g.ε 1 0 = 1 ∨ g.ε 1 0 = -1)) :
    ((mutation g k).ε 0 1 = 1 ∨ (mutation g k).ε 0 1 = -1) ∧
      ((mutation g k).ε 1 0 = 1 ∨ (mutation g k).ε 1 0 = -1) := by
  have h1 : ∀ i j : Fin 2, i ≠ j → (mutation g k).ε i j = -g.ε i j := fun i j hij =>
    mutation_ε_eq_neg g (by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢)
  rw [h1 0 1 (by decide), h1 1 0 (by decide)]
  omega

/-- The pentagon in a semifield: with `u' = u⁻¹ (v + 1)` and `v' = v⁻¹ (u' + 1)`, the next
term `u'⁻¹ (v' + 1)` is `v⁻¹ (u + 1)`. -/
theorem pentagon_third (u v : P) :
    (u⁻¹ * (v + 1))⁻¹ * (v⁻¹ * (u⁻¹ * (v + 1) + 1) + 1) = v⁻¹ * (u + 1) := by
  have hu : u⁻¹ * (v + 1) * u = v + 1 := by
    rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [inv_mul_eq_iff_eq_mul]
  calc v⁻¹ * (u⁻¹ * (v + 1) + 1) + 1 = v⁻¹ * (u⁻¹ * (v + 1) + 1) + v⁻¹ * v := by
        rw [inv_mul_cancel]
    _ = v⁻¹ * (u⁻¹ * (v + 1) + 1 + v) := (mul_add' _ _ _).symm
    _ = v⁻¹ * (u⁻¹ * (v + 1) * u + u⁻¹ * (v + 1)) := by
        rw [hu]
        congr 1
        ac_rfl
    _ = v⁻¹ * (u⁻¹ * (v + 1) * (u + 1)) := by rw [mul_add' (u⁻¹ * (v + 1)) u 1, mul_one]
    _ = u⁻¹ * (v + 1) * (v⁻¹ * (u + 1)) := by rw [mul_left_comm]

/-- The pentagon in a semifield: with `u' = u⁻¹ (v + 1)` and `v' = v⁻¹ (u' + 1)`, the term
`v'⁻¹ (v⁻¹ (u + 1) + 1)` is `u`. -/
theorem pentagon_fourth (u v : P) :
    (v⁻¹ * (u⁻¹ * (v + 1) + 1))⁻¹ * (v⁻¹ * (u + 1) + 1) = u := by
  have hu : u⁻¹ * (v + 1) * u = v + 1 := by
    rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [inv_mul_eq_iff_eq_mul]
  calc v⁻¹ * (u + 1) + 1 = v⁻¹ * (u + 1) + v⁻¹ * v := by rw [inv_mul_cancel]
    _ = v⁻¹ * (u + 1 + v) := (mul_add' _ _ _).symm
    _ = v⁻¹ * (u⁻¹ * (v + 1) * u + u) := by
        rw [hu]
        congr 1
        ac_rfl
    _ = v⁻¹ * ((u⁻¹ * (v + 1) + 1) * u) := by rw [CoefficientSemifield.add_mul, one_mul]
    _ = v⁻¹ * (u⁻¹ * (v + 1) + 1) * u := (mul_assoc _ _ _).symm

/-- The pentagon in a semifield: the term `(v⁻¹ (u + 1))⁻¹ (u + 1)` is `v`. -/
theorem pentagon_fifth (u v : P) : (v⁻¹ * (u + 1))⁻¹ * (u + 1) = v := by
  rw [mul_inv_rev, inv_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The pentagon: for every semifield `P`, the five mutations in the directions `0`, `1`, `0`,
`1`, `0` of the feed of type `A₂` lead to a torus glued to the torus of the feed by the
exchange of the two coordinates.  The torus reached in this way and the torus of the feed are
two of the tori that are glued. -/
theorem aPoint_typeA2_pentagon (a : Fin 2 → P) :
    ((((((nil (f := typeA2)).mutate 0).mutate 1).mutate 0).mutate 1).mutate 0).aPoint
      ![a 1, a 0] = (nil (f := typeA2)).aPoint a := by
  have h0 : (typeA2.ε 0 1 = 1 ∨ typeA2.ε 0 1 = -1) ∧ (typeA2.ε 1 0 = 1 ∨ typeA2.ε 1 0 = -1) :=
    ⟨Or.inl rfl, Or.inr rfl⟩
  have h1 := mutation_abs _ 0 h0
  have h2 := mutation_abs _ 1 h1
  have h3 := mutation_abs _ 0 h2
  have h4 := mutation_abs _ 1 h3
  rw [← aPoint_mutate nil 0, ← aPoint_mutate (nil.mutate 0) 1,
    ← aPoint_mutate ((nil.mutate 0).mutate 1) 0,
    ← aPoint_mutate (((nil.mutate 0).mutate 1).mutate 0) 1,
    ← aPoint_mutate ((((nil.mutate 0).mutate 1).mutate 0).mutate 1) 0,
    mutateAPoint_zero_of_abs _ h0.1, mutateAPoint_one_of_abs _ h1.2,
    mutateAPoint_zero_of_abs _ h2.1, mutateAPoint_one_of_abs _ h3.2,
    mutateAPoint_zero_of_abs _ h4.1]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pentagon_third (a 0) (a 1), pentagon_fourth (a 0) (a 1), pentagon_fifth (a 0) (a 1)]

end Pentagon

end Cluster.FeedPointsSanity

namespace Cluster.FeedPointMapSanity

open RationalFeed RationalFeed.ensemblePoints RationalFeed.ClusterTransformation
  ClusterAlgebra FeedPointsSanity

universe u v

section Monomial

variable {J : Type*} {P : Type*} [CoefficientSemifield P]

/-- The monomial map of the source: `p^* X_i = ∏_j A_j ^ ε_ij`. -/
theorem monomialPoint_apply [Fintype J] (g : RationalFeed J) (a : J → P) (i : J) :
    monomialPoint g a i = ∏ j, a j ^ g.ε i j := by
  simp only [monomialPoint, finprod_eq_prod_of_fintype]

/-- The monomial map is a homomorphism of tori: it respects the product of coordinates. -/
theorem monomialPoint_mul [Finite J] (g : RationalFeed J) (a b : J → P) :
    monomialPoint g (a * b) = monomialPoint g a * monomialPoint g b := by
  cases nonempty_fintype J
  funext i
  simp only [Pi.mul_apply, monomialPoint_apply, mul_zpow, Finset.prod_mul_distrib]

/-- The monomial map carries the unit point to the unit point. -/
theorem monomialPoint_one [Finite J] (g : RationalFeed J) :
    monomialPoint g (1 : J → P) = 1 := by
  cases nonempty_fintype J
  funext i
  simp only [Pi.one_apply, monomialPoint_apply, one_zpow, Finset.prod_const_one]

/-- For a feed with the exchange matrix `0` the monomial map is trivial. -/
theorem monomialPoint_of_ε_eq_zero [Finite J] (g : RationalFeed J) (h : g.ε = 0) (a : J → P) :
    monomialPoint g a = 1 := by
  cases nonempty_fintype J
  funext i
  simp only [Pi.one_apply, monomialPoint_apply, h, Matrix.zero_apply, zpow_zero,
    Finset.prod_const_one]

/-- On the tropical points the monomial map is the linear map of the exchange matrix:
`a ↦ (∑_j ε_ij a_j)_i`. -/
theorem monomialPoint_maxPlus [Fintype J] {A : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (g : RationalFeed J) (a : J → A) (i : J) :
    monomialPoint g (fun j => maxPlus (a j)) i = maxPlus (∑ j, g.ε i j • a j) := by
  rw [monomialPoint_apply]
  simp only [maxPlus_zpow, prod_maxPlus]

end Monomial

section Commute

variable {J : Type*} [Finite J] {P : Type*} [CoefficientSemifield P]

/-- Off the row and the column `k`, the mutation in the direction `k` adds to the entry at
`(i, j)` of the exchange matrix the product of `ε i k` and the positive part of `ε k j`, if
`0 ≤ ε i k`. -/
theorem mutation_ε_add_toNat (g : RationalFeed J) {k i j : J} (hi : i ≠ k) (hj : j ≠ k)
    (h : 0 ≤ g.ε i k) :
    (ClusterTransformation.mutation g k).ε i j = g.ε i j + g.ε i k * (g.ε k j).toNat := by
  have h1 : (ClusterTransformation.mutation g k).ε i j =
      g.ε i j + (|g.ε i k| * g.ε k j + g.ε i k * |g.ε k j|) / 2 := by
    simp [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, hi, hj]
  rw [h1, abs_of_nonneg h]
  rcases le_total 0 (g.ε k j) with h2 | h2
  · rw [abs_of_nonneg h2, Int.toNat_of_nonneg h2]
    congr 1
    exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
  · rw [abs_of_nonpos h2, Int.toNat_eq_zero.2 h2]
    have h3 : g.ε i k * g.ε k j + g.ε i k * -g.ε k j = 0 := by ring
    rw [h3]
    simp

/-- Off the row and the column `k`, the mutation in the direction `k` adds to the entry at
`(i, j)` of the exchange matrix the product of `ε i k` and the negative part of `ε k j`, if
`ε i k ≤ 0`. -/
theorem mutation_ε_add_toNat_neg (g : RationalFeed J) {k i j : J} (hi : i ≠ k) (hj : j ≠ k)
    (h : g.ε i k ≤ 0) :
    (ClusterTransformation.mutation g k).ε i j = g.ε i j + g.ε i k * (-g.ε k j).toNat := by
  have h1 : (ClusterTransformation.mutation g k).ε i j =
      g.ε i j + (|g.ε i k| * g.ε k j + g.ε i k * |g.ε k j|) / 2 := by
    simp [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, hi, hj]
  rw [h1, abs_of_nonpos h]
  rcases le_total 0 (g.ε k j) with h2 | h2
  · rw [abs_of_nonneg h2, Int.toNat_eq_zero.2 (neg_nonpos.2 h2)]
    have h3 : -g.ε i k * g.ε k j + g.ε i k * g.ε k j = 0 := by ring
    rw [h3]
    simp
  · rw [abs_of_nonpos h2, Int.toNat_of_nonneg (neg_nonneg.2 h2)]
    congr 1
    exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)

/-- The monomial map `p` commutes with the mutations of the feed tori on points with values in
a semifield. -/
theorem monomialPoint_mutateAPoint (g : RationalFeed J) (k : J) (a : J → P) :
    monomialPoint (ClusterTransformation.mutation g k) (mutateAPoint g k a) =
      mutateXPoint g k (monomialPoint g a) := by
  classical
  cases nonempty_fintype J
  set Mp : P := ∏ j, a j ^ (g.ε k j).toNat with hMp
  set Mm : P := ∏ j, a j ^ (-g.ε k j).toNat with hMm
  have hk : ∏ j, a j ^ g.ε k j = Mp * Mm⁻¹ := by
    rw [hMp, hMm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg,
      Int.toNat_sub_toNat_neg]
  funext i
  simp only [monomialPoint, mutateXPoint, finprod_eq_prod_of_fintype]
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mutation_ε_eq_neg g (Or.inl rfl), zpow_neg]
    by_cases hj : j = i
    · subst hj
      rw [ε_self_eq_zero, zpow_zero, zpow_zero]
    · rw [mutateAPoint, Function.update_of_ne hj]
  · rw [if_neg hi, hk]
    have hsplit : ∀ c : J → ℕ, c k = 0 →
        (∀ j, j ≠ k →
          (ClusterTransformation.mutation g k).ε i j = g.ε i j + g.ε i k * c j) →
        ∏ j, mutateAPoint g k a j ^ (ClusterTransformation.mutation g k).ε i j =
          (∏ j, a j ^ g.ε i j) * ((∏ j, a j ^ c j) ^ g.ε i k * (Mp + Mm) ^ (-g.ε i k)) := by
      intro c hck hc
      have h1 : ∀ j, mutateAPoint g k a j ^ (ClusterTransformation.mutation g k).ε i j =
          a j ^ g.ε i j *
            ((a j ^ c j) ^ g.ε i k *
              (Pi.mulSingle k ((Mp + Mm) ^ (-g.ε i k)) : J → P) j) := by
        intro j
        by_cases hj : j = k
        · subst hj
          rw [mutateAPoint, Function.update_self, Pi.mulSingle_eq_same,
            mutation_ε_eq_neg g (Or.inr rfl), hck, pow_zero, one_zpow, one_mul]
          simp only [finprod_eq_prod_of_fintype]
          rw [← hMp, ← hMm, mul_zpow, inv_zpow', neg_neg]
        · rw [mutateAPoint, Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, mul_one,
            hc j hj, zpow_add, ← zpow_natCast, ← zpow_mul, mul_comm (c j : ℤ)]
      have h2 : ∏ j, (Pi.mulSingle k ((Mp + Mm) ^ (-g.ε i k)) : J → P) j =
          (Mp + Mm) ^ (-g.ε i k) := by
        rw [Finset.prod_eq_single k (fun j _ hj => Pi.mulSingle_eq_of_ne hj _)
          fun h => (h (Finset.mem_univ k)).elim, Pi.mulSingle_eq_same]
      rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_zpow, h2]
    rcases lt_trichotomy (g.ε i k) 0 with h | h | h
    · rw [hsplit (fun j => (-g.ε k j).toNat) (by rw [ε_self_eq_zero]; rfl)
        fun j hj => mutation_ε_add_toNat_neg g hi hj h.le]
      congr 1
      have h1 : 1 + Mp * Mm⁻¹ = (Mp + Mm) * Mm⁻¹ := by
        rw [CoefficientSemifield.add_mul, mul_inv_cancel, add_comm]
      rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, ← hMm, h1, mul_zpow, inv_zpow',
        neg_neg, mul_comm]
    · rw [hsplit (fun j => (g.ε k j).toNat) (by rw [ε_self_eq_zero]; rfl)
        fun j hj => mutation_ε_add_toNat g hi hj h.ge]
      rw [h]
      simp
    · rw [hsplit (fun j => (g.ε k j).toNat) (by rw [ε_self_eq_zero]; rfl)
        fun j hj => mutation_ε_add_toNat g hi hj h.le]
      congr 1
      have h1 : 1 + Mm * Mp⁻¹ = (Mp + Mm) * Mp⁻¹ := by
        rw [CoefficientSemifield.add_mul, mul_inv_cancel]
      rw [Int.sign_eq_one_of_pos h, zpow_neg_one, mul_inv_rev, inv_inv, ← hMp, h1,
        mul_zpow, inv_zpow', neg_neg, mul_comm]

/-- The monomial map `p` commutes with the relabellings of the feed tori. -/
theorem monomialPoint_relabel {J' : Type*} [Finite J'] {g : RationalFeed J}
    {g' : RationalFeed J'} {σ : J ≃ J'} (h : ClusterTransformation.IsRelabelling σ g g')
    (a : J → P) : monomialPoint g' (a ∘ σ.symm) = monomialPoint g a ∘ σ.symm := by
  funext i
  simp only [monomialPoint, Function.comp_apply]
  rw [← finprod_comp_equiv σ]
  refine finprod_congr fun j => ?_
  rw [Equiv.symm_apply_apply, ← h.1 (σ.symm i) j, Equiv.apply_symm_apply]

end Commute

section Map

variable {I : Type u} [Finite I] {f g : RationalFeed I} {P : Type v} [CoefficientSemifield P]

/-- The monomial map `p` commutes with the bijections of the sets of points of the feed tori
given by a feed cluster transformation. -/
theorem monomialPoint_aPointEquiv {P : Type v} [CoefficientSemifield P] {J : Type u} [Finite J]
    {g : RationalFeed J} (c : ClusterTransformation f g) (a : I → P) :
    monomialPoint g (c.aPointEquiv P a) = c.xPointEquiv P (monomialPoint f a) := by
  induction c with
  | nil => rfl
  | mutate c k ih =>
    change monomialPoint _ (mutateAPoint _ k (c.aPointEquiv P a)) =
      mutateXPoint _ k (c.xPointEquiv P (monomialPoint f a))
    rw [monomialPoint_mutateAPoint, ih]
  | relabel c σ h ih =>
    change monomialPoint _ (c.aPointEquiv P a ∘ σ.symm) =
      c.xPointEquiv P (monomialPoint f a) ∘ σ.symm
    rw [monomialPoint_relabel h, ih]

/-- On the torus of the feed itself the map `p` is the monomial map of the feed. -/
theorem pointMap_aPoint_nil (a : I → P) :
    pointMap f P ((nil (f := f)).aPoint a) = (nil (f := f)).xPoint (monomialPoint f a) :=
  rfl

/-- On the torus at the end of every feed cluster transformation the map `p` is the monomial
map of the feed there: the map `p` is compatible with the cluster transformations. -/
theorem pointMap_aPoint (c : ClusterTransformation f g) (a : I → P) :
    pointMap f P (c.aPoint a) = c.xPoint (monomialPoint g a) := by
  change (nil (f := f)).xPoint (monomialPoint f ((c.aPointEquiv P).symm a)) = _
  refine (xPoint_eq_xPoint_iff nil c _ _).2 ?_
  change c.xPointEquiv P (monomialPoint f ((c.aPointEquiv P).symm a)) = _
  rw [← monomialPoint_aPointEquiv, Equiv.apply_symm_apply]

/-- The map `p` read in the torus of a mutated feed: the monomial map of the mutated feed,
applied to the mutated point, gives the same point of `X(P)`. -/
theorem xPoint_monomialPoint_mutate (c : ClusterTransformation f g) (k : I) (a : I → P) :
    (c.mutate k).xPoint (monomialPoint (mutation g k) (mutateAPoint g k a)) =
      c.xPoint (monomialPoint g a) := by
  rw [← pointMap_aPoint, ← pointMap_aPoint, aPoint_mutate]

end Map

section Values

/-- Value: in the tropical semifield of the integers the monomial map of the feed of type `B₂`
carries `(2, 5)` to `(1 * 5, -2 * 2) = (5, -4)`. -/
theorem monomialPoint_typeB2 :
    monomialPoint typeB2 ![maxPlus (2 : ℤ), maxPlus 5] = ![maxPlus 5, maxPlus (-4)] := by
  rw [maxPlus_pair]
  funext i
  rw [monomialPoint_maxPlus]
  fin_cases i <;> simp [typeB2, Fin.sum_univ_two]

/-- Value: the map `p` carries the tropical integer point `(2, 5)` of the torus of the feed of
type `B₂` to the point `(5, -4)` of the torus of the feed. -/
theorem pointMap_typeB2 :
    pointMap typeB2 (Tropical ℤᵒᵈ) ((nil (f := typeB2)).aPoint ![maxPlus 2, maxPlus 5]) =
      (nil (f := typeB2)).xPoint ![maxPlus 5, maxPlus (-4)] := by
  rw [pointMap_aPoint, monomialPoint_typeB2]

/-- Value: the same point is the point `(3, 5)` of the torus of the mutated feed, whose
exchange matrix is `!![0, -1; 2, 0]`, and the map `p` carries it to the point
`(-1 * 5, 2 * 3) = (-5, 6)` of the torus of the mutated feed; this is the point `(5, -4)` of
the torus of the feed. -/
theorem pointMap_typeB2_mutate_zero :
    pointMap typeB2 (Tropical ℤᵒᵈ)
        (((nil (f := typeB2)).mutate 0).aPoint ![maxPlus 3, maxPlus 5]) =
      ((nil (f := typeB2)).mutate 0).xPoint ![maxPlus (-5), maxPlus 6] ∧
    ((nil (f := typeB2)).mutate 0).xPoint ![maxPlus (-5 : ℤ), maxPlus 6] =
      (nil (f := typeB2)).xPoint ![maxPlus 5, maxPlus (-4)] := by
  have h0 : monomialPoint (mutation typeB2 0) (fun j => maxPlus (![(3 : ℤ), 5] j)) 0 =
      maxPlus (-5) := by
    rw [monomialPoint_maxPlus, Fin.sum_univ_two, ε_self_eq_zero,
      mutation_ε_eq_neg typeB2 (Or.inl rfl)]
    simp [typeB2]
  have h1 : monomialPoint (mutation typeB2 0) (fun j => maxPlus (![(3 : ℤ), 5] j)) 1 =
      maxPlus 6 := by
    rw [monomialPoint_maxPlus, Fin.sum_univ_two, ε_self_eq_zero,
      mutation_ε_eq_neg typeB2 (Or.inr rfl)]
    simp [typeB2]
  have h : monomialPoint (mutation typeB2 0) ![maxPlus (3 : ℤ), maxPlus 5] =
      ![maxPlus (-5), maxPlus 6] := by
    rw [maxPlus_pair]
    funext i
    fin_cases i
    exacts [h0, h1]
  refine ⟨by rw [pointMap_aPoint, h], ?_⟩
  rw [← h, ← mutateAPoint_typeB2_zero, xPoint_monomialPoint_mutate, monomialPoint_typeB2]

/-- The feed of type `A₁`, with exchange matrix `0`: the map `p` is constant. -/
theorem pointMap_typeA1 (P : Type*) [CoefficientSemifield P] (q : aPoints typeA1 P) :
    pointMap typeA1 P q = (nil (f := typeA1)).xPoint 1 := by
  obtain ⟨a, rfl⟩ := (bijective_aPoint (nil (f := typeA1))).2 q
  rw [pointMap_aPoint, monomialPoint_of_ε_eq_zero typeA1 rfl]

/-- The feed of type `A₁`: the map `p` is not injective on the tropical integer points. -/
theorem not_injective_pointMap_typeA1 :
    ¬ Function.Injective (pointMap typeA1 (Tropical ℤᵒᵈ)) := fun h =>
  aPoint_typeA1_mutate_ne (h ((pointMap_typeA1 _ _).trans (pointMap_typeA1 _ _).symm))

/-- The feed of type `A₁`: the map `p` is not surjective on the tropical integer points. -/
theorem not_surjective_pointMap_typeA1 :
    ¬ Function.Surjective (pointMap typeA1 (Tropical ℤᵒᵈ)) := fun h => by
  obtain ⟨q, hq⟩ := h ((nil (f := typeA1)).xPoint ![maxPlus 1])
  rw [pointMap_typeA1] at hq
  have h0 := congrFun ((bijective_xPoint _).1 hq) 0
  exact absurd (maxPlus_injective (a₁ := (0 : ℤ)) (a₂ := 1) h0) (by decide)

/-- The feed of type `A₂`: in the torus of the feed the map `p` is `(a, b) ↦ (b, a⁻¹)`. -/
theorem monomialPoint_typeA2 {P : Type*} [CoefficientSemifield P] (a : Fin 2 → P) :
    monomialPoint typeA2 a = ![a 1, (a 0)⁻¹] := by
  funext i
  rw [monomialPoint_apply, Fin.prod_univ_two]
  fin_cases i <;> simp [typeA2]

/-- The feed of type `A₂`: the map `p` is bijective, for every semifield. -/
theorem bijective_pointMap_typeA2 (P : Type*) [CoefficientSemifield P] :
    Function.Bijective (pointMap typeA2 P) := by
  have h : pointMap typeA2 P ∘ (nil (f := typeA2)).aPoint =
      (nil (f := typeA2)).xPoint ∘ fun a : Fin 2 → P => ![a 1, (a 0)⁻¹] := by
    funext a
    simp only [Function.comp_apply, pointMap_aPoint, monomialPoint_typeA2]
  have hb : Function.Bijective fun a : Fin 2 → P => ![a 1, (a 0)⁻¹] := by
    refine ⟨fun a b hab => ?_, fun x => ⟨![(x 1)⁻¹, x 0], ?_⟩⟩
    · funext i
      fin_cases i
      · exact inv_injective (congrFun hab 1)
      · exact congrFun hab 0
    · funext i
      fin_cases i <;> simp
  have h2 := (bijective_xPoint (nil (f := typeA2)) (P := P)).comp hb
  rw [← h] at h2
  exact (Function.Bijective.of_comp_iff _ (bijective_aPoint nil)).1 h2

/-- The feed of type `B₂`: on the tropical integer points the map `p` is injective and is not
surjective; in the torus of the feed it is `(a, b) ↦ (b, -2 a)`, and `(0, 1)` is not a
value. -/
theorem pointMap_typeB2_injective_not_surjective :
    Function.Injective (pointMap typeB2 (Tropical ℤᵒᵈ)) ∧
      ¬ Function.Surjective (pointMap typeB2 (Tropical ℤᵒᵈ)) := by
  have key : ∀ a : Fin 2 → ℤ, monomialPoint typeB2 (fun j => maxPlus (a j)) =
      ![maxPlus (a 1), maxPlus (-2 * a 0)] := by
    intro a
    funext i
    rw [monomialPoint_maxPlus, Fin.sum_univ_two]
    fin_cases i <;> simp [typeB2]
  have hs : ∀ a : Fin 2 → Tropical ℤᵒᵈ, ∃ b : Fin 2 → ℤ, a = fun j => maxPlus (b j) := by
    intro a
    choose b hb using fun j => maxPlus_surjective (a j)
    exact ⟨b, funext fun j => (hb j).symm⟩
  refine ⟨fun p q hpq => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := (bijective_aPoint (nil (f := typeB2))).2 p
    obtain ⟨b, rfl⟩ := (bijective_aPoint (nil (f := typeB2))).2 q
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    rw [pointMap_aPoint, pointMap_aPoint, key, key] at hpq
    have h' := (bijective_xPoint _).1 hpq
    have h0 : a 1 = b 1 := maxPlus_injective (congrFun h' 0)
    have h1 : -2 * a 0 = -2 * b 0 := maxPlus_injective (congrFun h' 1)
    congr 1
    funext j
    fin_cases j
    · exact congrArg maxPlus (by simpa using h1)
    · exact congrArg maxPlus h0
  · obtain ⟨q, hq⟩ := h ((nil (f := typeB2)).xPoint ![maxPlus 0, maxPlus 1])
    obtain ⟨a, rfl⟩ := (bijective_aPoint (nil (f := typeB2))).2 q
    obtain ⟨a, rfl⟩ := hs a
    rw [pointMap_aPoint, key] at hq
    have h1 : -2 * a 0 = 1 := maxPlus_injective (congrFun ((bijective_xPoint _).1 hq) 1)
    omega

end Values

end Cluster.FeedPointMapSanity

namespace Cluster.FeedPositivePointsSanity

open RationalFeed RationalFeed.ensemblePoints RationalFeed.ClusterTransformation
  ClusterAlgebra FeedPointsSanity
  FeedPointMapSanity

open scoped Manifold ContDiff

universe u

section Link

variable {J : Type*} [Finite J]

/-- The positive real points are points over the field of real numbers: the mutation of the
feed `A`-tori on positive real points is the mutation of the feed `A`-tori on real points. -/
theorem coe_mutateAPoint (g : RationalFeed J) (k : J) (a : J → {x : ℝ // 0 < x}) (j : J) :
    ((mutateAPoint g k a j : {x : ℝ // 0 < x}) : ℝ) = mutateA g k (fun i => (a i : ℝ)) j := by
  classical
  cases nonempty_fintype J
  by_cases hj : j = k
  · subst hj
    simp only [mutateAPoint, mutateA, Function.update_self, finprod_eq_prod_of_fintype,
      Positive.val_mul, Positive.coe_inv, Positive.coe_add, coe_prod_positive, Positive.val_pow]
  · simp only [mutateAPoint, mutateA, Function.update_of_ne hj]

/-- The mutation of the feed `X`-tori on positive real points is the mutation of the feed
`X`-tori on real points. -/
theorem coe_mutateXPoint (g : RationalFeed J) (k : J) (x : J → {x : ℝ // 0 < x}) (j : J) :
    ((mutateXPoint g k x j : {x : ℝ // 0 < x}) : ℝ) = mutateX g k (fun i => (x i : ℝ)) j := by
  by_cases hj : j = k
  · subst hj
    simp only [mutateXPoint, mutateX, if_true, Positive.coe_inv]
  · simp only [mutateXPoint, mutateX, if_neg hj, Positive.val_mul, Positive.coe_zpow,
      Positive.coe_add, Positive.val_one]

end Link

section Charts

variable {I : Type u} [Fintype I] {f g : RationalFeed I}

/-- The value of `α`: the logarithms of the coordinates in the torus of its feed cluster
transformation. -/
theorem aLogChart_aPoint (c : ClusterTransformation f g) (a : I → {x : ℝ // 0 < x}) (i : I) :
    c.aLogChart (c.aPoint a) i = Real.log (a i) := by
  change Real.log (c.aPointEquiv {x : ℝ // 0 < x} ((c.aPointEquiv _).symm a) i) = _
  rw [Equiv.apply_symm_apply]

/-- The value of `β`: the logarithms of the coordinates in the torus of its feed cluster
transformation. -/
theorem xLogChart_xPoint (c : ClusterTransformation f g) (x : I → {x : ℝ // 0 < x}) (i : I) :
    c.xLogChart (c.xPoint x) i = Real.log (x i) := by
  change Real.log (c.xPointEquiv {x : ℝ // 0 < x} ((c.xPointEquiv _).symm x) i) = _
  rw [Equiv.apply_symm_apply]

/-- The inverse of `α` carries `y` to the point with the coordinates `exp (y j)` in the torus
of its feed cluster transformation. -/
theorem aLogChart_symm (c : ClusterTransformation f g) (y : I → ℝ) :
    c.aLogChart.symm y = c.aPoint ((logCoordinates I).symm y) :=
  rfl

/-- The inverse of `β` carries `y` to the point with the coordinates `exp (y j)` in the torus
of its feed cluster transformation. -/
theorem xLogChart_symm (c : ClusterTransformation f g) (y : I → ℝ) :
    c.xLogChart.symm y = c.xPoint ((logCoordinates I).symm y) :=
  rfl

/-- The change of the coordinates `α` from a torus to its mutation, at the direction:
`y_k' = log (exp (∑_j [ε_kj]_+ y_j) + exp (∑_j [-ε_kj]_+ y_j)) - y_k`. -/
theorem aLogChart_mutate_self (c : ClusterTransformation f g) (k : I) (y : I → ℝ) :
    (c.mutate k).aLogChart (c.aLogChart.symm y) k =
      Real.log (Real.exp (∑ j, (g.ε k j).toNat * y j) +
        Real.exp (∑ j, (-g.ε k j).toNat * y j)) - y k := by
  have e : ∀ n : I → ℕ, ∏ j, Real.exp (y j) ^ n j = Real.exp (∑ j, n j * y j) := fun n => by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by rw [← Real.exp_nat_mul]
  rw [aLogChart_symm, ← aPoint_mutate c k, aLogChart_aPoint, mutateAPoint_self]
  simp only [Positive.val_mul, Positive.coe_inv, Positive.coe_add, coe_prod_positive,
    Positive.val_pow, coe_logCoordinates_symm_apply]
  rw [Real.log_mul (inv_ne_zero (Real.exp_pos _).ne') (by positivity), Real.log_inv,
    Real.log_exp, e, e]
  ring

/-- The change of the coordinates `α` from a torus to its mutation, off the direction:
`y_j' = y_j`. -/
theorem aLogChart_mutate_of_ne (c : ClusterTransformation f g) {k j : I} (h : j ≠ k)
    (y : I → ℝ) : (c.mutate k).aLogChart (c.aLogChart.symm y) j = y j := by
  rw [aLogChart_symm, ← aPoint_mutate c k, aLogChart_aPoint, mutateAPoint_of_ne g h,
    coe_logCoordinates_symm_apply, Real.log_exp]

/-- The change of the coordinates `β` from a torus to its mutation, at the direction:
`y_k' = -y_k`. -/
theorem xLogChart_mutate_self (c : ClusterTransformation f g) (k : I) (y : I → ℝ) :
    (c.mutate k).xLogChart (c.xLogChart.symm y) k = -y k := by
  rw [xLogChart_symm, ← xPoint_mutate c k, xLogChart_xPoint, mutateXPoint_self,
    Positive.coe_inv, coe_logCoordinates_symm_apply, Real.log_inv, Real.log_exp]

/-- The change of the coordinates `β` from a torus to its mutation, off the direction:
`y_j' = y_j + [ε_jk]_+ y_k - ε_jk log (1 + exp y_k)`. -/
theorem xLogChart_mutate_of_ne (c : ClusterTransformation f g) {k j : I} (h : j ≠ k)
    (y : I → ℝ) :
    (c.mutate k).xLogChart (c.xLogChart.symm y) j =
      y j + (g.ε j k).toNat * y k - g.ε j k * Real.log (1 + Real.exp (y k)) := by
  rw [xLogChart_symm, ← xPoint_mutate c k, xLogChart_xPoint, mutateXPoint_of_ne g h]
  simp only [Positive.val_mul, Positive.val_pow, Positive.coe_zpow, Positive.coe_add,
    Positive.val_one, coe_logCoordinates_symm_apply]
  rw [Real.log_mul (by positivity) (zpow_ne_zero _ (by positivity)),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_zpow, Real.log_pow,
    Real.log_exp, Real.log_exp]
  push_cast
  ring

/-- The changes of the coordinates `α` between any two tori are smooth maps of `ℝ^I`: the
smooth structure of `A(ℝ>0)` does not depend on the torus. -/
theorem contDiff_aLogChart_comp_symm {g' : RationalFeed I} (c : ClusterTransformation f g)
    (c' : ClusterTransformation f g') : ContDiff ℝ ∞ (c'.aLogChart ∘ c.aLogChart.symm) :=
  (c.aLogChart.symm.trans c'.aLogChart).contDiff

/-- The changes of the coordinates `β` between any two tori are smooth maps of `ℝ^I`: the
smooth structure of `X(ℝ>0)` does not depend on the torus. -/
theorem contDiff_xLogChart_comp_symm {g' : RationalFeed I} (c : ClusterTransformation f g)
    (c' : ClusterTransformation f g') : ContDiff ℝ ∞ (c'.xLogChart ∘ c.xLogChart.symm) :=
  (c.xLogChart.symm.trans c'.xLogChart).contDiff

/-- The sets `A(ℝ>0)` and `X(ℝ>0)` are smooth real manifolds, homeomorphic to `ℝ^I`. -/
theorem isManifold_points (f : RationalFeed I) :
    IsManifold 𝓘(ℝ, I → ℝ) ∞ (aPoints f {x : ℝ // 0 < x}) ∧
      IsManifold 𝓘(ℝ, I → ℝ) ∞ (xPoints f {x : ℝ // 0 < x}) ∧
      Nonempty (aPoints f {x : ℝ // 0 < x} ≃ₜ (I → ℝ)) ∧
      Nonempty (xPoints f {x : ℝ // 0 < x} ≃ₜ (I → ℝ)) :=
  ⟨inferInstance, inferInstance, ⟨(nil (f := f)).aLogChart.toHomeomorph⟩,
    ⟨(nil (f := f)).xLogChart.toHomeomorph⟩⟩

/-- In the coordinates `α` and `β` of the torus of any feed cluster transformation the map `p`
is the linear map of the exchange matrix of the feed of the torus. -/
theorem xLogChart_pointMap (c : ClusterTransformation f g) (y : I → ℝ) (i : I) :
    c.xLogChart (pointMap f {x : ℝ // 0 < x} (c.aLogChart.symm y)) i = ∑ j, g.ε i j * y j := by
  rw [aLogChart_symm, pointMap_aPoint, xLogChart_xPoint, monomialPoint_apply,
    coe_prod_positive, Real.log_prod fun j _ => ((logCoordinates I).symm y j ^ g.ε i j).2.ne']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Positive.coe_zpow, Real.log_zpow, coe_logCoordinates_symm_apply, Real.log_exp]

/-- The map `p : A(ℝ>0) → X(ℝ>0)` is a smooth map of manifolds. -/
theorem contMDiff_pointMap (f : RationalFeed I) :
    ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ (pointMap f {x : ℝ // 0 < x}) := by
  have h : pointMap f {x : ℝ // 0 < x} = (nil (f := f)).xLogChart.symm ∘
      (fun (y : I → ℝ) (i : I) => ∑ j, f.ε i j * y j) ∘ (nil (f := f)).aLogChart := by
    funext q
    rw [Function.comp_apply, Function.comp_apply,
      ← (nil (f := f)).xLogChart.symm_apply_apply (pointMap f {x : ℝ // 0 < x} q)]
    congr 1
    funext i
    have hi := xLogChart_pointMap (nil (f := f)) ((nil (f := f)).aLogChart q) i
    rwa [Diffeomorph.symm_apply_apply] at hi
  have hL : ContDiff ℝ ∞ fun (y : I → ℝ) (i : I) => ∑ j, (f.ε i j : ℝ) * y j := by
    fun_prop
  rw [h]
  exact (nil (f := f)).xLogChart.symm.contMDiff.comp
    (hL.contMDiff.comp (nil (f := f)).aLogChart.contMDiff)

end Charts

section Values

/-- A value of `α` for the feed of type `B₂`: the point with the coordinates `(2, 5)` in the
torus of the feed is carried by the `α` of the feed to `(log 2, log 5)`. -/
theorem aLogChart_typeB2_nil :
    (nil (f := typeB2)).aLogChart
      ((nil (f := typeB2)).aPoint ![⟨2, two_pos⟩, ⟨5, by norm_num⟩]) =
      ![Real.log 2, Real.log 5] := by
  funext i
  rw [aLogChart_aPoint]
  fin_cases i <;> rfl

/-- A value of `β` for the feed of type `B₂`: the point with the coordinates `(2, 5)` in the
torus of the feed is carried by the `β` of the feed to `(log 2, log 5)`. -/
theorem xLogChart_typeB2_nil :
    (nil (f := typeB2)).xLogChart
      ((nil (f := typeB2)).xPoint ![⟨2, two_pos⟩, ⟨5, by norm_num⟩]) =
      ![Real.log 2, Real.log 5] := by
  funext i
  rw [xLogChart_xPoint]
  fin_cases i <;> rfl

/-- A value of `α` for the feed of type `B₂`: the point with the coordinates `(2, 5)` in the
torus of the feed has the coordinates `((5 + 1) / 2, 5) = (3, 5)` in the torus of the mutation
in the direction `0`. -/
theorem aLogChart_typeB2 :
    ((nil (f := typeB2)).mutate 0).aLogChart
      ((nil (f := typeB2)).aLogChart.symm ![Real.log 2, Real.log 5]) =
      ![Real.log 3, Real.log 5] := by
  funext i
  fin_cases i
  · change ((nil (f := typeB2)).mutate 0).aLogChart _ 0 = Real.log 3
    rw [aLogChart_mutate_self, show (3 : ℝ) = (5 + 1) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    simp [typeB2, Fin.sum_univ_two, Real.exp_log]
  · exact aLogChart_mutate_of_ne nil (by decide) _

/-- A value of `β` for the feed of type `B₂`: the point with the coordinates `(2, 5)` in the
torus of the feed has the coordinates `(1 / 2, 5 (1 + 2) ^ 2) = (1 / 2, 45)` in the torus of
the mutation in the direction `0`. -/
theorem xLogChart_typeB2 :
    ((nil (f := typeB2)).mutate 0).xLogChart
      ((nil (f := typeB2)).xLogChart.symm ![Real.log 2, Real.log 5]) =
      ![-Real.log 2, Real.log 45] := by
  funext i
  fin_cases i
  · exact xLogChart_mutate_self nil 0 _
  · change ((nil (f := typeB2)).mutate 0).xLogChart _ 1 = Real.log 45
    rw [xLogChart_mutate_of_ne nil (by decide), show (45 : ℝ) = 5 * (1 + 2) ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    simp [typeB2, Real.exp_log]

/-- The values of `α` for the feed of type `A₁`: the mutation carries the coordinate `a` to
`2 / a`, so the coordinate `y` of `α` to `log 2 - y`. -/
theorem aLogChart_typeA1 (y : Fin 1 → ℝ) :
    ((nil (f := typeA1)).mutate 0).aLogChart ((nil (f := typeA1)).aLogChart.symm y) 0 =
      Real.log 2 - y 0 := by
  rw [aLogChart_mutate_self]
  simp [typeA1, one_add_one_eq_two]

/-- The values of `β` for the feed of type `A₁`: the mutation carries the coordinate `x` to
`1 / x`, so the coordinate `y` of `β` to `-y`. -/
theorem xLogChart_typeA1 (y : Fin 1 → ℝ) :
    ((nil (f := typeA1)).mutate 0).xLogChart ((nil (f := typeA1)).xLogChart.symm y) 0 = -y 0 :=
  xLogChart_mutate_self nil 0 y

/-- The `α` of the tori of two feeds are different maps: for the feed of type `A₁` the `α` of
the torus of the mutation is not the `α` of the torus of the feed. -/
theorem aLogChart_typeA1_ne :
    ((nil (f := typeA1)).mutate 0).aLogChart ≠ (nil (f := typeA1)).aLogChart := by
  intro h
  have h0 := aLogChart_typeA1 0
  rw [h, Diffeomorph.apply_symm_apply, Pi.zero_apply, sub_zero] at h0
  exact (Real.log_pos one_lt_two).ne h0

/-- The `β` of the tori of two feeds are different maps: for the feed of type `A₁` the `β` of
the torus of the mutation is not the `β` of the torus of the feed. -/
theorem xLogChart_typeA1_ne :
    ((nil (f := typeA1)).mutate 0).xLogChart ≠ (nil (f := typeA1)).xLogChart := by
  intro h
  have h0 := xLogChart_typeA1 1
  rw [h, Diffeomorph.apply_symm_apply, Pi.one_apply] at h0
  norm_num at h0

/-- Without the logarithm the coordinates do not give a bijection with `ℝ^I`: the coordinate
of the torus of the feed of type `A₁` does not take the value `0` on `A(ℝ>0)`. -/
theorem not_surjective_coe_aChart :
    ¬ Function.Surjective fun (q : aPoints typeA1 {x : ℝ // 0 < x}) (i : Fin 1) =>
      ((nil (f := typeA1)).aChart {x : ℝ // 0 < x} q i : ℝ) := by
  intro h
  obtain ⟨q, hq⟩ := h 0
  exact ((nil (f := typeA1)).aChart {x : ℝ // 0 < x} q 0).2.ne' (congrFun hq 0)

/-- The map `p` for the feed of type `B₂` in the coordinates `α` and `β` of the torus of the
feed: the linear map of the exchange matrix, `(y₀, y₁) ↦ (y₁, -2 y₀)`. -/
theorem xLogChart_pointMap_typeB2 (y : Fin 2 → ℝ) :
    (nil (f := typeB2)).xLogChart
      (pointMap typeB2 {x : ℝ // 0 < x} ((nil (f := typeB2)).aLogChart.symm y)) =
      ![y 1, -2 * y 0] := by
  funext i
  rw [xLogChart_pointMap]
  fin_cases i <;> simp [typeB2, Fin.sum_univ_two]

end Values

end Cluster.FeedPositivePointsSanity

namespace Cluster.EnsemblePointsSanity

open RationalFeed RationalFeed.ensemblePoints RationalFeed.ClusterTransformation
  ClusterAlgebra FeedPointsSanity FeedPointMapSanity FeedPositivePointsSanity

open scoped Manifold ContDiff

universe u

section Components

variable {I : Type u} [Fintype I] {f g : RationalFeed I}

/-- The diffeomorphism `α` of a feed reached from `f`: the point of `A(ℝ>0)` with the
coordinates `a` in the torus of that feed goes to the logarithms `log A_k` of `a`. -/
theorem alpha_aPoint (c : ClusterTransformation f g) (a : I → {x : ℝ // 0 < x}) (k : I) :
    ((ensemblePoints f).1 g c).1 (c.aPoint a) k = Real.log (a k) :=
  aLogChart_aPoint c a k

/-- The diffeomorphism `β` of a feed reached from `f`: the point of `X(ℝ>0)` with the
coordinates `x` in the torus of that feed goes to the logarithms `log X_k` of `x`. -/
theorem beta_xPoint (c : ClusterTransformation f g) (x : I → {x : ℝ // 0 < x}) (k : I) :
    ((ensemblePoints f).1 g c).2 (c.xPoint x) k = Real.log (x k) :=
  xLogChart_xPoint c x k

/-- The inverse of `α` carries `y` to the point with the coordinates `exp (y k)`. -/
theorem alpha_symm (c : ClusterTransformation f g) (y : I → ℝ) :
    ((ensemblePoints f).1 g c).1.symm y = c.aPoint fun k => ⟨Real.exp (y k), Real.exp_pos _⟩ :=
  rfl

/-- The inverse of `β` carries `y` to the point with the coordinates `exp (y k)`. -/
theorem beta_symm (c : ClusterTransformation f g) (y : I → ℝ) :
    ((ensemblePoints f).1 g c).2.symm y = c.xPoint fun k => ⟨Real.exp (y k), Real.exp_pos _⟩ :=
  rfl

/-- From the torus of a feed to the torus of its mutation in the direction `k` the coordinate
`k` of `α` changes by `y_k' = log (exp (∑_j [ε_kj]_+ y_j) + exp (∑_j [-ε_kj]_+ y_j)) - y_k`: the
exchange relation `A_k A_k' = ∏_{ε_kj > 0} A_j ^ ε_kj + ∏_{ε_kj < 0} A_j ^ (-ε_kj)`. -/
theorem alpha_mutate_self (c : ClusterTransformation f g) (k : I) (y : I → ℝ) :
    ((ensemblePoints f).1 _ (c.mutate k)).1 (((ensemblePoints f).1 g c).1.symm y) k =
      Real.log (Real.exp (∑ j, (g.ε k j).toNat * y j) +
        Real.exp (∑ j, (-g.ε k j).toNat * y j)) - y k :=
  aLogChart_mutate_self c k y

/-- From the torus of a feed to the torus of its mutation in the direction `k` the other
coordinates of `α` do not change. -/
theorem alpha_mutate_of_ne (c : ClusterTransformation f g) {k j : I} (h : j ≠ k) (y : I → ℝ) :
    ((ensemblePoints f).1 _ (c.mutate k)).1 (((ensemblePoints f).1 g c).1.symm y) j = y j :=
  aLogChart_mutate_of_ne c h y

/-- From the torus of a feed to the torus of its mutation in the direction `k` the coordinate
`k` of `β` changes sign: `X_k' = X_k⁻¹`. -/
theorem beta_mutate_self (c : ClusterTransformation f g) (k : I) (y : I → ℝ) :
    ((ensemblePoints f).1 _ (c.mutate k)).2 (((ensemblePoints f).1 g c).2.symm y) k = -y k :=
  xLogChart_mutate_self c k y

/-- From the torus of a feed to the torus of its mutation in the direction `k` the other
coordinates of `β` change by `y_j' = y_j + [ε_jk]_+ y_k - ε_jk log (1 + exp y_k)`: the formula
`X_j' = X_j X_k ^ [ε_jk]_+ (1 + X_k) ^ (-ε_jk)`. -/
theorem beta_mutate_of_ne (c : ClusterTransformation f g) {k j : I} (h : j ≠ k) (y : I → ℝ) :
    ((ensemblePoints f).1 _ (c.mutate k)).2 (((ensemblePoints f).1 g c).2.symm y) j =
      y j + (g.ε j k).toNat * y k - g.ε j k * Real.log (1 + Real.exp (y k)) :=
  xLogChart_mutate_of_ne c h y

/-- The map `p` on the positive real points: in the torus of every feed reached from `f` it is
the monomial map `p^* X_i = ∏_j A_j ^ ε_ij` of that feed. -/
theorem map_aPoint (c : ClusterTransformation f g) (a : I → {x : ℝ // 0 < x}) :
    (ensemblePoints f).2.1 (c.aPoint a) = c.xPoint fun i => ∏ j, a j ^ g.ε i j := by
  change pointMap f _ (c.aPoint a) = _
  rw [pointMap_aPoint]
  exact congrArg c.xPoint (funext fun i => monomialPoint_apply g a i)

/-- The map `p` on the tropical points: in the torus of every feed reached from `f` it is the
linear map `a ↦ (∑_j ε_ij a_j)_i` of the exchange matrix of that feed. -/
theorem tropical_map_aPoint (𝔸 : Type) [AddCommGroup 𝔸] [LinearOrder 𝔸] [IsOrderedAddMonoid 𝔸]
    (c : ClusterTransformation f g) (a : I → 𝔸) :
    (ensemblePoints f).2.2 𝔸 (c.aPoint fun j => maxPlus (a j)) =
      c.xPoint fun i => maxPlus (∑ j, g.ε i j • a j) := by
  change pointMap f _ (c.aPoint _) = _
  rw [pointMap_aPoint]
  exact congrArg c.xPoint (funext fun i => monomialPoint_maxPlus g a i)

/-- In the coordinates `α` and `β` of the torus of any feed reached from `f` the map `p` is
the linear map of the exchange matrix of that feed. -/
theorem beta_map_alpha_symm (c : ClusterTransformation f g) (y : I → ℝ) (i : I) :
    ((ensemblePoints f).1 g c).2 ((ensemblePoints f).2.1 (((ensemblePoints f).1 g c).1.symm y)) i
      = ∑ j, g.ε i j * y j :=
  xLogChart_pointMap c y i

/-- The map `p` on the positive real points is a smooth map of manifolds. -/
theorem contMDiff_map (f : RationalFeed I) :
    ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ (ensemblePoints f).2.1 :=
  contMDiff_pointMap f

end Components

section Values

/-- The feed of type `B₂`, exchange matrix `!![0, 1; -2, 0]`: the point with the coordinates
`(2, 5)` in the torus of the feed is carried by the `α` of the feed to `(log 2, log 5)` and by
the `α` of the mutation in the direction `0` to `(log 3, log 5)`, as `(5 + 1) / 2 = 3`. -/
theorem alpha_typeB2 :
    ((ensemblePoints typeB2).1 _ nil).1 (nil.aPoint ![⟨2, two_pos⟩, ⟨5, by norm_num⟩]) =
        ![Real.log 2, Real.log 5] ∧
      ((ensemblePoints typeB2).1 _ (nil.mutate 0)).1
        (nil.aPoint ![⟨2, two_pos⟩, ⟨5, by norm_num⟩]) = ![Real.log 3, Real.log 5] := by
  refine ⟨aLogChart_typeB2_nil, ?_⟩
  have h := aLogChart_typeB2
  rw [← aLogChart_typeB2_nil, Diffeomorph.symm_apply_apply] at h
  exact h

/-- The feed of type `B₂`: the point with the coordinates `(2, 5)` in the torus of the feed is
carried by the `β` of the feed to `(log 2, log 5)` and by the `β` of the mutation in the
direction `0` to `(-log 2, log 45)`, as `5 (1 + 2) ^ 2 = 45`. -/
theorem beta_typeB2 :
    ((ensemblePoints typeB2).1 _ nil).2 (nil.xPoint ![⟨2, two_pos⟩, ⟨5, by norm_num⟩]) =
        ![Real.log 2, Real.log 5] ∧
      ((ensemblePoints typeB2).1 _ (nil.mutate 0)).2
        (nil.xPoint ![⟨2, two_pos⟩, ⟨5, by norm_num⟩]) = ![-Real.log 2, Real.log 45] := by
  refine ⟨xLogChart_typeB2_nil, ?_⟩
  have h := xLogChart_typeB2
  rw [← xLogChart_typeB2_nil, Diffeomorph.symm_apply_apply] at h
  exact h

/-- The feed of type `B₂`: in the coordinates `α` and `β` of the torus of the feed the map `p`
is `(y₀, y₁) ↦ (y₁, -2 y₀)`, by the rows `(0, 1)` and `(-2, 0)` of the exchange matrix. -/
theorem beta_map_alpha_symm_typeB2 (y : Fin 2 → ℝ) :
    ((ensemblePoints typeB2).1 _ nil).2
        ((ensemblePoints typeB2).2.1 (((ensemblePoints typeB2).1 _ nil).1.symm y)) =
      ![y 1, -2 * y 0] :=
  xLogChart_pointMap_typeB2 y

/-- The feed of type `B₂`: the map `p` carries the tropical integer point `(2, 5)` of the torus
of the feed to the point `(5, -4)`; it is injective and not surjective on the tropical integer
points. -/
theorem tropical_map_typeB2 :
    (ensemblePoints typeB2).2.2 ℤ (nil.aPoint ![maxPlus 2, maxPlus 5]) =
        nil.xPoint ![maxPlus 5, maxPlus (-4)] ∧
      Function.Injective ((ensemblePoints typeB2).2.2 ℤ) ∧
      ¬ Function.Surjective ((ensemblePoints typeB2).2.2 ℤ) :=
  ⟨pointMap_typeB2, pointMap_typeB2_injective_not_surjective⟩

/-- The feed of type `A₁`, exchange matrix `0`: the map `p` is constant on the positive real
points and on the tropical integer points, so it is not injective. -/
theorem not_injective_map_typeA1 :
    ¬ Function.Injective (ensemblePoints typeA1).2.1 ∧
      ¬ Function.Injective ((ensemblePoints typeA1).2.2 ℤ) := by
  refine ⟨fun h => ?_, not_injective_pointMap_typeA1⟩
  have h0 : ∀ q, (ensemblePoints typeA1).2.1 q = (nil (f := typeA1)).xPoint 1 :=
    pointMap_typeA1 _
  have h1 : (nil (f := typeA1)).aPoint (fun _ => (⟨1, one_pos⟩ : {x : ℝ // 0 < x})) =
      nil.aPoint fun _ => ⟨2, two_pos⟩ :=
    h ((h0 _).trans (h0 _).symm)
  have h2 := congrFun ((bijective_aPoint (nil (f := typeA1))).1 h1) 0
  exact absurd (congrArg Subtype.val h2) (by norm_num)

/-- The feed of type `A₂`: the map `p` is bijective on the positive real points and on the
tropical integer points. -/
theorem bijective_map_typeA2 :
    Function.Bijective (ensemblePoints typeA2).2.1 ∧
      Function.Bijective ((ensemblePoints typeA2).2.2 ℤ) :=
  ⟨bijective_pointMap_typeA2 _, bijective_pointMap_typeA2 _⟩

/-- The diffeomorphisms `α` and `β` depend on the feed: for the feed of type `A₁` those of the
mutated feed are not those of the feed itself. -/
theorem alpha_beta_typeA1_ne :
    ((ensemblePoints typeA1).1 _ (nil.mutate 0)).1 ≠ ((ensemblePoints typeA1).1 _ nil).1 ∧
      ((ensemblePoints typeA1).1 _ (nil.mutate 0)).2 ≠ ((ensemblePoints typeA1).1 _ nil).2 :=
  ⟨aLogChart_typeA1_ne, xLogChart_typeA1_ne⟩

end Values

end Cluster.EnsemblePointsSanity

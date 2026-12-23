import Canon.Cluster.FeedAVariety
import Canon.Cluster.SeedTorusMutation
import Canon.Lemmas.Cluster.FeedExamples
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the cluster `A`-variety of a feed

* The mutation of feed `A`-tori on coordinates: the exchange relation in the form of the
  source, the values for the feeds of the types `A₁`, `A₂` and `B₂`, the agreement with the
  mutation of seed `A`-tori `Cluster.CoordinateSeed.IsSeedTorusMap.aMutation`, and
  birationality: the mutation of the mutated feed in the same direction undoes the mutation.
* The birational maps of feed cluster transformations on coordinates: the formulas of the
  source for an elementary mutation, the mutations of the feeds of the types `A₂` and `B₂`, two
  mutations of the feed of type `A₃`, where the second exchange relation is that of the mutated
  feed, and a relabelling by a rotation.
* The generic point: the pullbacks of the coordinates along a feed cluster transformation are
  quotients of polynomials with positive values at the point `(1, …, 1)`, so they are not zero
  and no division by `0` occurs; a mutation and the mutation back give the same chart.
* The ring of regular functions: its elements are Laurent polynomials with integer coefficients
  in the coordinates of every feed `A`-torus; `1 / 2` and `1 / (1 + A_i)` are not regular; for a
  feed with exchange matrix `0` the functions `A_i` and `2 / A_i` are regular, and for the feed
  of type `A₁` the function `1 / A` is not, although it is regular on the first torus.
* The variety: it is affine with the ring of regular functions
  `Cluster.RationalFeed.clusterAVariety.regularFunctions`; for the feed on the empty set it is
  the spectrum of the integers, and for the feed of type `A₁` it is not.
* The regular functions on the variety as rational functions on the first torus: they are the
  Laurent polynomials in the coordinates of every torus; on the variety of type `A₁` the
  coordinates `A` and `A' = 2 / A` are regular with `A * A' = 2`, and `A` is not invertible:
  `1 / A`, `1 / 2` and `1 / (1 + A)` are not regular.
-/

namespace Cluster.FeedAVarietySanity

open RationalFeed RationalFeed.ClusterTransformation RationalFeed.clusterAVariety

universe u

section Exchange

variable {J : Type*} {K : Type*} [Field K]

/-- The new coordinate of the mutated point, with the products over the finite set of
indices. -/
theorem mutateA_self [Fintype J] (g : RationalFeed J) (k : J) (a : J → K) :
    mutateA g k a k =
      (a k)⁻¹ * (∏ j, a j ^ (g.ε k j).toNat + ∏ j, a j ^ (-g.ε k j).toNat) := by
  simp only [mutateA, Function.update_self, finprod_eq_prod_of_fintype]

/-- The mutation keeps the coordinates other than the one at the direction. -/
theorem mutateA_of_ne [Finite J] (g : RationalFeed J) {k j : J} (h : j ≠ k) (a : J → K) :
    mutateA g k a j = a j := by
  simp only [mutateA, Function.update_apply, if_neg h]

/-- The formula of the source: `μ_k^* A_k = A_k⁻¹ * (∏_{j : ε_kj > 0} A_j ^ ε_kj +
∏_{j : ε_kj < 0} A_j ^ (-ε_kj))`, with integer exponents and products over the indices `j`
with `ε_kj > 0` and with `ε_kj < 0`. -/
theorem mutateA_self_eq_filter [Fintype J] (g : RationalFeed J) (k : J) (a : J → K) :
    mutateA g k a k =
      (a k)⁻¹ * (∏ j ∈ Finset.univ.filter (fun j => 0 < g.ε k j), a j ^ g.ε k j +
        ∏ j ∈ Finset.univ.filter (fun j => g.ε k j < 0), a j ^ (-g.ε k j)) := by
  have key : ∀ (y : K) (n : ℤ), y ^ n.toNat = if 0 < n then y ^ n else 1 := fun y n => by
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  rw [mutateA_self, Finset.prod_filter, Finset.prod_filter]
  congr 2
  · exact Finset.prod_congr rfl fun j _ => key _ _
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [key]
    simp only [Left.neg_pos_iff]

/-- The exchange relation: the product of the old and the new coordinate at the direction is
the sum of the two monomials. -/
theorem mul_mutateA_self [Fintype J] (g : RationalFeed J) (k : J) (a : J → K) (hk : a k ≠ 0) :
    a k * mutateA g k a k = ∏ j, a j ^ (g.ε k j).toNat + ∏ j, a j ^ (-g.ε k j).toNat := by
  rw [mutateA_self, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- The diagonal entries of the exchange matrix of a feed vanish. -/
theorem ε_self [Finite J] (g : RationalFeed J) (k : J) : g.ε k k = 0 := by
  have h := g.skew k k
  have hd := (g.d_pos k).ne'
  field_simp at h
  have h2 : (g.ε k k : ℚ) = 0 := by linarith
  exact_mod_cast h2

/-- The row of the direction in the exchange matrix of the mutated feed is the opposite of the
row of the feed. -/
theorem mutation_ε_row [Finite J] (g : RationalFeed J) (k j : J) :
    (mutation g k).ε k j = -g.ε k j := by
  simp [mutation, mutationMatrix]

/-- Birationality: the mutation of the mutated feed in the same direction takes the mutated
point back, when the coordinate at the direction and the sum of the two monomials do not
vanish. -/
theorem mutateA_mutateA [Fintype J] (g : RationalFeed J) (k : J) (a : J → K) (hk : a k ≠ 0)
    (hs : ∏ j, a j ^ (g.ε k j).toNat + ∏ j, a j ^ (-g.ε k j).toNat ≠ 0) :
    mutateA (mutation g k) k (mutateA g k a) = a := by
  have key : ∀ e : J → ℤ, e k = 0 →
      ∏ j, mutateA g k a j ^ (e j).toNat = ∏ j, a j ^ (e j).toNat := fun e he => by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · rw [hj, he, Int.toNat_zero, pow_zero, pow_zero]
    · rw [mutateA_of_ne g hj]
  funext j
  by_cases hj : j = k
  · subst hj
    rw [mutateA_self, mutateA_self]
    simp only [mutation_ε_row, neg_neg]
    rw [key (fun i => -g.ε j i) (by rw [ε_self, neg_zero]), key (fun i => g.ε j i) (ε_self g j)]
    field_simp
    ring
  · rw [mutateA_of_ne _ hj, mutateA_of_ne _ hj]

/-- The seed in coordinate form of a feed: no vertex is frozen. -/
def toCoordinateSeed [Finite J] (g : RationalFeed J) : CoordinateSeed J where
  frozen := ∅
  ε i j := g.ε i j
  d := g.d
  integral i j _ := ⟨g.ε i j, rfl⟩
  d_pos := g.d_pos
  skew := g.skew

/-- The mutation of feed `A`-tori is the mutation of seed `A`-tori of the seed of the feed. -/
theorem mutateA_eq_aMutation [Fintype J] [DecidableEq J] (g : RationalFeed J) (k : J)
    (a : J → K) :
    mutateA g k a = CoordinateSeed.IsSeedTorusMap.aMutation (toCoordinateSeed g) k a := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [mutateA_self, CoordinateSeed.IsSeedTorusMap.aMutation, Function.update_self,
      div_eq_inv_mul]
    simp only [toCoordinateSeed, Int.floor_intCast]
  · rw [mutateA_of_ne g hj, CoordinateSeed.IsSeedTorusMap.aMutation, Function.update_of_ne hj]

/-- Value: in type `A₁` the new coordinate is `2 / A`. -/
theorem mutateA_typeA1 (a : Fin 1 → K) : mutateA typeA1 0 a = fun _ => (a 0)⁻¹ * 2 := by
  funext j
  rw [Subsingleton.elim j 0, mutateA_self]
  simp [typeA1, one_add_one_eq_two]

/-- Value: in type `A₂` the mutation at `0` takes `(2, 5)` to `((5 + 1) / 2, 5)`. -/
theorem mutateA_typeA2_zero : mutateA typeA2 0 ![(2 : ℚ), 5] = ![3, 5] := by
  funext j
  fin_cases j
  · change mutateA typeA2 0 ![(2 : ℚ), 5] 0 = 3
    rw [mutateA_self]
    simp [typeA2, Fin.prod_univ_two]
    norm_num
  · exact mutateA_of_ne typeA2 (by decide) _

/-- Value: in type `A₂` the mutation at `1` takes `(2, 5)` to `(2, (1 + 2) / 5)`. -/
theorem mutateA_typeA2_one : mutateA typeA2 1 ![(2 : ℚ), 5] = ![2, 3 / 5] := by
  funext j
  fin_cases j
  · exact mutateA_of_ne typeA2 (by decide) _
  · change mutateA typeA2 1 ![(2 : ℚ), 5] 1 = 3 / 5
    rw [mutateA_self]
    simp [typeA2, Fin.prod_univ_two]
    norm_num

/-- Value: in type `B₂` the mutation at `1` takes `(2, 5)` to `(2, (1 + 2 ^ 2) / 5)`. -/
theorem mutateA_typeB2_one : mutateA typeB2 1 ![(2 : ℚ), 5] = ![2, 1] := by
  funext j
  fin_cases j
  · exact mutateA_of_ne typeB2 (by decide) _
  · change mutateA typeB2 1 ![(2 : ℚ), 5] 1 = 1
    rw [mutateA_self]
    simp [typeB2, Fin.prod_univ_two]
    norm_num

/-- Value: in type `B₂` the mutation at `0` takes `(2, 5)` to `((5 + 1) / 2, 5)`. -/
theorem mutateA_typeB2_zero : mutateA typeB2 0 ![(2 : ℚ), 5] = ![3, 5] := by
  funext j
  fin_cases j
  · change mutateA typeB2 0 ![(2 : ℚ), 5] 0 = 3
    rw [mutateA_self]
    simp [typeB2, Fin.prod_univ_two]
    norm_num
  · exact mutateA_of_ne typeB2 (by decide) _

/-- The mutation is not the identity and does not forget the coordinate. -/
theorem mutateA_typeA2_ne : mutateA typeA2 0 ![(2 : ℚ), 5] ≠ ![2, 5] := by
  rw [mutateA_typeA2_zero]
  intro h
  have := congrFun h 0
  norm_num at this

end Exchange

section Coordinates

variable {I : Type u} [Finite I] {f : RationalFeed I} {K : Type*} [Field K]

/-- The empty sequence of steps gives the identity map of the feed `A`-torus. -/
theorem coordinates_nil (a : I → K) : coordinates a (nil : ClusterTransformation f f) = a :=
  rfl

/-- A sequence followed by an elementary mutation gives the composite with the mutation of feed
`A`-tori. -/
theorem coordinates_mutate {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (k : J) (a : I → K) :
    coordinates a (mutate c k) = mutateA g k (coordinates a c) :=
  rfl

/-- The formula of the source for a relabelling: `σ^* A_{σ j} = A_j`. -/
theorem coordinates_relabel {J J' : Type u} [Finite J] [Finite J'] {g : RationalFeed J}
    {g' : RationalFeed J'} (c : ClusterTransformation f g) (σ : J ≃ J')
    (h : IsRelabelling σ g g') (a : I → K) (j : J) :
    coordinates a (relabel c σ h) (σ j) = coordinates a c j := by
  change coordinates a c (σ.symm (σ j)) = coordinates a c j
  rw [Equiv.symm_apply_apply]

/-- A mutation followed by the mutation of the mutated feed in the same direction gives the map
of the sequence before them, where no denominator vanishes. -/
theorem coordinates_mutate_mutate {J : Type u} [Fintype J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (k : J) (a : I → K) (hk : coordinates a c k ≠ 0)
    (hs : ∏ j, coordinates a c j ^ (g.ε k j).toNat +
      ∏ j, coordinates a c j ^ (-g.ε k j).toNat ≠ 0) :
    coordinates a (mutate (mutate c k) k) = coordinates a c :=
  mutateA_mutateA g k _ hk hs

/-- The formula of the source for an elementary mutation, away from the direction:
`μ_k^* A_j = A_j` for `j ≠ k`. -/
theorem coordinates_mutate_of_ne {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) {k j : J} (h : j ≠ k) (a : I → K) :
    coordinates a (mutate c k) j = coordinates a c j :=
  mutateA_of_ne g h _

/-- The formula of the source for an elementary mutation, at the direction:
`μ_k^* A_k = A_k⁻¹ * (∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj))`, with
integer exponents and products over the indices `j` with `ε_kj > 0` and with `ε_kj < 0`. -/
theorem coordinates_mutate_self {J : Type u} [Fintype J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (k : J) (a : I → K) :
    coordinates a (mutate c k) k = (coordinates a c k)⁻¹ *
      (∏ j ∈ Finset.univ.filter (fun j => 0 < g.ε k j), coordinates a c j ^ g.ε k j +
        ∏ j ∈ Finset.univ.filter (fun j => g.ε k j < 0), coordinates a c j ^ (-g.ε k j)) :=
  mutateA_self_eq_filter g k _

/-- Value: in type `A₂` the mutation at `0` takes `(2, 5)` to `((5 + 1) / 2, 5) = (3, 5)`. -/
theorem coordinates_typeA2 :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeA2 typeA2) 0) =
      ![3, 5] :=
  mutateA_typeA2_zero

/-- Value: in type `A₂` the mutation at `1` takes `(2, 5)` to `(2, (1 + 2) / 5)`. -/
theorem coordinates_typeA2_one :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeA2 typeA2) 1) =
      ![2, 3 / 5] :=
  mutateA_typeA2_one

/-- Value: in type `B₂` the mutation at `0` takes `(2, 5)` to `((5 + 1) / 2, 5)`. -/
theorem coordinates_typeB2_zero :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeB2 typeB2) 0) =
      ![3, 5] :=
  mutateA_typeB2_zero

/-- Value: in type `B₂` the mutation at `1` takes `(2, 5)` to `(2, (1 + 2 ^ 2) / 5)`: the
exponent of `A_0` is the entry `ε_10 = -2` of the row of the direction, not the entry
`ε_01 = 1` of its column. -/
theorem coordinates_typeB2_one :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeB2 typeB2) 1) =
      ![2, 1] :=
  mutateA_typeB2_one

/-- The exchange matrix of the mutation at `1` of the feed of type `A₃`, in the row `0`: the
arrow at `1` is reversed and an arrow from `0` to `2` appears. -/
theorem mutation_typeA3_row :
    (mutation typeA3 1).ε 0 = ![0, -1, 1] := by
  funext j
  fin_cases j <;> simp [mutation, mutationMatrix, typeA3]

/-- Value: in type `A₃` the mutation at `1` followed by the mutation at `0` takes `(1, 5, 4)`
to `(1, (4 + 1) / 5, 4) = (1, 1, 4)` and then to `((4 + 1) / 1, 1, 4) = (5, 1, 4)`: the second
exchange relation is that of the mutated feed, in which `0` has an arrow to `2` and an arrow
from `1`; the exchange relation of the feed of type `A₃` would give `(1 + 1) / 1 = 2`. -/
theorem coordinates_typeA3 :
    coordinates ![(1 : ℚ), 5, 4]
      (mutate (mutate (nil : ClusterTransformation typeA3 typeA3) 1) 0) = ![5, 1, 4] := by
  have h1 : mutateA typeA3 1 ![(1 : ℚ), 5, 4] = ![1, 1, 4] := by
    funext j
    fin_cases j
    · exact mutateA_of_ne typeA3 (by decide) _
    · change mutateA typeA3 1 ![(1 : ℚ), 5, 4] 1 = 1
      rw [mutateA_self]
      simp [typeA3, Fin.prod_univ_three]
      norm_num
    · exact mutateA_of_ne typeA3 (by decide) _
  rw [coordinates_mutate, coordinates_mutate, coordinates_nil, h1]
  funext j
  fin_cases j
  · change mutateA (mutation typeA3 1) 0 ![(1 : ℚ), 1, 4] 0 = 5
    rw [mutateA_self, mutation_typeA3_row]
    simp [Fin.prod_univ_three]
    norm_num
  · exact mutateA_of_ne _ (by decide) _
  · exact mutateA_of_ne _ (by decide) _

/-- Value: the relabelling of the feed of type `A₃` by the rotation `0 ↦ 1 ↦ 2 ↦ 0` takes
`(1, 2, 3)` to `(3, 1, 2)`: the coordinate at `0` goes to the coordinate at `1`. -/
theorem coordinates_finRotate (g : RationalFeed (Fin 3))
    (h : IsRelabelling (finRotate 3) typeA3 g) :
    coordinates ![(1 : ℚ), 2, 3]
      (relabel (nil : ClusterTransformation typeA3 typeA3) (finRotate 3) h) = ![3, 1, 2] := by
  funext j
  fin_cases j <;> rfl

end Coordinates

section Ring

/-- A rational function on the feed `A`-torus is a quotient of two polynomials in the
coordinates whose values at the point with all coordinates `1` are positive. -/
def IsPositiveAtOne {I : Type u} (y : FractionRing (MvPolynomial I ℤ)) : Prop :=
  ∃ p q : MvPolynomial I ℤ, 0 < MvPolynomial.eval (fun _ => (1 : ℤ)) p ∧
    0 < MvPolynomial.eval (fun _ => (1 : ℤ)) q ∧
      y * algebraMap (MvPolynomial I ℤ) _ q = algebraMap (MvPolynomial I ℤ) _ p

/-- Such a quotient is not zero. -/
theorem IsPositiveAtOne.ne_zero {I : Type u} {y : FractionRing (MvPolynomial I ℤ)}
    (hy : IsPositiveAtOne y) : y ≠ 0 := by
  obtain ⟨p, q, hp, -, h⟩ := hy
  rintro rfl
  rw [zero_mul] at h
  have h0 := IsFractionRing.injective (MvPolynomial I ℤ) _ (h.symm.trans (map_zero _).symm)
  rw [h0, map_zero] at hp
  exact lt_irrefl _ hp

/-- These quotients are closed under multiplication. -/
theorem IsPositiveAtOne.mul {I : Type u} {y z : FractionRing (MvPolynomial I ℤ)}
    (hy : IsPositiveAtOne y) (hz : IsPositiveAtOne z) : IsPositiveAtOne (y * z) := by
  obtain ⟨p, q, hp, hq, h⟩ := hy
  obtain ⟨p', q', hp', hq', h'⟩ := hz
  refine ⟨p * p', q * q', ?_, ?_, ?_⟩
  · rw [map_mul]
    exact mul_pos hp hp'
  · rw [map_mul]
    exact mul_pos hq hq'
  · rw [map_mul, map_mul, ← h, ← h']
    ring

/-- These quotients are closed under addition. -/
theorem IsPositiveAtOne.add {I : Type u} {y z : FractionRing (MvPolynomial I ℤ)}
    (hy : IsPositiveAtOne y) (hz : IsPositiveAtOne z) : IsPositiveAtOne (y + z) := by
  obtain ⟨p, q, hp, hq, h⟩ := hy
  obtain ⟨p', q', hp', hq', h'⟩ := hz
  refine ⟨p * q' + p' * q, q * q', ?_, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul]
    exact add_pos (mul_pos hp hq') (mul_pos hp' hq)
  · rw [map_mul]
    exact mul_pos hq hq'
  · rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring

/-- These quotients are closed under inversion. -/
theorem IsPositiveAtOne.inv {I : Type u} {y : FractionRing (MvPolynomial I ℤ)}
    (hy : IsPositiveAtOne y) : IsPositiveAtOne y⁻¹ := by
  have hne := hy.ne_zero
  obtain ⟨p, q, hp, hq, h⟩ := hy
  exact ⟨q, p, hq, hp, by rw [← h, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]⟩

/-- The constant `1` is such a quotient. -/
theorem isPositiveAtOne_one {I : Type u} :
    IsPositiveAtOne (1 : FractionRing (MvPolynomial I ℤ)) :=
  ⟨1, 1, by simp, by simp, one_mul _⟩

/-- These quotients are closed under powers. -/
theorem IsPositiveAtOne.pow {I : Type u} {y : FractionRing (MvPolynomial I ℤ)}
    (hy : IsPositiveAtOne y) (n : ℕ) : IsPositiveAtOne (y ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isPositiveAtOne_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hy

/-- The birational maps of the feed cluster transformations are defined at the generic point
of the first torus, and no coordinate of the image vanishes: the pullback of every coordinate
is a quotient of two polynomials with positive values at the point with all coordinates `1`.
No division by `0` occurs in `Cluster.RationalFeed.clusterAVariety.regularFunctions`. -/
theorem isPositiveAtOne_coordinates {I : Type u} [Finite I] {f : RationalFeed I} {J : Type u}
    [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g) :
    ∀ j, IsPositiveAtOne (coordinates coordinate c j) := by
  induction c with
  | nil =>
    exact fun j => ⟨MvPolynomial.X j, 1, by simp, by simp, by rw [map_one, mul_one]; rfl⟩
  | mutate c k ih =>
    intro j
    have hprod : ∀ e : _ → ℕ, IsPositiveAtOne (∏ᶠ i, coordinates coordinate c i ^ e i) :=
      fun e => finprod_induction IsPositiveAtOne isPositiveAtOne_one
        (fun _ _ hx hy => hx.mul hy) fun i => (ih i).pow _
    by_cases hj : j = k
    · subst hj
      rw [coordinates_mutate]
      simp only [mutateA, Function.update_self]
      exact (ih j).inv.mul ((hprod _).add (hprod _))
    · rw [coordinates_mutate, mutateA_of_ne _ hj]
      exact ih j
  | relabel c σ h ih => exact fun j => ih (σ.symm j)

/-- The pullbacks of the coordinates along a feed cluster transformation are not zero. -/
theorem coordinates_coordinate_ne_zero {I : Type u} [Finite I] {f : RationalFeed I}
    {J : Type u} [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g) (j : J) :
    coordinates coordinate c j ≠ 0 :=
  (isPositiveAtOne_coordinates c j).ne_zero

/-- At the generic point of the first torus, a mutation followed by the mutation of the mutated
feed in the same direction gives the map of the sequence before them: the two tori are glued
to the others along the same birational maps. -/
theorem coordinates_mutate_mutate_coordinate {I : Type u} [Finite I] {f : RationalFeed I}
    {J : Type u} [Fintype J] {g : RationalFeed J} (c : ClusterTransformation f g) (k : J) :
    coordinates coordinate (mutate (mutate c k) k) = coordinates coordinate c := by
  have hprod : ∀ e : J → ℕ, IsPositiveAtOne (∏ i, coordinates coordinate c i ^ e i) :=
    fun e => Finset.prod_induction _ IsPositiveAtOne (fun _ _ hx hy => hx.mul hy)
      isPositiveAtOne_one fun i _ => (isPositiveAtOne_coordinates c i).pow _
  exact coordinates_mutate_mutate c k _ (coordinates_coordinate_ne_zero c k)
    ((hprod _).add (hprod _)).ne_zero

/-- A regular function is a Laurent polynomial with integer coefficients in the coordinates of
the feed `A`-torus of every feed equivalent to the given one. -/
theorem regularFunctions_le {I : Type u} [Finite I] (f : RationalFeed I) {J : Type u} [Finite J]
    {g : RationalFeed J} (c : ClusterTransformation f g) :
    regularFunctions f ≤ Subring.closure (Set.range (coordinates coordinate c) ∪
      Set.range fun j => (coordinates coordinate c j)⁻¹) :=
  iInf_le_of_le J (iInf_le_of_le ‹Finite J› (iInf_le_of_le g (iInf_le _ c)))

/-- The regular functions are the rational functions on the first torus that are Laurent
polynomials in the coordinates of all the tori. -/
theorem mem_regularFunctions_iff {I : Type u} [Finite I] (f : RationalFeed I)
    {x : FractionRing (MvPolynomial I ℤ)} :
    x ∈ regularFunctions f ↔ ∀ (J : Type u) [Finite J] (g : RationalFeed J)
      (c : ClusterTransformation f g), x ∈ Subring.closure
        (Set.range (coordinates coordinate c) ∪
          Set.range fun j => (coordinates coordinate c j)⁻¹) := by
  simp only [regularFunctions, Subring.mem_iInf]

/-- A regular function is a Laurent polynomial in the coordinates of the first torus. -/
theorem regularFunctions_le_laurent {I : Type u} [Finite I] (f : RationalFeed I) :
    regularFunctions f ≤ Subring.closure (Set.range (coordinate : I → _) ∪
      Set.range fun i : I => (coordinate i)⁻¹) :=
  regularFunctions_le f nil

/-- Non-example: the constant `1 / 2` is not a regular function: the variety is over the
integers. -/
theorem inv_two_notMem_regularFunctions {I : Type u} [Fintype I] (f : RationalFeed I) :
    (2 : FractionRing (MvPolynomial I ℤ))⁻¹ ∉ regularFunctions f :=
  fun h => inv_two_notMem_closure (regularFunctions_le_laurent f h)

/-- Non-example: `1 / (1 + A_i)` is not a regular function: it has a pole on the first
torus. -/
theorem inv_one_add_notMem_regularFunctions {I : Type u} [Fintype I] (f : RationalFeed I) (i : I) :
    (1 + coordinate i)⁻¹ ∉ regularFunctions f :=
  fun h => inv_one_add_notMem_closure i (regularFunctions_le_laurent f h)

/-- For a feed with exchange matrix `0`, every feed equivalent to it has exchange matrix `0`,
and the pullback of each coordinate of its feed `A`-torus is `A_i` or `2 / A_i` for the
corresponding index `i`. -/
theorem coordinates_of_ε_eq_zero {I : Type u} [Finite I] {f : RationalFeed I} (hf : f.ε = 0)
    {J : Type u} [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g) :
    g.ε = 0 ∧ ∃ e : J ≃ I, ∀ j, coordinates coordinate c j = coordinate (e j) ∨
      coordinates coordinate c j = 2 * (coordinate (e j))⁻¹ := by
  induction c with
  | nil => exact ⟨hf, Equiv.refl I, fun j => Or.inl rfl⟩
  | mutate c k ih =>
    obtain ⟨hg, e, he⟩ := ih
    refine ⟨?_, e, fun j => ?_⟩
    · ext i j
      simp [mutation, mutationMatrix, hg]
    · by_cases hj : j = k
      · subst hj
        have hval : coordinates coordinate (mutate c j) j =
            (coordinates coordinate c j)⁻¹ * 2 := by
          rw [coordinates_mutate]
          simp only [mutateA, Function.update_self, hg, Matrix.zero_apply, neg_zero,
            Int.toNat_zero, pow_zero, finprod_one, one_add_one_eq_two]
        rw [hval]
        rcases he j with h | h
        · exact Or.inr (by rw [h, mul_comm])
        · refine Or.inl ?_
          rw [h, mul_inv, inv_inv, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]
      · rw [coordinates_mutate, mutateA_of_ne _ hj]
        exact he j
  | relabel c σ h ih =>
    obtain ⟨hg, e, he⟩ := ih
    refine ⟨?_, σ.symm.trans e, fun j => he (σ.symm j)⟩
    ext i j
    have h1 := h.1 (σ.symm i) (σ.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [h1, hg]
    rfl

/-- Example: for a feed with exchange matrix `0` the coordinates `A_i` of the first torus are
regular functions on the cluster `A`-variety: in the coordinates of every torus `A_i` is a
coordinate `A'` or is `2 / A'`. -/
theorem coordinate_mem_regularFunctions {I : Type u} [Finite I] (f : RationalFeed I) (hf : f.ε = 0)
    (i : I) : coordinate i ∈ regularFunctions f := by
  rw [mem_regularFunctions_iff]
  intro J _ g c
  obtain ⟨-, e, he⟩ := coordinates_of_ε_eq_zero hf c
  rcases he (e.symm i) with h | h <;> rw [Equiv.apply_symm_apply] at h
  · rw [← h]
    exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
  · have h2 : coordinate i = 2 * (coordinates coordinate c (e.symm i))⁻¹ := by
      rw [h, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    rw [h2, two_mul]
    exact add_mem (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨_, rfl⟩))

/-- Example: for a feed with exchange matrix `0` the functions `2 / A_i`, the new coordinates
of the mutations of the first torus, are regular functions on the cluster `A`-variety. -/
theorem two_mul_inv_coordinate_mem_regularFunctions {I : Type u} [Finite I] (f : RationalFeed I)
    (hf : f.ε = 0) (i : I) : 2 * (coordinate i)⁻¹ ∈ regularFunctions f := by
  rw [mem_regularFunctions_iff]
  intro J _ g c
  obtain ⟨-, e, he⟩ := coordinates_of_ε_eq_zero hf c
  rcases he (e.symm i) with h | h <;> rw [Equiv.apply_symm_apply] at h
  · rw [← h, two_mul]
    exact add_mem (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
  · rw [← h]
    exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)

/-- In type `A₁` the coordinate `A` and the function `2 / A` are regular functions on the
cluster `A`-variety. -/
theorem coordinate_mem_regularFunctions_typeA1 :
    coordinate (0 : Fin 1) ∈ regularFunctions typeA1 ∧
      2 * (coordinate (0 : Fin 1))⁻¹ ∈ regularFunctions typeA1 :=
  ⟨coordinate_mem_regularFunctions typeA1 rfl 0,
    two_mul_inv_coordinate_mem_regularFunctions typeA1 rfl 0⟩

/-- In type `A₁`, a Laurent polynomial `z` with integer coefficients in the coordinate `2 / A`
of the mutated torus has an integer value at the point `A = 2`, where `2 / A = 1`: the product
`z * (2 * A) ^ n` is for some `n` a polynomial in `A` whose value at `A = 2` is divisible by
`4 ^ n`. -/
theorem exists_of_mem_closure_typeA1 {z : FractionRing (MvPolynomial (Fin 1) ℤ)}
    (hz : z ∈ Subring.closure (Set.range (mutateA typeA1 0 coordinate) ∪
      Set.range fun j => (mutateA typeA1 0 coordinate j)⁻¹)) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin 1) ℤ),
      z * (2 * coordinate 0) ^ n = algebraMap (MvPolynomial (Fin 1) ℤ) _ p ∧
        (4 : ℤ) ^ n ∣ MvPolynomial.eval (fun _ => 2) p := by
  have hA : coordinate (0 : Fin 1) ≠ 0 := algebraMap_X_ne_zero 0
  have h2 : (2 : FractionRing (MvPolynomial (Fin 1) ℤ)) ≠ 0 := two_ne_zero
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨1, 4, ?_, by simp⟩
      rw [mutateA_typeA1, pow_one, map_ofNat]
      field_simp
      norm_num
    · refine ⟨1, MvPolynomial.X 0 ^ 2, ?_, by simp⟩
      rw [mutateA_typeA1, pow_one, map_pow]
      field_simp
  | zero => exact ⟨0, 0, by rw [zero_mul, map_zero], by simp⟩
  | one => exact ⟨0, 1, by rw [pow_zero, mul_one, map_one], by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨n, p, hp, hp'⟩ := hy
    obtain ⟨m, q, hq, hq'⟩ := hz
    refine ⟨n + m, p * (2 * MvPolynomial.X 0) ^ m + q * (2 * MvPolynomial.X 0) ^ n, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, map_mul, map_ofNat, ← hp, ← hq]
      ring
    · simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X]
      rw [show (2 : ℤ) * 2 = 4 from rfl, pow_add]
      exact dvd_add (mul_dvd_mul hp' dvd_rfl)
        (by rw [mul_comm ((4 : ℤ) ^ n)]; exact mul_dvd_mul hq' dvd_rfl)
  | neg y _ hy =>
    obtain ⟨n, p, hp, hp'⟩ := hy
    exact ⟨n, -p, by rw [map_neg, ← hp, neg_mul], by rw [map_neg]; exact (dvd_neg).2 hp'⟩
  | mul y z _ _ hy hz =>
    obtain ⟨n, p, hp, hp'⟩ := hy
    obtain ⟨m, q, hq, hq'⟩ := hz
    refine ⟨n + m, p * q, ?_, ?_⟩
    · rw [map_mul, ← hp, ← hq]
      ring
    · rw [map_mul, pow_add]
      exact mul_dvd_mul hp' hq'

/-- Non-example: in type `A₁` the function `1 / A` is a Laurent polynomial in the coordinate
of the first torus and is not a regular function on the cluster `A`-variety: in the coordinate
`A' = 2 / A` of the mutated torus it is `A' / 2`. The variety is not the first torus. -/
theorem inv_coordinate_notMem_regularFunctions_typeA1 :
    (coordinate (0 : Fin 1))⁻¹ ∉ regularFunctions typeA1 := by
  intro h
  have h1 := regularFunctions_le typeA1 (mutate nil 0) h
  rw [coordinates_mutate, coordinates_nil] at h1
  obtain ⟨n, p, hp, c, hc⟩ := exists_of_mem_closure_typeA1 h1
  have h2 : algebraMap (MvPolynomial (Fin 1) ℤ) (FractionRing (MvPolynomial (Fin 1) ℤ))
      ((2 * MvPolynomial.X 0) ^ n) = algebraMap (MvPolynomial (Fin 1) ℤ) _
        (MvPolynomial.X 0 * p) := by
    rw [map_mul, ← hp, map_pow, map_mul, map_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (algebraMap_X_ne_zero 0), one_mul]
  have h3 := congrArg (MvPolynomial.eval fun _ => (2 : ℤ))
    (IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) _ h2)
  simp only [map_pow, map_mul, map_ofNat, MvPolynomial.eval_X] at h3
  rw [hc, show (2 : ℤ) * 2 = 4 from rfl] at h3
  have h4 : (4 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (4 : ℤ) ^ n * 1 = (4 : ℤ) ^ n * (2 * c) := by linarith
  have h6 := mul_left_cancel₀ h4 h5
  omega

/-- Value: the regular functions on the cluster `A`-variety of the feed on the empty set are
the integers. -/
theorem regularFunctions_typeEmpty : regularFunctions typeEmpty = ⊥ := by
  refine le_antisymm ((regularFunctions_le_laurent typeEmpty).trans ?_) bot_le
  rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_empty, Subring.closure_empty]

end Ring

section Variety

open AlgebraicGeometry CategoryTheory

/-- The cluster `A`-variety is an affine scheme: it is an affine closure. -/
theorem isAffine_clusterAVariety {I : Type u} [Finite I] (f : RationalFeed I) :
    IsAffine (clusterAVariety f) := by
  unfold clusterAVariety
  infer_instance

/-- The ring of regular functions of the cluster `A`-variety is the ring of the rational
functions on the first torus that are regular on all the tori. -/
theorem nonempty_Γ_clusterAVariety_iso {I : Type u} [Finite I] (f : RationalFeed I) :
    Nonempty (Γ(clusterAVariety f, ⊤) ≅ CommRingCat.of (regularFunctions f)) :=
  ⟨Scheme.ΓSpecIso _⟩

/-- Value: the cluster `A`-variety of the feed on the empty set is the spectrum of the
integers: the only torus is the torus of rank `0`. -/
theorem nonempty_clusterAVariety_typeEmpty_iso :
    Nonempty (clusterAVariety typeEmpty ≅ Spec (CommRingCat.of ℤ)) := by
  have hinj : Function.Injective
      (Int.castRingHom (FractionRing (MvPolynomial (Fin 0) ℤ))).rangeRestrict :=
    fun a b h => Int.cast_injective (congrArg Subtype.val h)
  have e₀ : ℤ ≃+* (⊥ : Subring (FractionRing (MvPolynomial (Fin 0) ℤ))) :=
    RingEquiv.ofBijective (Int.castRingHom _).rangeRestrict
      ⟨hinj, RingHom.rangeRestrict_surjective _⟩
  have e : ℤ ≃+* regularFunctions typeEmpty :=
    e₀.trans (RingEquiv.subringCongr regularFunctions_typeEmpty.symm)
  exact ⟨Scheme.Spec.mapIso e.toCommRingCatIso.op⟩

/-- Non-example: the cluster `A`-variety of the feed of type `A₁` is not the spectrum of the
integers: the coordinate `A` is a regular function on it that is not constant. -/
theorem not_nonempty_clusterAVariety_typeA1_iso :
    ¬ Nonempty (clusterAVariety typeA1 ≅ Spec (CommRingCat.of ℤ)) := by
  rintro ⟨φ⟩
  have ψ : CommRingCat.of (regularFunctions typeA1) ≅ CommRingCat.of ℤ :=
    (Scheme.ΓSpecIso _).symm ≪≫ (Scheme.Γ.mapIso φ.op).symm ≪≫ Scheme.ΓSpecIso _
  have e : regularFunctions typeA1 ≃+* ℤ := ψ.commRingCatIsoToRingEquiv
  have hx : (⟨coordinate 0, coordinate_mem_regularFunctions_typeA1.1⟩ : regularFunctions typeA1) =
      ((e ⟨coordinate 0, coordinate_mem_regularFunctions_typeA1.1⟩ : ℤ) :
        regularFunctions typeA1) := by
    rw [← map_intCast e.symm, Int.cast_id, RingEquiv.symm_apply_apply]
  have h1 := congrArg Subtype.val hx
  simp only [Subring.coe_intCast] at h1
  rw [← map_intCast (algebraMap (MvPolynomial (Fin 1) ℤ)
    (FractionRing (MvPolynomial (Fin 1) ℤ)))] at h1
  have h2 := IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) _ h1
  have h3 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h2
  have h4 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h2
  rw [MvPolynomial.eval_X, map_intCast, Int.cast_id] at h3 h4
  omega

end Variety

section Functions

open AlgebraicGeometry CategoryTheory

/-- The regular functions on the cluster `A`-variety as rational functions on the feed `A`-torus
of the feed: the ring homomorphism from the ring of global sections of the variety to the field
of rational functions of the first torus. -/
noncomputable def aFunctionOfSection {I : Type u} [Finite I] (f : RationalFeed I) :
    Γ(clusterAVariety f, ⊤) →+* FractionRing (MvPolynomial I ℤ) :=
  (regularFunctions f).subtype.comp (Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom.hom

/-- A regular function on the cluster `A`-variety is determined by its restriction to the first
torus: the torus is dense in the variety. -/
theorem aFunctionOfSection_injective {I : Type u} [Finite I] (f : RationalFeed I) :
    Function.Injective (aFunctionOfSection f) :=
  (Subtype.val_injective).comp
    (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom).1

/-- The regular functions on the cluster `A`-variety are the rational functions on the first
torus that are regular on all the tori. -/
theorem range_aFunctionOfSection {I : Type u} [Finite I] (f : RationalFeed I) :
    (aFunctionOfSection f).range = regularFunctions f := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ((Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom.hom s).2
  · intro hz
    obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom).2 ⟨z, hz⟩
    exact ⟨s, congrArg Subtype.val hs⟩

/-- A rational function on the first torus is a regular function on the cluster `A`-variety
exactly when it is a Laurent polynomial with integer coefficients in the coordinates of the feed
`A`-torus of every feed equivalent to the given one. -/
theorem mem_range_aFunctionOfSection_iff {I : Type u} [Finite I] (f : RationalFeed I)
    {z : FractionRing (MvPolynomial I ℤ)} :
    z ∈ (aFunctionOfSection f).range ↔ ∀ (J : Type u) [Finite J] (g : RationalFeed J)
      (c : ClusterTransformation f g), z ∈ Subring.closure
        (Set.range (coordinates coordinate c) ∪
          Set.range fun j => (coordinates coordinate c j)⁻¹) := by
  rw [range_aFunctionOfSection, mem_regularFunctions_iff]

/-- Non-example: the constant `1 / 2` is not a regular function on the cluster `A`-variety: the
variety is a scheme over the integers. -/
theorem inv_two_notMem_range_aFunctionOfSection {I : Type u} [Fintype I] (f : RationalFeed I) :
    (2 : FractionRing (MvPolynomial I ℤ))⁻¹ ∉ (aFunctionOfSection f).range := by
  rw [range_aFunctionOfSection]
  exact inv_two_notMem_regularFunctions f

/-- Non-example: `1 / (1 + A_i)` is not a regular function on the cluster `A`-variety. -/
theorem inv_one_add_notMem_range_aFunctionOfSection {I : Type u} [Fintype I] (f : RationalFeed I)
    (i : I) : (1 + coordinate i)⁻¹ ∉ (aFunctionOfSection f).range := by
  rw [range_aFunctionOfSection]
  exact inv_one_add_notMem_regularFunctions f i

/-- Example: for a feed with exchange matrix `0`, the coordinates `A_i` of the first torus and
the coordinates `2 / A_i` of its mutations are regular functions on the cluster `A`-variety. -/
theorem coordinate_mem_range_aFunctionOfSection {I : Type u} [Finite I] (f : RationalFeed I)
    (hf : f.ε = 0) (i : I) : coordinate i ∈ (aFunctionOfSection f).range ∧
      2 * (coordinate i)⁻¹ ∈ (aFunctionOfSection f).range := by
  rw [range_aFunctionOfSection]
  exact ⟨coordinate_mem_regularFunctions f hf i, two_mul_inv_coordinate_mem_regularFunctions f hf i⟩

/-- Value: on the cluster `A`-variety of the feed of type `A₁` the coordinate `A` of the first
torus and the coordinate `A' = 2 / A` of the mutated torus are regular functions, with
`A * A' = 2`. -/
theorem sections_typeA1 :
    ∃ s s' : Γ(clusterAVariety typeA1, ⊤), aFunctionOfSection typeA1 s = coordinate 0 ∧
      aFunctionOfSection typeA1 s' = 2 * (coordinate 0)⁻¹ ∧ s * s' = 2 := by
  obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := coordinate_mem_range_aFunctionOfSection typeA1 rfl 0
  refine ⟨s, s', hs, hs', aFunctionOfSection_injective typeA1 ?_⟩
  rw [map_mul, hs, hs', map_ofNat, mul_left_comm, mul_inv_cancel₀ (algebraMap_X_ne_zero 0),
    mul_one]

/-- Non-example: in type `A₁` the function `1 / A`, a regular function on the first torus, is
not a regular function on the cluster `A`-variety: the variety is not the first torus. -/
theorem inv_coordinate_notMem_range_aFunctionOfSection_typeA1 :
    (coordinate (0 : Fin 1))⁻¹ ∉ (aFunctionOfSection typeA1).range := by
  rw [range_aFunctionOfSection]
  exact inv_coordinate_notMem_regularFunctions_typeA1

/-- In type `A₁` the coordinate `A` is a regular function on the cluster `A`-variety that is not
invertible. -/
theorem not_isUnit_of_aFunctionOfSection_eq_coordinate_typeA1
    (s : Γ(clusterAVariety typeA1, ⊤)) (hs : aFunctionOfSection typeA1 s = coordinate 0) :
    ¬ IsUnit s := by
  intro h
  obtain ⟨t, ht⟩ := h.exists_right_inv
  refine inv_coordinate_notMem_range_aFunctionOfSection_typeA1 ⟨t, ?_⟩
  have h1 := congrArg (aFunctionOfSection typeA1) ht
  rw [map_mul, map_one, hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

end Functions

end Cluster.FeedAVarietySanity

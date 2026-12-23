import Canon.Cluster.FeedAVariety.Sanity
import Canon.Cluster.FeedXVariety
import Mathlib.RingTheory.Int.Basic

/-!
# Tests for the cluster `X`-variety of a feed

* The mutation of feed `X`-tori on coordinates: the three cases of the formula, the values for
  the feeds of the types `A₂` and `B₂`, the agreement with the mutation of seed `X`-tori
  `Cluster.CoordinateSeed.IsSeedTorusMap.xMutation`, and birationality: the mutation of the
  mutated feed in the same direction undoes the mutation.
* The cluster coordinates: the formulas of the source for an elementary mutation, the
  mutations of the feeds of the types `A₂` and `B₂`, two mutations of the feed of type `A₃`,
  where the second uses the exchange matrix of the mutated feed, and a relabelling by a
  rotation; the cluster coordinates are quotients of polynomials with positive values at
  the point `(1, …, 1)`, so no division by `0` occurs.
* The ring of regular functions: its elements are Laurent polynomials with integer coefficients
  in the cluster coordinates of every feed; `1 / 2` and `1 / (1 + X_i)` are not regular; for a
  feed with exchange matrix `0` the regular functions are the Laurent polynomials in the
  coordinates of the first torus; for the feed of type `A₂` the coordinate `X_1` of the first
  torus is not regular.
* The variety: it is affine with the ring of regular functions
  `Cluster.RationalFeed.clusterXVariety.regularFunctions`; for the feed on the empty set it is
  the spectrum of the integers, and for the feed of type `A₁` it is not.
* The regular functions on the variety as rational functions on the first torus: they are the
  Laurent polynomials in the coordinates of every torus; the variety of a feed with exchange
  matrix `0`, such as the feed of type `A₁`, is the first torus, and the coordinate `X` is an
  invertible regular function on it; on the variety of type `A₂` the coordinate `X_1` of the
  first torus is not regular.
-/

namespace Cluster.FeedXVarietySanity

open RationalFeed RationalFeed.ClusterTransformation RationalFeed.clusterXVariety
  FeedAVarietySanity

universe u

section Exchange

variable {J : Type*} [Finite J] {K : Type*} [Field K]

/-- The coordinate at the direction of the mutation is inverted. -/
theorem mutateX_self (g : RationalFeed J) (k : J) (x : J → K) : mutateX g k x k = (x k)⁻¹ := by
  simp only [mutateX, if_true]

/-- The formula of the source for the other coordinates:
`μ_k^* X_j = X_j * (1 + X_k ^ (-sgn ε_jk)) ^ (-ε_jk)`. -/
theorem mutateX_of_ne (g : RationalFeed J) {k j : J} (h : j ≠ k) (x : J → K) :
    mutateX g k x j = x j * (1 + x k ^ (-Int.sign (g.ε j k))) ^ (-g.ε j k) := by
  simp only [mutateX, if_neg h]

/-- A coordinate at an index not joined to the direction is kept. -/
theorem mutateX_of_eq_zero (g : RationalFeed J) {k j : J} (h : j ≠ k) (h0 : g.ε j k = 0)
    (x : J → K) : mutateX g k x j = x j := by
  rw [mutateX_of_ne g h, h0, neg_zero, zpow_zero, mul_one]

/-- If `ε_jk > 0` the coordinate `X_j` is multiplied by `(1 + X_k⁻¹) ^ (-ε_jk)`. -/
theorem mutateX_of_pos (g : RationalFeed J) {k j : J} (h : 0 < g.ε j k) (x : J → K) :
    mutateX g k x j = x j * (1 + (x k)⁻¹) ^ (-g.ε j k) := by
  have hj : j ≠ k := fun e => by rw [e, ε_self] at h; exact lt_irrefl _ h
  rw [mutateX_of_ne g hj, Int.sign_eq_one_of_pos h, zpow_neg_one]

/-- If `ε_jk < 0` the coordinate `X_j` is multiplied by `(1 + X_k) ^ (-ε_jk)`. -/
theorem mutateX_of_neg (g : RationalFeed J) {k j : J} (h : g.ε j k < 0) (x : J → K) :
    mutateX g k x j = x j * (1 + x k) ^ (-g.ε j k) := by
  have hj : j ≠ k := fun e => by rw [e, ε_self] at h; exact lt_irrefl _ h
  rw [mutateX_of_ne g hj, Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]

/-- The column of the direction in the exchange matrix of the mutated feed is the opposite of
the column of the feed. -/
theorem mutation_ε_col (g : RationalFeed J) (k j : J) :
    (mutation g k).ε j k = -g.ε j k := by
  simp [mutation, mutationMatrix]

/-- Birationality: the mutation of the mutated feed in the same direction takes the mutated
point back, when `X_k` and `1 + X_k` do not vanish. -/
theorem mutateX_mutateX (g : RationalFeed J) (k : J) (x : J → K) (hk : x k ≠ 0)
    (h1 : 1 + x k ≠ 0) : mutateX (mutation g k) k (mutateX g k x) = x := by
  have h2 : 1 + (x k)⁻¹ ≠ 0 := by
    have e : 1 + (x k)⁻¹ = (x k)⁻¹ * (1 + x k) := by
      rw [mul_add, mul_one, inv_mul_cancel₀ hk, add_comm]
    rw [e]
    exact mul_ne_zero (inv_ne_zero hk) h1
  funext j
  by_cases hj : j = k
  · subst hj
    rw [mutateX_self, mutateX_self, inv_inv]
  · rw [mutateX_of_ne _ hj, mutateX_self, mutation_ε_col, neg_neg, Int.sign_neg, neg_neg]
    rcases lt_trichotomy (g.ε j k) 0 with h | h | h
    · rw [mutateX_of_neg g h, Int.sign_eq_neg_one_of_neg h, zpow_neg_one, inv_inv, mul_assoc,
        ← zpow_add₀ h1, neg_add_cancel, zpow_zero, mul_one]
    · rw [mutateX_of_eq_zero g hj h, h, zpow_zero, mul_one]
    · rw [mutateX_of_pos g h, Int.sign_eq_one_of_pos h, zpow_one, mul_assoc,
        ← zpow_add₀ h2, neg_add_cancel, zpow_zero, mul_one]

/-- The mutation of feed `X`-tori is the mutation of seed `X`-tori of the seed of the feed. -/
theorem mutateX_eq_xMutation [DecidableEq J] (g : RationalFeed J) (k : J) (x : J → K) :
    mutateX g k x = CoordinateSeed.IsSeedTorusMap.xMutation (toCoordinateSeed g) k x := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [mutateX_self, CoordinateSeed.IsSeedTorusMap.xMutation, if_pos rfl]
  · rw [mutateX_of_ne g hj, CoordinateSeed.IsSeedTorusMap.xMutation, if_neg hj]
    simp only [toCoordinateSeed, Int.floor_intCast]

/-- Value: in type `A₂` the mutation at `0` takes `(2, 5)` to `(1 / 2, 5 * (1 + 2))`. -/
theorem mutateX_typeA2_zero : mutateX typeA2 0 ![(2 : ℚ), 5] = ![1 / 2, 15] := by
  funext j
  fin_cases j
  · change mutateX typeA2 0 ![(2 : ℚ), 5] 0 = 1 / 2
    rw [mutateX_self]
    norm_num
  · change mutateX typeA2 0 ![(2 : ℚ), 5] 1 = 15
    rw [mutateX_of_neg typeA2 (by decide)]
    simp [typeA2]
    norm_num

/-- Value: in type `A₂` the mutation at `1` takes `(2, 5)` to `(2 / (1 + 1 / 5), 1 / 5)`. -/
theorem mutateX_typeA2_one : mutateX typeA2 1 ![(2 : ℚ), 5] = ![5 / 3, 1 / 5] := by
  funext j
  fin_cases j
  · change mutateX typeA2 1 ![(2 : ℚ), 5] 0 = 5 / 3
    rw [mutateX_of_pos typeA2 (by decide)]
    simp [typeA2]
    norm_num
  · change mutateX typeA2 1 ![(2 : ℚ), 5] 1 = 1 / 5
    rw [mutateX_self]
    norm_num

/-- Value: in type `B₂` the mutation at `0` takes `(2, 5)` to `(1 / 2, 5 * (1 + 2) ^ 2)`. -/
theorem mutateX_typeB2_zero : mutateX typeB2 0 ![(2 : ℚ), 5] = ![1 / 2, 45] := by
  funext j
  fin_cases j
  · change mutateX typeB2 0 ![(2 : ℚ), 5] 0 = 1 / 2
    rw [mutateX_self]
    norm_num
  · change mutateX typeB2 0 ![(2 : ℚ), 5] 1 = 45
    rw [mutateX_of_neg typeB2 (by decide)]
    simp [typeB2]
    norm_num

/-- Value: in type `B₂` the mutation at `1` takes `(2, 5)` to `(2 / (1 + 1 / 5), 1 / 5)`: the
exponent is the entry `ε_01 = 1`, not the entry `ε_10 = -2`. -/
theorem mutateX_typeB2_one : mutateX typeB2 1 ![(2 : ℚ), 5] = ![5 / 3, 1 / 5] := by
  funext j
  fin_cases j
  · change mutateX typeB2 1 ![(2 : ℚ), 5] 0 = 5 / 3
    rw [mutateX_of_pos typeB2 (by decide)]
    simp [typeB2]
    norm_num
  · change mutateX typeB2 1 ![(2 : ℚ), 5] 1 = 1 / 5
    rw [mutateX_self]
    norm_num

end Exchange

section Coordinates

variable {I : Type u} [Finite I] {f : RationalFeed I} {K : Type*} [Field K]

/-- The empty sequence of steps gives the identity map of the feed `X`-torus. -/
theorem coordinates_nil (x : I → K) : coordinates x (nil : ClusterTransformation f f) = x :=
  rfl

/-- A sequence followed by an elementary mutation gives the composite with the mutation of feed
`X`-tori. -/
theorem coordinates_mutate {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (k : J) (x : I → K) :
    coordinates x (mutate c k) = mutateX g k (coordinates x c) :=
  rfl

/-- The formula of the source for a relabelling: `σ^* X_{σ j} = X_j`. -/
theorem coordinates_relabel {J J' : Type u} [Finite J] [Finite J'] {g : RationalFeed J}
    {g' : RationalFeed J'} (c : ClusterTransformation f g) (σ : J ≃ J')
    (h : IsRelabelling σ g g') (x : I → K) (j : J) :
    coordinates x (relabel c σ h) (σ j) = coordinates x c j := by
  change coordinates x c (σ.symm (σ j)) = coordinates x c j
  rw [Equiv.symm_apply_apply]

/-- The formula of the source for an elementary mutation, at the direction:
`μ_k^* X_k = X_k⁻¹`. -/
theorem coordinates_mutate_self {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (k : J) (x : I → K) :
    coordinates x (mutate c k) k = (coordinates x c k)⁻¹ :=
  mutateX_self g k _

/-- The formula of the source for an elementary mutation, away from the direction:
`μ_k^* X_j = X_j * (1 + X_k ^ (-sgn ε_jk)) ^ (-ε_jk)`. -/
theorem coordinates_mutate_of_ne {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) {k j : J} (h : j ≠ k) (x : I → K) :
    coordinates x (mutate c k) j =
      coordinates x c j * (1 + coordinates x c k ^ (-Int.sign (g.ε j k))) ^ (-g.ε j k) :=
  mutateX_of_ne g h _

/-- Value: in type `A₂` the mutation at `0` takes `(2, 5)` to `(1 / 2, 15)`. -/
theorem coordinates_typeA2 :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeA2 typeA2) 0) =
      ![1 / 2, 15] :=
  mutateX_typeA2_zero

/-- Value: in type `A₂` the mutation at `1` takes `(2, 5)` to `(5 / 3, 1 / 5)`. -/
theorem coordinates_typeA2_one :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeA2 typeA2) 1) =
      ![5 / 3, 1 / 5] :=
  mutateX_typeA2_one

/-- Value: in type `B₂` the mutation at `0` takes `(2, 5)` to `(1 / 2, 5 * (1 + 2) ^ 2)`. -/
theorem coordinates_typeB2_zero :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeB2 typeB2) 0) =
      ![1 / 2, 45] :=
  mutateX_typeB2_zero

/-- Value: in type `B₂` the mutation at `1` takes `(2, 5)` to `(2 / (1 + 1 / 5), 1 / 5)`: the
exponent is the entry `ε_01 = 1`, not the entry `ε_10 = -2`. -/
theorem coordinates_typeB2_one :
    coordinates ![(2 : ℚ), 5] (mutate (nil : ClusterTransformation typeB2 typeB2) 1) =
      ![5 / 3, 1 / 5] :=
  mutateX_typeB2_one

/-- The exchange matrix of the mutation at `1` of the feed of type `A₃`, in the column `0`: the
arrow at `1` is reversed and an arrow from `0` to `2` appears. -/
theorem mutation_typeA3_col (j : Fin 3) :
    (mutation typeA3 1).ε j 0 = ![0, 1, -1] j := by
  fin_cases j <;> simp [mutation, mutationMatrix, typeA3]

/-- Value: in type `A₃` the mutation at `1` followed by the mutation at `0` takes `(1, 1, 1)`
to `(1 / 2, 1, 2)` and then to `(2, 1 / 3, 3)`: the second mutation is that of the mutated
feed, in which `0` has an arrow to `2`; in the feed of type `A₃` the index `2` is not joined to
`0` and the last coordinate would stay `2`. -/
theorem coordinates_typeA3 :
    coordinates ![(1 : ℚ), 1, 1]
      (mutate (mutate (nil : ClusterTransformation typeA3 typeA3) 1) 0) = ![2, 1 / 3, 3] := by
  have h1 : mutateX typeA3 1 ![(1 : ℚ), 1, 1] = ![1 / 2, 1, 2] := by
    funext j
    fin_cases j
    · change mutateX typeA3 1 ![(1 : ℚ), 1, 1] 0 = 1 / 2
      rw [mutateX_of_pos typeA3 (by decide)]
      simp [typeA3]
      norm_num
    · change mutateX typeA3 1 ![(1 : ℚ), 1, 1] 1 = 1
      rw [mutateX_self]
      norm_num
    · change mutateX typeA3 1 ![(1 : ℚ), 1, 1] 2 = 2
      rw [mutateX_of_neg typeA3 (by decide)]
      simp [typeA3]
      norm_num
  rw [coordinates_mutate, coordinates_mutate, coordinates_nil, h1]
  funext j
  fin_cases j
  · change mutateX (mutation typeA3 1) 0 ![(1 / 2 : ℚ), 1, 2] 0 = 2
    rw [mutateX_self]
    norm_num
  · have e1 : (mutation typeA3 1).ε 1 0 = 1 := mutation_typeA3_col 1
    change mutateX (mutation typeA3 1) 0 ![(1 / 2 : ℚ), 1, 2] 1 = 1 / 3
    rw [mutateX_of_pos _ (by rw [e1]; decide), e1]
    norm_num
  · have e2 : (mutation typeA3 1).ε 2 0 = -1 := mutation_typeA3_col 2
    change mutateX (mutation typeA3 1) 0 ![(1 / 2 : ℚ), 1, 2] 2 = 3
    rw [mutateX_of_neg _ (by rw [e2]; decide), e2]
    change (2 : ℚ) * (1 + 1 / 2) ^ (-(-1 : ℤ)) = 3
    norm_num

/-- Value: the relabelling of the feed of type `A₃` by the rotation `0 ↦ 1 ↦ 2 ↦ 0` takes
`(1, 2, 3)` to `(3, 1, 2)`: the coordinate at `0` goes to the coordinate at `1`. -/
theorem coordinates_finRotate (g : RationalFeed (Fin 3))
    (h : IsRelabelling (finRotate 3) typeA3 g) :
    coordinates ![(1 : ℚ), 2, 3]
      (relabel (nil : ClusterTransformation typeA3 typeA3) (finRotate 3) h) = ![3, 1, 2] := by
  funext j
  fin_cases j <;> rfl

/-- The quotients of polynomials with positive values at `(1, …, 1)` are closed under powers
with integer exponents. -/
theorem isPositiveAtOne_zpow {I : Type u} {y : FractionRing (MvPolynomial I ℤ)}
    (hy : IsPositiveAtOne y) (n : ℤ) : IsPositiveAtOne (y ^ n) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hy.pow m
  | negSucc m =>
    rw [zpow_negSucc]
    exact (hy.pow _).inv

/-- The cluster coordinates are defined and are not zero: the pullback of every coordinate
along a feed cluster transformation is a quotient of two polynomials with positive values at
the point with all coordinates `1`, so no division by `0` occurs in
`Cluster.RationalFeed.clusterXVariety.regularFunctions`. -/
theorem isPositiveAtOne_coordinates {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) : ∀ j, IsPositiveAtOne (coordinates coordinate c j) := by
  induction c with
  | nil =>
    exact fun j => ⟨MvPolynomial.X j, 1, by simp, by simp, by rw [map_one, mul_one]; rfl⟩
  | mutate c k ih =>
    intro j
    by_cases hj : j = k
    · subst hj
      rw [coordinates_mutate, mutateX_self]
      exact (ih j).inv
    · rw [coordinates_mutate, mutateX_of_ne _ hj]
      exact (ih j).mul (isPositiveAtOne_zpow (isPositiveAtOne_one.add
        (isPositiveAtOne_zpow (ih k) _)) _)
  | relabel c σ h ih => exact fun j => ih (σ.symm j)

/-- The cluster coordinates are not zero. -/
theorem coordinates_coordinate_ne_zero {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (j : J) : coordinates coordinate c j ≠ 0 :=
  (isPositiveAtOne_coordinates c j).ne_zero

/-- At the generic point of the first torus, a mutation followed by the mutation of the mutated
feed in the same direction gives the cluster coordinates of the sequence before them. -/
theorem coordinates_mutate_mutate_coordinate {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) (k : J) :
    coordinates coordinate (mutate (mutate c k) k) = coordinates coordinate c :=
  mutateX_mutateX g k _ (coordinates_coordinate_ne_zero c k)
    (isPositiveAtOne_one.add (isPositiveAtOne_coordinates c k)).ne_zero

end Coordinates

section Ring

/-- A regular function is a Laurent polynomial with integer coefficients in the cluster
coordinates of every feed equivalent to the given one. -/
theorem regularFunctions_le {I : Type u} [Finite I] (f : RationalFeed I) {J : Type u} [Finite J]
    {g : RationalFeed J} (c : ClusterTransformation f g) :
    regularFunctions f ≤ Subring.closure (Set.range (coordinates coordinate c) ∪
      Set.range fun j => (coordinates coordinate c j)⁻¹) :=
  iInf_le_of_le J (iInf_le_of_le ‹Finite J› (iInf_le_of_le g (iInf_le _ c)))

/-- The regular functions are the rational functions on the first torus that are Laurent
polynomials in the cluster coordinates of all the feeds. -/
theorem mem_regularFunctions_iff {I : Type u} [Finite I] (f : RationalFeed I)
    {z : FractionRing (MvPolynomial I ℤ)} :
    z ∈ regularFunctions f ↔ ∀ (J : Type u) [Finite J] (g : RationalFeed J)
      (c : ClusterTransformation f g), z ∈ Subring.closure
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

/-- Non-example: `1 / (1 + X_i)` is not a regular function: it has a pole on the first
torus. -/
theorem inv_one_add_notMem_regularFunctions {I : Type u} [Fintype I] (f : RationalFeed I) (i : I) :
    (1 + coordinate i)⁻¹ ∉ regularFunctions f :=
  fun h => inv_one_add_notMem_closure i (regularFunctions_le_laurent f h)

/-- For a feed with exchange matrix `0`, every feed equivalent to it has exchange matrix `0`,
and each of its cluster coordinates is `X_i` or `1 / X_i` for the corresponding index `i`. -/
theorem coordinates_of_ε_eq_zero {I : Type u} [Finite I] {f : RationalFeed I} (hf : f.ε = 0)
    {J : Type u} [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g) :
    g.ε = 0 ∧ ∃ e : J ≃ I, ∀ j, coordinates coordinate c j = coordinate (e j) ∨
      coordinates coordinate c j = (coordinate (e j))⁻¹ := by
  induction c with
  | nil => exact ⟨hf, Equiv.refl I, fun j => Or.inl rfl⟩
  | mutate c k ih =>
    obtain ⟨hg, e, he⟩ := ih
    refine ⟨?_, e, fun j => ?_⟩
    · ext i j
      simp [mutation, mutationMatrix, hg]
    · by_cases hj : j = k
      · subst hj
        rw [coordinates_mutate, mutateX_self]
        rcases he j with h | h
        · exact Or.inr (congrArg Inv.inv h)
        · exact Or.inl (by rw [h, inv_inv])
      · rw [coordinates_mutate, mutateX_of_eq_zero _ hj (by rw [hg]; rfl)]
        exact he j
  | relabel c σ h ih =>
    obtain ⟨hg, e, he⟩ := ih
    refine ⟨?_, σ.symm.trans e, fun j => he (σ.symm j)⟩
    ext i j
    have h1 := h.1 (σ.symm i) (σ.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [h1, hg]
    rfl

/-- Example: for a feed with exchange matrix `0` the cluster `X`-variety is the first torus:
the regular functions are the Laurent polynomials with integer coefficients in the coordinates
`X_i`. All the tori are glued along the isomorphisms that invert some of the coordinates. -/
theorem regularFunctions_of_ε_eq_zero {I : Type u} [Finite I] (f : RationalFeed I) (hf : f.ε = 0) :
    regularFunctions f = Subring.closure (Set.range (coordinate : I → _) ∪
      Set.range fun i : I => (coordinate i)⁻¹) := by
  refine le_antisymm (regularFunctions_le_laurent f) fun z hz => ?_
  rw [mem_regularFunctions_iff]
  intro J _ g c
  obtain ⟨-, e, he⟩ := coordinates_of_ε_eq_zero hf c
  refine Subring.closure_le.2 ?_ hz
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rcases he (e.symm i) with h | h <;> rw [Equiv.apply_symm_apply] at h
    · exact Subring.subset_closure (Or.inl ⟨_, h⟩)
    · exact Subring.subset_closure
        (Or.inr ⟨e.symm i, (congrArg Inv.inv h).trans (inv_inv _)⟩)
  · rcases he (e.symm i) with h | h <;> rw [Equiv.apply_symm_apply] at h
    · exact Subring.subset_closure (Or.inr ⟨e.symm i, congrArg Inv.inv h⟩)
    · exact Subring.subset_closure (Or.inl ⟨_, h⟩)

/-- In type `A₁` the coordinate `X` and its inverse are regular functions on the cluster
`X`-variety. -/
theorem coordinate_mem_regularFunctions_typeA1 :
    coordinate (0 : Fin 1) ∈ regularFunctions typeA1 ∧
      (coordinate (0 : Fin 1))⁻¹ ∈ regularFunctions typeA1 := by
  rw [regularFunctions_of_ε_eq_zero typeA1 rfl]
  exact ⟨Subring.subset_closure (Or.inl ⟨0, rfl⟩), Subring.subset_closure (Or.inr ⟨0, rfl⟩)⟩

/-- In type `A₂`, a Laurent polynomial `z` with integer coefficients in the cluster coordinates
`1 / X_0` and `X_1 * (1 + X_0)` of the mutated feed has a value in `ℤ[1 / 2]` at the point
`(X_0, X_1) = (2, 1 / 3)`, where these coordinates are `1 / 2` and `1`: the product
`z * (X_0 * X_1 * (1 + X_0)) ^ n` is for some `n` a polynomial whose value at the point becomes
an integer after multiplication by a power of `2`. -/
theorem exists_of_mem_closure_typeA2 {z : FractionRing (MvPolynomial (Fin 2) ℤ)}
    (hz : z ∈ Subring.closure (Set.range (mutateX typeA2 0 coordinate) ∪
      Set.range fun j => (mutateX typeA2 0 coordinate j)⁻¹)) :
    ∃ (n : ℕ) (p : MvPolynomial (Fin 2) ℤ),
      z * (coordinate 0 * coordinate 1 * (1 + coordinate 0)) ^ n =
        algebraMap (MvPolynomial (Fin 2) ℤ) _ p ∧
      ∃ (m : ℕ) (c : ℤ), MvPolynomial.aeval (![2, 1 / 3] : Fin 2 → ℚ) p * 2 ^ m = c := by
  have h0 : coordinate (0 : Fin 2) ≠ 0 := algebraMap_X_ne_zero 0
  have h1 : coordinate (1 : Fin 2) ≠ 0 := algebraMap_X_ne_zero 1
  have h2 : 1 + coordinate (0 : Fin 2) ≠ 0 :=
    (isPositiveAtOne_one.add (isPositiveAtOne_coordinates
      (nil : ClusterTransformation typeA2 typeA2) 0)).ne_zero
  have hy0 : mutateX typeA2 0 (coordinate : Fin 2 → _) 0 = (coordinate 0)⁻¹ :=
    mutateX_self _ _ _
  have hy1 : mutateX typeA2 0 (coordinate : Fin 2 → _) 1 =
      coordinate 1 * (1 + coordinate 0) := by
    rw [mutateX_of_neg typeA2 (by decide)]
    simp [typeA2]
  have hD : MvPolynomial.aeval (![2, 1 / 3] : Fin 2 → ℚ)
      (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 + MvPolynomial.X 0) :
        MvPolynomial (Fin 2) ℤ) = 2 := by
    simp
    norm_num
  induction hz using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · fin_cases j
      · refine ⟨1, MvPolynomial.X 1 * (1 + MvPolynomial.X 0), ?_, 0, 1, ?_⟩
        · change mutateX typeA2 0 (coordinate : Fin 2 → _) 0 * _ = _
          rw [hy0, pow_one, map_mul, map_add, map_one]
          field_simp
        · simp
          norm_num
      · refine ⟨0, MvPolynomial.X 1 * (1 + MvPolynomial.X 0), ?_, 0, 1, ?_⟩
        · change mutateX typeA2 0 (coordinate : Fin 2 → _) 1 * _ = _
          rw [hy1, pow_zero, mul_one, map_mul, map_add, map_one]
        · simp
          norm_num
    · fin_cases j
      · refine ⟨0, MvPolynomial.X 0, ?_, 0, 2, ?_⟩
        · change (mutateX typeA2 0 (coordinate : Fin 2 → _) 0)⁻¹ * _ = _
          rw [hy0, inv_inv, pow_zero, mul_one]
        · simp
      · refine ⟨1, MvPolynomial.X 0, ?_, 0, 2, ?_⟩
        · change (mutateX typeA2 0 (coordinate : Fin 2 → _) 1)⁻¹ * _ = _
          rw [hy1, pow_one]
          field_simp
        · simp
  | zero => exact ⟨0, 0, by rw [zero_mul, map_zero], 0, 0, by simp⟩
  | one => exact ⟨0, 1, by rw [pow_zero, mul_one, map_one], 0, 1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨n, p, hp, a, c, hc⟩ := hy
    obtain ⟨m, q, hq, b, d, hd⟩ := hz
    refine ⟨n + m, p * (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 + MvPolynomial.X 0)) ^ m +
      q * (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 + MvPolynomial.X 0)) ^ n, ?_,
      a + b, c * 2 ^ (m + b) + d * 2 ^ (n + a), ?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_add, map_one,
        ← hp, ← hq]
      ring
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hD]
      push_cast
      rw [← hc, ← hd]
      ring
  | neg y _ hy =>
    obtain ⟨n, p, hp, a, c, hc⟩ := hy
    exact ⟨n, -p, by rw [map_neg, ← hp, neg_mul], a, -c, by
      rw [map_neg, neg_mul, hc, Int.cast_neg]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨n, p, hp, a, c, hc⟩ := hy
    obtain ⟨m, q, hq, b, d, hd⟩ := hz
    refine ⟨n + m, p * q, ?_, a + b, c * d, ?_⟩
    · rw [map_mul, ← hp, ← hq]
      ring
    · rw [map_mul]
      push_cast
      rw [← hc, ← hd]
      ring

/-- Non-example: in type `A₂` the coordinate `X_1` of the first torus is not a regular function
on the cluster `X`-variety: in the cluster coordinates `X_0' = 1 / X_0` and
`X_1' = X_1 * (1 + X_0)` of the mutated feed it is `X_1' * X_0' / (1 + X_0')`. The variety is
not the first torus. -/
theorem coordinate_notMem_regularFunctions_typeA2 :
    coordinate (1 : Fin 2) ∉ regularFunctions typeA2 := by
  intro h
  have h1 := regularFunctions_le typeA2 (mutate nil 0) h
  rw [coordinates_mutate, coordinates_nil] at h1
  obtain ⟨n, p, hp, m, c, hc⟩ := exists_of_mem_closure_typeA2 h1
  have h2 : algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
      (MvPolynomial.X 1 * (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 + MvPolynomial.X 0)) ^ n) =
        algebraMap (MvPolynomial (Fin 2) ℤ) _ p := by
    rw [← hp, map_mul, map_pow, map_mul, map_mul, map_add, map_one]
  have h3 := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _ h2
  have hD : MvPolynomial.aeval (![2, 1 / 3] : Fin 2 → ℚ)
      (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 + MvPolynomial.X 0) :
        MvPolynomial (Fin 2) ℤ) = 2 := by
    simp
    norm_num
  rw [← h3, map_mul, map_pow, hD, MvPolynomial.aeval_X] at hc
  have h4 : ((2 : ℤ) ^ (n + m) : ℚ) = ((3 * c : ℤ) : ℚ) := by
    push_cast
    rw [← hc, pow_add]
    simp
    ring
  have h5 : (2 : ℤ) ^ (n + m) = 3 * c := by exact_mod_cast h4
  have h6 : ((3 : ℕ) : ℤ) ∣ 2 := Int.Prime.dvd_pow' Nat.prime_three ⟨c, h5⟩
  norm_num at h6

/-- Value: the regular functions on the cluster `X`-variety of the feed on the empty set are
the integers. -/
theorem regularFunctions_typeEmpty : regularFunctions typeEmpty = ⊥ := by
  refine le_antisymm ((regularFunctions_le_laurent typeEmpty).trans ?_) bot_le
  rw [Set.range_eq_empty, Set.range_eq_empty, Set.union_empty, Subring.closure_empty]

end Ring

section Variety

open AlgebraicGeometry CategoryTheory

/-- The cluster `X`-variety is an affine scheme: it is an affine closure. -/
theorem isAffine_clusterXVariety {I : Type u} [Finite I] (f : RationalFeed I) :
    IsAffine (clusterXVariety f) := by
  unfold clusterXVariety
  infer_instance

/-- The ring of regular functions of the cluster `X`-variety is the ring of the rational
functions on the first torus that are regular on all the tori. -/
theorem nonempty_Γ_clusterXVariety_iso {I : Type u} [Finite I] (f : RationalFeed I) :
    Nonempty (Γ(clusterXVariety f, ⊤) ≅ CommRingCat.of (regularFunctions f)) :=
  ⟨Scheme.ΓSpecIso _⟩

/-- Value: the cluster `X`-variety of the feed on the empty set is the spectrum of the
integers: the only torus is the torus of rank `0`. -/
theorem nonempty_clusterXVariety_typeEmpty_iso :
    Nonempty (clusterXVariety typeEmpty ≅ Spec (CommRingCat.of ℤ)) := by
  have hinj : Function.Injective
      (Int.castRingHom (FractionRing (MvPolynomial (Fin 0) ℤ))).rangeRestrict :=
    fun a b h => Int.cast_injective (congrArg Subtype.val h)
  have e₀ : ℤ ≃+* (⊥ : Subring (FractionRing (MvPolynomial (Fin 0) ℤ))) :=
    RingEquiv.ofBijective (Int.castRingHom _).rangeRestrict
      ⟨hinj, RingHom.rangeRestrict_surjective _⟩
  have e : ℤ ≃+* regularFunctions typeEmpty :=
    e₀.trans (RingEquiv.subringCongr regularFunctions_typeEmpty.symm)
  exact ⟨Scheme.Spec.mapIso e.toCommRingCatIso.op⟩

/-- Non-example: the cluster `X`-variety of the feed of type `A₁` is not the spectrum of the
integers: the coordinate `X` is a regular function on it that is not constant. -/
theorem not_nonempty_clusterXVariety_typeA1_iso :
    ¬ Nonempty (clusterXVariety typeA1 ≅ Spec (CommRingCat.of ℤ)) := by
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

/-- The regular functions on the cluster `X`-variety as rational functions on the feed `X`-torus
of the feed: the ring homomorphism from the ring of global sections of the variety to the field
of rational functions of the first torus. -/
noncomputable def xFunctionOfSection {I : Type u} [Finite I] (f : RationalFeed I) :
    Γ(clusterXVariety f, ⊤) →+* FractionRing (MvPolynomial I ℤ) :=
  (regularFunctions f).subtype.comp (Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom.hom

/-- A regular function on the cluster `X`-variety is determined by its restriction to the first
torus: the torus is dense in the variety. -/
theorem xFunctionOfSection_injective {I : Type u} [Finite I] (f : RationalFeed I) :
    Function.Injective (xFunctionOfSection f) :=
  (Subtype.val_injective).comp
    (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom).1

/-- The regular functions on the cluster `X`-variety are the rational functions on the first
torus that are regular on all the tori. -/
theorem range_xFunctionOfSection {I : Type u} [Finite I] (f : RationalFeed I) :
    (xFunctionOfSection f).range = regularFunctions f := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ((Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom.hom s).2
  · intro hz
    obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (regularFunctions f))).hom).2 ⟨z, hz⟩
    exact ⟨s, congrArg Subtype.val hs⟩

/-- A rational function on the first torus is a regular function on the cluster `X`-variety
exactly when it is a Laurent polynomial with integer coefficients in the coordinates of the feed
`X`-torus of every feed equivalent to the given one. -/
theorem mem_range_xFunctionOfSection_iff {I : Type u} [Finite I] (f : RationalFeed I)
    {z : FractionRing (MvPolynomial I ℤ)} :
    z ∈ (xFunctionOfSection f).range ↔ ∀ (J : Type u) [Finite J] (g : RationalFeed J)
      (c : ClusterTransformation f g), z ∈ Subring.closure
        (Set.range (coordinates coordinate c) ∪
          Set.range fun j => (coordinates coordinate c j)⁻¹) := by
  rw [range_xFunctionOfSection, mem_regularFunctions_iff]

/-- Non-example: the constant `1 / 2` is not a regular function on the cluster `X`-variety: the
variety is a scheme over the integers. -/
theorem inv_two_notMem_range_xFunctionOfSection {I : Type u} [Fintype I] (f : RationalFeed I) :
    (2 : FractionRing (MvPolynomial I ℤ))⁻¹ ∉ (xFunctionOfSection f).range := by
  rw [range_xFunctionOfSection]
  exact inv_two_notMem_regularFunctions f

/-- Non-example: `1 / (1 + X_i)` is not a regular function on the cluster `X`-variety. -/
theorem inv_one_add_notMem_range_xFunctionOfSection {I : Type u} [Fintype I]
    (f : RationalFeed I) (i : I) : (1 + coordinate i)⁻¹ ∉ (xFunctionOfSection f).range := by
  rw [range_xFunctionOfSection]
  exact inv_one_add_notMem_regularFunctions f i

/-- Example: for a feed with exchange matrix `0` the regular functions on the cluster
`X`-variety are the Laurent polynomials with integer coefficients in the coordinates `X_i` of
the first torus. -/
theorem range_xFunctionOfSection_of_ε_eq_zero {I : Type u} [Finite I] (f : RationalFeed I)
    (hf : f.ε = 0) : (xFunctionOfSection f).range = Subring.closure
      (Set.range (coordinate : I → _) ∪ Set.range fun i : I => (coordinate i)⁻¹) := by
  rw [range_xFunctionOfSection, regularFunctions_of_ε_eq_zero f hf]

/-- Value: the cluster `X`-variety of a feed with exchange matrix `0`, such as the feed of type
`A₁`, is the first torus, the spectrum of the ring of Laurent polynomials with integer
coefficients in the coordinates `X_i`. -/
theorem nonempty_clusterXVariety_iso_of_ε_eq_zero {I : Type u} [Finite I] (f : RationalFeed I)
    (hf : f.ε = 0) : Nonempty (clusterXVariety f ≅ Spec (CommRingCat.of (Subring.closure
      (Set.range (coordinate : I → FractionRing (MvPolynomial I ℤ)) ∪
        Set.range fun i : I => (coordinate i)⁻¹)))) :=
  ⟨Scheme.Spec.mapIso
    (RingEquiv.subringCongr (regularFunctions_of_ε_eq_zero f hf)).symm.toCommRingCatIso.op⟩

/-- Value: on the cluster `X`-variety of the feed of type `A₁` the coordinate `X` of the first
torus is an invertible regular function, with the inverse `1 / X`, the coordinate of the mutated
torus. -/
theorem sections_typeA1 :
    ∃ s s' : Γ(clusterXVariety typeA1, ⊤), xFunctionOfSection typeA1 s = coordinate 0 ∧
      xFunctionOfSection typeA1 s' = (coordinate 0)⁻¹ ∧ s * s' = 1 := by
  have h := range_xFunctionOfSection typeA1
  obtain ⟨s, hs⟩ : coordinate (0 : Fin 1) ∈ (xFunctionOfSection typeA1).range :=
    h ▸ coordinate_mem_regularFunctions_typeA1.1
  obtain ⟨s', hs'⟩ : (coordinate (0 : Fin 1))⁻¹ ∈ (xFunctionOfSection typeA1).range :=
    h ▸ coordinate_mem_regularFunctions_typeA1.2
  refine ⟨s, s', hs, hs', xFunctionOfSection_injective typeA1 ?_⟩
  rw [map_mul, hs, hs', map_one, mul_inv_cancel₀ (algebraMap_X_ne_zero 0)]

/-- Non-example: in type `A₂` the coordinate `X_1` of the first torus is not a regular function
on the cluster `X`-variety: the variety is not the first torus. -/
theorem coordinate_notMem_range_xFunctionOfSection_typeA2 :
    coordinate (1 : Fin 2) ∉ (xFunctionOfSection typeA2).range := by
  rw [range_xFunctionOfSection]
  exact coordinate_notMem_regularFunctions_typeA2

end Functions

end Cluster.FeedXVarietySanity

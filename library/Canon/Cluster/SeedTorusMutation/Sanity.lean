import Canon.Cluster.SeedTorusMutation
import Canon.Cluster.CoordinateSeed.Mutation.Sanity
import Canon.Cluster.EnsembleMap
import Canon.Lemmas.Cluster.CoordinateSeedFloor
import Canon.Lemmas.Cluster.EnsembleMutation
import Canon.Lemmas.Cluster.SeedMutation
import Canon.Skein.Cluster.FockGoncharov.ElementaryMap
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the mutations and isomorphisms of seed tori on points

The relation `Cluster.CoordinateSeed.IsSeedTorusMap` between two seeds and a pair of maps of
their seed tori is checked on the following.

* Values: the maps of the mutation of the seed of type `A₁`, the degenerate case with
  `A ↦ 2 / A`; the maps of the two mutations of the seed of type `B₂`, whose exchange function
  is not skew-symmetric; the maps of the isomorphism that exchanges the vertices of the seed of
  type `A₂`; the identity maps of any seed.
* Types `A₁` and `B₂` computed: the maps from the tori of these seeds are exactly the listed
  ones; a mutation changes the seed of type `B₂`, and no map leads from the seed of type `A₂` to
  the seed of type `B₂`.
* Frozen vertices are not mutated: a seed all of whose vertices are frozen has only the maps of
  its isomorphisms.
* Positivity and birationality: the maps take points with positive real coordinates to such
  points, and on them they are undone by maps of the same kind in the other direction.
* The cluster ensemble map: the monomial maps `X_i = ∏_j A_j ^ ε_ij` of the two seeds take the
  map of `A`-tori to the map of `X`-tori.

The formulas `Cluster.CoordinateSeed.IsSeedTorusMap.xMutation` and
`Cluster.CoordinateSeed.IsSeedTorusMap.aMutation` of a mutation are checked on their own as well.

* The seeds of the types `A₁`, `A₂` and `B₂`: the coordinates of the images are computed.
* Birationality: the mutation of the mutated seed in the same direction undoes the mutation,
  where no denominator vanishes.
* The pentagon: on the seed of type `A₂` five mutations in the directions `0, 1, 0, 1, 0` give
  the isomorphism of the tori that exchanges the two vertices.
* Isomorphisms of seeds: the isomorphism of the seed tori of a bijection `σ` of the vertices,
  with `σ^* X'_{σ i} = X_i`, commutes with the mutations.
* What the maps are not: a mutation of the `X`-torus of the seed of type `A₂` is not a
  homomorphism of tori and is not the identity, and the two mutations differ.
* The torus: at the coordinate functions of the split torus the mutation of
  the `X`-torus gives the pullbacks of the characters of the mutated basis along the elementary
  positive birational isomorphism `AlgebraicGeometry.PositiveTorus.elementaryIso`.
-/

namespace Cluster.SeedTorusMutationSanity

open CoordinateSeed

section Values

variable {K : Type*} [Semifield K]

/-- Type `A₁`, the degenerate case: the mutation of the `X`-torus inverts the coordinate. -/
theorem xMutation_typeA1 (x : Fin 1 → K) :
    IsSeedTorusMap.xMutation typeA1 0 x = fun _ => (x 0)⁻¹ := by
  funext i
  fin_cases i
  simp [IsSeedTorusMap.xMutation]

/-- Type `A₁`, the degenerate case: the right-hand side of the exchange relation is `2`. -/
theorem aMutation_typeA1 (a : Fin 1 → K) :
    IsSeedTorusMap.aMutation typeA1 0 a = fun _ => 2 / a 0 := by
  funext i
  fin_cases i
  simp [IsSeedTorusMap.aMutation, one_add_one_eq_two]

/-- Type `A₂`, direction `0`: `X_0' = X_0⁻¹` and `X_1' = X_1 (1 + X_0)`. -/
theorem xMutation_typeA2_zero (x : Fin 2 → K) :
    IsSeedTorusMap.xMutation typeA2 0 x = ![(x 0)⁻¹, x 1 * (1 + x 0)] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.xMutation]

/-- Type `A₂`, direction `1`: `X_0' = X_0 (1 + X_1⁻¹)⁻¹` and `X_1' = X_1⁻¹`. -/
theorem xMutation_typeA2_one (x : Fin 2 → K) :
    IsSeedTorusMap.xMutation typeA2 1 x = ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.xMutation]

/-- Type `A₂`, direction `0`: `A_0 A_0' = A_1 + 1` and `A_1' = A_1`. -/
theorem aMutation_typeA2_zero (a : Fin 2 → K) :
    IsSeedTorusMap.aMutation typeA2 0 a = ![(a 1 + 1) / a 0, a 1] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.aMutation, Fin.prod_univ_two]

/-- Type `A₂`, direction `1`: `A_0' = A_0` and `A_1 A_1' = 1 + A_0`. -/
theorem aMutation_typeA2_one (a : Fin 2 → K) :
    IsSeedTorusMap.aMutation typeA2 1 a = ![a 0, (1 + a 0) / a 1] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.aMutation, Fin.prod_univ_two]

/-- Type `B₂`, direction `0`: `X_0' = X_0⁻¹` and `X_1' = X_1 (1 + X_0) ^ 2`. -/
theorem xMutation_typeB2_zero (x : Fin 2 → K) :
    IsSeedTorusMap.xMutation typeB2 0 x = ![(x 0)⁻¹, x 1 * (1 + x 0) ^ 2] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.xMutation, show Int.sign 2 = 1 from rfl]

/-- Type `B₂`, direction `1`: `X_0' = X_0 (1 + X_1⁻¹)⁻¹` and `X_1' = X_1⁻¹`. -/
theorem xMutation_typeB2_one (x : Fin 2 → K) :
    IsSeedTorusMap.xMutation typeB2 1 x = ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.xMutation]

/-- Type `B₂`, direction `0`: `A_0 A_0' = A_1 + 1` and `A_1' = A_1`. -/
theorem aMutation_typeB2_zero (a : Fin 2 → K) :
    IsSeedTorusMap.aMutation typeB2 0 a = ![(a 1 + 1) / a 0, a 1] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.aMutation, Fin.prod_univ_two]

/-- Type `B₂`, direction `1`: `A_0' = A_0` and `A_1 A_1' = 1 + A_0 ^ 2`. -/
theorem aMutation_typeB2_one (a : Fin 2 → K) :
    IsSeedTorusMap.aMutation typeB2 1 a = ![a 0, (1 + a 0 ^ 2) / a 1] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.aMutation, Fin.prod_univ_two]

end Values

section Birational

variable {I : Type*} {K : Type*} [Semifield K]

/-- The source's formulas for the mutation of the `X`-torus: `X_k' = X_k⁻¹`. -/
theorem xMutation_self [Finite I] [DecidableEq I] (s : CoordinateSeed I) (k : I) (x : I → K) :
    IsSeedTorusMap.xMutation s k x k = (x k)⁻¹ :=
  if_pos rfl

/-- When `ε_ik = 0` the coordinate `X_i` is kept: the degenerate case, where this holds for all
`i`. -/
theorem xMutation_of_floor_eq_zero [Finite I] [DecidableEq I] (s : CoordinateSeed I) {k i : I}
    (h : ⌊s.ε i k⌋ = 0) (hik : i ≠ k) (x : I → K) : IsSeedTorusMap.xMutation s k x i = x i := by
  unfold IsSeedTorusMap.xMutation
  rw [if_neg hik, h, neg_zero, zpow_zero, mul_one]

/-- The mutation of the `X`-torus is birational: the mutation of the mutated seed in the same
direction takes the image of a point back to the point, when `X_k` and `1 + X_k` do not vanish
at it. -/
theorem xMutation_mutate_xMutation [Finite I] [DecidableEq I] (s : CoordinateSeed I) {k : I}
    (hk : k ∉ s.frozen) (x : I → K) (hx : x k ≠ 0) (h1 : 1 + x k ≠ 0) :
    IsSeedTorusMap.xMutation (s.mutate k hk) k (IsSeedTorusMap.xMutation s k x) = x := by
  have h2 : 1 + (x k)⁻¹ ≠ 0 := by
    have e : 1 + (x k)⁻¹ = (x k)⁻¹ * (x k + 1) := by
      rw [mul_add, inv_mul_cancel₀ hx, mul_one]
    rw [e, add_comm]
    exact mul_ne_zero (inv_ne_zero hx) h1
  funext i
  unfold IsSeedTorusMap.xMutation
  by_cases hik : i = k
  · rw [if_pos hik, if_pos rfl, inv_inv, hik]
  · rw [if_neg hik, if_pos rfl, if_neg hik, floor_mutate_ε_right, neg_neg, Int.sign_neg, neg_neg,
      inv_zpow', mul_assoc]
    rcases lt_trichotomy ⌊s.ε i k⌋ 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, ← zpow_add₀ h1, neg_add_cancel,
        zpow_zero, mul_one]
    · rw [h, neg_zero, zpow_zero, mul_one, mul_one]
    · rw [Int.sign_eq_one_of_pos h, zpow_neg_one, ← zpow_add₀ h2, neg_add_cancel, zpow_zero,
        mul_one]

/-- The source's formulas for the mutation of the `A`-torus: `A_i' = A_i` for `i ≠ k`. -/
theorem aMutation_of_ne [Fintype I] [DecidableEq I] (s : CoordinateSeed I) {k i : I}
    (hik : i ≠ k) (a : I → K) : IsSeedTorusMap.aMutation s k a i = a i :=
  Function.update_of_ne hik _ _

/-- The source's formulas for the mutation of the `A`-torus: the exchange relation
`A_k A_k' = ∏_{ε_kj > 0} A_j ^ ε_kj + ∏_{ε_kj < 0} A_j ^ (-ε_kj)`, the products being taken over
the vertices `j` with `ε_kj` positive and with `ε_kj` negative. -/
theorem aMutation_exchange [Fintype I] [DecidableEq I] (s : CoordinateSeed I) (k : I)
    (a : I → K) (ha : a k ≠ 0) :
    a k * IsSeedTorusMap.aMutation s k a k =
      ∏ j ∈ Finset.univ.filter fun j => 0 < ⌊s.ε k j⌋, a j ^ ⌊s.ε k j⌋ +
        ∏ j ∈ Finset.univ.filter fun j => ⌊s.ε k j⌋ < 0, a j ^ (-⌊s.ε k j⌋) := by
  unfold IsSeedTorusMap.aMutation
  rw [Function.update_self, mul_div_cancel₀ _ ha, Finset.prod_filter, Finset.prod_filter]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : 0 < ⌊s.ε k j⌋
    · rw [if_pos h, ← zpow_natCast, Int.toNat_of_nonneg h.le]
    · rw [if_neg h, Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : ⌊s.ε k j⌋ < 0
    · rw [if_pos h, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    · rw [if_neg h, Int.toNat_of_nonpos (by omega), pow_zero]

/-- The degenerate case: when `ε_kj = 0` for all `j` the right-hand side of the exchange
relation is `2`. -/
theorem aMutation_exchange_of_floor_eq_zero [Fintype I] [DecidableEq I] (s : CoordinateSeed I)
    (k : I) (h : ∀ j, ⌊s.ε k j⌋ = 0) (a : I → K) (ha : a k ≠ 0) :
    a k * IsSeedTorusMap.aMutation s k a k = 2 := by
  unfold IsSeedTorusMap.aMutation
  rw [Function.update_self, mul_div_cancel₀ _ ha]
  simp [h, one_add_one_eq_two]

/-- The mutation of the `A`-torus is birational: the mutation of the mutated seed in the same
direction takes the image of a point back to the point, when `A_k` and the right-hand side of
the exchange relation do not vanish at it. -/
theorem aMutation_mutate_aMutation [Fintype I] [DecidableEq I] (s : CoordinateSeed I) {k : I}
    (hk : k ∉ s.frozen) (a : I → K) (ha : a k ≠ 0)
    (hPM : ∏ j, a j ^ ⌊s.ε k j⌋.toNat + ∏ j, a j ^ (-⌊s.ε k j⌋).toNat ≠ 0) :
    IsSeedTorusMap.aMutation (s.mutate k hk) k (IsSeedTorusMap.aMutation s k a) = a := by
  unfold IsSeedTorusMap.aMutation
  have hP : ∏ j, Function.update a k
      ((∏ j, a j ^ ⌊s.ε k j⌋.toNat + ∏ j, a j ^ (-⌊s.ε k j⌋).toNat) / a k) j ^
        ⌊(s.mutate k hk).ε k j⌋.toNat = ∏ j, a j ^ (-⌊s.ε k j⌋).toNat := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [floor_mutate_ε_left]
    by_cases hj : j = k
    · subst hj
      rw [floor_ε_self, neg_zero, Int.toNat_zero, pow_zero, pow_zero]
    · rw [Function.update_of_ne hj]
  have hM : ∏ j, Function.update a k
      ((∏ j, a j ^ ⌊s.ε k j⌋.toNat + ∏ j, a j ^ (-⌊s.ε k j⌋).toNat) / a k) j ^
        (-⌊(s.mutate k hk).ε k j⌋).toNat = ∏ j, a j ^ ⌊s.ε k j⌋.toNat := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [floor_mutate_ε_left, neg_neg]
    by_cases hj : j = k
    · subst hj
      rw [floor_ε_self, Int.toNat_zero, pow_zero, pow_zero]
    · rw [Function.update_of_ne hj]
  rw [hP, hM, Function.update_self, Function.update_idem,
    add_comm (∏ j, a j ^ (-⌊s.ε k j⌋).toNat), div_div_cancel₀ hPM, Function.update_eq_self]

end Birational

section Positive

variable {I : Type*}

/-- Positivity: the mutation of the `X`-torus takes a point with positive real coordinates to
a point with positive real coordinates. -/
theorem xMutation_pos [Finite I] [DecidableEq I] (s : CoordinateSeed I) (k : I)
    (x : I → NNReal) (hx : ∀ i, 0 < x i) (i : I) : 0 < IsSeedTorusMap.xMutation s k x i := by
  unfold IsSeedTorusMap.xMutation
  split_ifs
  · exact inv_pos.2 (hx k)
  · exact mul_pos (hx i) (zpow_pos (add_pos_of_pos_of_nonneg one_pos zero_le) _)

/-- Positivity: the mutation of the `A`-torus takes a point with positive real coordinates to
a point with positive real coordinates. -/
theorem aMutation_pos [Fintype I] [DecidableEq I] (s : CoordinateSeed I) (k : I)
    (a : I → NNReal) (ha : ∀ i, 0 < a i) (i : I) : 0 < IsSeedTorusMap.aMutation s k a i := by
  unfold IsSeedTorusMap.aMutation
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self]
    exact div_pos (add_pos_of_pos_of_nonneg (Finset.prod_pos fun j _ => pow_pos (ha j) _)
      zero_le) (ha i)
  · rw [Function.update_of_ne hik]
    exact ha i

/-- A point with positive rational coordinates and its images: type `A₂`, direction `0`. -/
theorem xMutation_typeA2_nnrat : IsSeedTorusMap.xMutation typeA2 0 ![(2 : ℚ≥0), 3] = ![2⁻¹, 9] := by
  rw [xMutation_typeA2_zero]
  norm_num

/-- A point with positive rational coordinates and its images: type `B₂`, direction `1`. -/
theorem aMutation_typeB2_nnrat : IsSeedTorusMap.aMutation typeB2 1 ![(3 : ℚ≥0), 2] = ![3, 5] := by
  rw [aMutation_typeB2_one]
  norm_num

end Positive

section Ensemble

variable {I : Type*} [Fintype I] {F : Type*} [Field F]

/-- The cluster ensemble map of a seed on points: the point of the seed `A`-torus with the
coordinates `a` goes to the point of the seed `X`-torus with the coordinates
`X_i = ∏_j A_j ^ ε_ij`. -/
def ensemblePoint (s : CoordinateSeed I) (a : I → F) : I → F :=
  fun i => ∏ j, a j ^ ⌊s.ε i j⌋

/-- The cluster ensemble maps of a seed and of its mutation take the mutation of the `A`-torus
to the mutation of the `X`-torus, at the points where no coordinate `A_j` and no right-hand side
of the exchange relation vanishes. -/
theorem xMutation_ensemblePoint [DecidableEq I] (s : CoordinateSeed I) {k : I}
    (hk : k ∉ s.frozen) (a : I → F) (ha : ∀ j, a j ≠ 0)
    (hPM : ∏ j, a j ^ ⌊s.ε k j⌋.toNat + ∏ j, a j ^ (-⌊s.ε k j⌋).toNat ≠ 0) :
    IsSeedTorusMap.xMutation s k (ensemblePoint s a) =
      ensemblePoint (s.mutate k hk) (IsSeedTorusMap.aMutation s k a) := by
  funext i
  have h := prod_update_zpow_mutation (fun i j => ⌊s.ε i j⌋) k (floor_ε_self s k) a ha hPM i
  unfold ensemblePoint IsSeedTorusMap.xMutation IsSeedTorusMap.aMutation
  simp only [floor_mutate_ε s hk]
  exact h.symm

end Ensemble


section Relabel

variable {I I' I'' : Type*} {K : Type*}

/-- The isomorphism of seed tori given by a bijection `σ : I → I'` of the sets of vertices of
two seeds, on points: the point with the family of cluster coordinates `x`, indexed by `I`, goes
to the point whose coordinate of index `σ i` is the coordinate of index `i` of `x`.  For an
isomorphism `σ` of seeds this is the isomorphism `σ` of the seed `X`-tori and of the seed
`A`-tori, with `σ^* X'_{σ i} = X_i` and `σ^* A'_{σ i} = A_i`. -/
def relabelPoint (σ : I ≃ I') (x : I → K) : I' → K :=
  fun i => x (σ.symm i)

/-- The source's formula for the isomorphism of a bijection `σ`: the coordinate of index `σ i`
of the image is the coordinate of index `i`. -/
theorem relabelPoint_apply (σ : I ≃ I') (x : I → K) (i : I) : relabelPoint σ x (σ i) = x i :=
  congrArg x (σ.symm_apply_apply i)

/-- The relabelling of the identity is the identity. -/
theorem relabelPoint_refl (x : I → K) : relabelPoint (Equiv.refl I) x = x :=
  rfl

/-- The relabelling of a composite is the composite of the relabellings. -/
theorem relabelPoint_trans (σ : I ≃ I') (τ : I' ≃ I'') (x : I → K) :
    relabelPoint (σ.trans τ) x = relabelPoint τ (relabelPoint σ x) :=
  rfl

/-- The relabelling of the inverse bijection is the inverse map. -/
theorem relabelPoint_symm (σ : I ≃ I') (x : I → K) :
    relabelPoint σ.symm (relabelPoint σ x) = x :=
  funext fun i => congrArg x (σ.symm_apply_apply i)

/-- The cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` moves the coordinates one step forward. -/
theorem relabelPoint_finRotate (a b c : K) :
    relabelPoint (finRotate 3) ![a, b, c] = ![c, a, b] := by
  funext i
  fin_cases i <;> rfl

/-- The relabelling of the cyclic permutation is not the relabelling of its inverse. -/
theorem relabelPoint_finRotate_ne :
    relabelPoint (finRotate 3) ![(1 : ℚ), 2, 3] ≠ relabelPoint (finRotate 3).symm ![1, 2, 3] := by
  intro h
  have h0 := congrFun h 0
  have e1 : relabelPoint (finRotate 3) ![(1 : ℚ), 2, 3] 0 = 3 := rfl
  have e2 : relabelPoint (finRotate 3).symm ![(1 : ℚ), 2, 3] 0 = 2 := rfl
  rw [e1, e2] at h0
  norm_num at h0

variable [Semifield K]

/-- An isomorphism of seeds commutes with the mutations of the `X`-tori: the mutation in the
direction `k` followed by the isomorphism is the isomorphism followed by the mutation in the
direction `σ k`. -/
theorem relabelPoint_xMutation [Finite I] [Finite I'] [DecidableEq I] [DecidableEq I']
    (σ : I ≃ I') (s : CoordinateSeed I) (s' : CoordinateSeed I')
    (hσ : ∀ i j, s'.ε (σ i) (σ j) = s.ε i j) (k : I) (x : I → K) :
    relabelPoint σ (IsSeedTorusMap.xMutation s k x) =
      IsSeedTorusMap.xMutation s' (σ k) (relabelPoint σ x) := by
  funext i'
  obtain ⟨i, rfl⟩ := σ.surjective i'
  unfold relabelPoint IsSeedTorusMap.xMutation
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, hσ]

/-- An isomorphism of seeds commutes with the mutations of the `A`-tori. -/
theorem relabelPoint_aMutation [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
    (σ : I ≃ I') (s : CoordinateSeed I) (s' : CoordinateSeed I')
    (hσ : ∀ i j, s'.ε (σ i) (σ j) = s.ε i j) (k : I) (a : I → K) :
    relabelPoint σ (IsSeedTorusMap.aMutation s k a) =
      IsSeedTorusMap.aMutation s' (σ k) (relabelPoint σ a) := by
  have hP : ∏ j, relabelPoint σ a j ^ ⌊s'.ε (σ k) j⌋.toNat = ∏ j, a j ^ ⌊s.ε k j⌋.toNat := by
    rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun j _ => by rw [relabelPoint_apply, hσ]
  have hM : ∏ j, relabelPoint σ a j ^ (-⌊s'.ε (σ k) j⌋).toNat =
      ∏ j, a j ^ (-⌊s.ε k j⌋).toNat := by
    rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun j _ => by rw [relabelPoint_apply, hσ]
  funext i'
  obtain ⟨i, rfl⟩ := σ.surjective i'
  unfold IsSeedTorusMap.aMutation
  rw [hP, hM, relabelPoint_apply]
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self, Function.update_self, relabelPoint_apply]
  · rw [Function.update_of_ne hik, Function.update_of_ne fun h => hik (σ.injective h),
      relabelPoint_apply]

end Relabel

section Pentagon

variable {F : Type*} [Field F]

/-- Type `A₂` with the opposite orientation, direction `1`: `X_0' = X_0 (1 + X_1)` and
`X_1' = X_1⁻¹`. -/
theorem xMutation_typeA2Op_one (x : Fin 2 → F) :
    IsSeedTorusMap.xMutation typeA2Op 1 x = ![x 0 * (1 + x 1), (x 1)⁻¹] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.xMutation]

/-- Type `A₂` with the opposite orientation, direction `1`: `A_0' = A_0` and
`A_1 A_1' = A_0 + 1`. -/
theorem aMutation_typeA2Op_one (a : Fin 2 → F) :
    IsSeedTorusMap.aMutation typeA2Op 1 a = ![a 0, (a 0 + 1) / a 1] := by
  funext i
  fin_cases i <;> simp [IsSeedTorusMap.aMutation, Fin.prod_univ_two]

/-- The pentagon for the `X`-torus: on the seed of type `A₂` the mutations in the directions
`0, 1, 0, 1, 0`, each of the seed that the one before it leads to
(`Cluster.CoordinateSeed.typeA2_mutate`, `Cluster.CoordinateSeed.typeA2Op_mutate`), compose to
the isomorphism of the tori that exchanges the two vertices. -/
theorem xMutation_pentagon (x : Fin 2 → F) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : 1 + x 0 ≠ 0)
    (h3 : 1 + x 1 ≠ 0) (h4 : 1 + x 1 + x 0 * x 1 ≠ 0) :
    IsSeedTorusMap.xMutation typeA2 0 (IsSeedTorusMap.xMutation typeA2Op 1
      (IsSeedTorusMap.xMutation typeA2 0 (IsSeedTorusMap.xMutation typeA2Op 1
        (IsSeedTorusMap.xMutation typeA2 0 x)))) = relabelPoint (Equiv.swap 0 1) x := by
  have e2 : IsSeedTorusMap.xMutation typeA2Op 1 ![(x 0)⁻¹, x 1 * (1 + x 0)] =
      ![(1 + x 1 + x 0 * x 1) / x 0, (x 1 * (1 + x 0))⁻¹] := by
    rw [xMutation_typeA2Op_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    field_simp
    ring
  have e3 : IsSeedTorusMap.xMutation typeA2 0 ![(1 + x 1 + x 0 * x 1) / x 0, (x 1 * (1 + x 0))⁻¹] =
      ![x 0 / (1 + x 1 + x 0 * x 1), (1 + x 1) / (x 0 * x 1)] := by
    rw [xMutation_typeA2_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · rw [inv_div]
    · congr 1
      field_simp
      ring
  have e4 : IsSeedTorusMap.xMutation typeA2Op 1
      ![x 0 / (1 + x 1 + x 0 * x 1), (1 + x 1) / (x 0 * x 1)] =
      ![(x 1)⁻¹, x 0 * x 1 / (1 + x 1)] := by
    rw [xMutation_typeA2Op_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · field_simp
      ring
    · rw [inv_div]
  have e5 : IsSeedTorusMap.xMutation typeA2 0 ![(x 1)⁻¹, x 0 * x 1 / (1 + x 1)] = ![x 1, x 0] := by
    rw [xMutation_typeA2_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · rw [inv_inv]
    · congr 1
      field_simp
      ring
  rw [xMutation_typeA2_zero x, e2, e3, e4, e5]
  funext i
  fin_cases i <;> simp [relabelPoint]

/-- The pentagon for the `A`-torus: on the seed of type `A₂` the mutations in the directions
`0, 1, 0, 1, 0`, each of the seed that the one before it leads to, compose to the isomorphism of
the tori that exchanges the two vertices. -/
theorem aMutation_pentagon (a : Fin 2 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : 1 + a 0 ≠ 0)
    (h3 : 1 + a 1 ≠ 0) (h4 : 1 + a 0 + a 1 ≠ 0) :
    IsSeedTorusMap.aMutation typeA2 0 (IsSeedTorusMap.aMutation typeA2Op 1
      (IsSeedTorusMap.aMutation typeA2 0 (IsSeedTorusMap.aMutation typeA2Op 1
        (IsSeedTorusMap.aMutation typeA2 0 a)))) = relabelPoint (Equiv.swap 0 1) a := by
  have e2 : IsSeedTorusMap.aMutation typeA2Op 1 ![(a 1 + 1) / a 0, a 1] =
      ![(a 1 + 1) / a 0, (1 + a 0 + a 1) / (a 0 * a 1)] := by
    rw [aMutation_typeA2Op_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2
    field_simp
    ring
  have e3 : IsSeedTorusMap.aMutation typeA2 0 ![(a 1 + 1) / a 0, (1 + a 0 + a 1) / (a 0 * a 1)] =
      ![(1 + a 0) / a 1, (1 + a 0 + a 1) / (a 0 * a 1)] := by
    rw [aMutation_typeA2_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    have h5 : a 1 + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  have e4 : IsSeedTorusMap.aMutation typeA2Op 1 ![(1 + a 0) / a 1, (1 + a 0 + a 1) / (a 0 * a 1)] =
      ![(1 + a 0) / a 1, a 0] := by
    rw [aMutation_typeA2Op_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2
    field_simp
  have e5 : IsSeedTorusMap.aMutation typeA2 0 ![(1 + a 0) / a 1, a 0] = ![a 1, a 0] := by
    rw [aMutation_typeA2_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    field_simp
    ring
  rw [aMutation_typeA2_zero a, e2, e3, e4, e5]
  funext i
  fin_cases i <;> simp [relabelPoint]

end Pentagon

section NonExamples

/-- The mutation of the `X`-torus of the seed of type `A₂` is not a homomorphism of tori: it
does not take products of points to products. -/
theorem xMutation_typeA2_not_mul :
    ¬ ∀ x y : Fin 2 → ℚ,
      IsSeedTorusMap.xMutation typeA2 0 (x * y) =
        IsSeedTorusMap.xMutation typeA2 0 x * IsSeedTorusMap.xMutation typeA2 0 y := by
  intro h
  have h1 := congrFun (h (fun _ => 1) fun _ => 1) 1
  rw [xMutation_typeA2_zero, xMutation_typeA2_zero] at h1
  norm_num at h1

/-- The mutation of the `X`-torus of the seed of type `A₂` is not the identity. -/
theorem xMutation_typeA2_ne :
    IsSeedTorusMap.xMutation typeA2 0 (fun _ => (2 : ℚ)) ≠ fun _ => 2 := by
  intro h
  have h1 := congrFun h 0
  rw [xMutation_typeA2_zero] at h1
  norm_num at h1

/-- The mutation of the `A`-torus of the seed of type `A₂` is not the identity. -/
theorem aMutation_typeA2_ne :
    IsSeedTorusMap.aMutation typeA2 0 (fun _ => (2 : ℚ)) ≠ fun _ => 2 := by
  intro h
  have h1 := congrFun h 0
  rw [aMutation_typeA2_zero] at h1
  norm_num at h1

/-- The mutations of the two tori differ: on the seed of type `A₂` the mutation of the
`A`-torus keeps the coordinate of index `1` and the mutation of the `X`-torus does not. -/
theorem xMutation_typeA2_ne_aMutation :
    IsSeedTorusMap.xMutation typeA2 0 (fun _ => (2 : ℚ)) ≠
      IsSeedTorusMap.aMutation typeA2 0 fun _ => 2 := by
  intro h
  have h1 := congrFun h 1
  rw [xMutation_typeA2_zero, aMutation_typeA2_zero] at h1
  norm_num at h1

end NonExamples

section SeedTorusMap

universe u

variable {K : Type*} [Semifield K]

/-- Value, type `A₁`, the degenerate case: the mutation of the seed of type `A₁`, whose result
is the same seed, inverts the coordinate of the `X`-torus and takes the coordinate `A` of the
`A`-torus to `2 / A`. -/
theorem isSeedTorusMap_typeA1 :
    IsSeedTorusMap (K := K) typeA1 typeA1 (fun x _ => (x 0)⁻¹) (fun a _ => 2 / a 0) := by
  have h0 : (0 : Fin 1) ∉ typeA1.frozen := notMem_frozen_ofMatrix _ _ _ _ 0
  have ht : typeA1.mutate 0 h0 = typeA1 := by
    refine CoordinateSeed.ext rfl ?_ rfl
    funext i j
    show mutateExchange typeA1.ε 0 i j = typeA1.ε i j
    simp [mutateExchange, typeA1, ofMatrix]
  have h := IsSeedTorusMap.mutation (K := K) (s := typeA1) 0 h0
  rw [ht, funext (xMutation_typeA1 (K := K)), funext (aMutation_typeA1 (K := K))] at h
  exact h

/-- Value, type `B₂`, direction `0`: the result is the seed with the opposite orientation, and
the maps are `X_0' = X_0⁻¹`, `X_1' = X_1 (1 + X_0) ^ 2` and `A_0 A_0' = A_1 + 1`, `A_1' = A_1`. -/
theorem isSeedTorusMap_typeB2_zero :
    IsSeedTorusMap (K := K) typeB2 typeB2Op (fun x => ![(x 0)⁻¹, x 1 * (1 + x 0) ^ 2])
      (fun a => ![(a 1 + 1) / a 0, a 1]) := by
  have h0 : (0 : Fin 2) ∉ typeB2.frozen := notMem_frozen_ofMatrix _ _ _ _ 0
  have h := IsSeedTorusMap.mutation (K := K) (s := typeB2) 0 h0
  rw [typeB2_mutate, funext (xMutation_typeB2_zero (K := K)),
    funext (aMutation_typeB2_zero (K := K))] at h
  exact h

/-- Value, type `B₂`, direction `1`: the maps are `X_0' = X_0 (1 + X_1⁻¹)⁻¹`, `X_1' = X_1⁻¹` and
`A_0' = A_0`, `A_1 A_1' = 1 + A_0 ^ 2`. -/
theorem isSeedTorusMap_typeB2_one :
    IsSeedTorusMap (K := K) typeB2 typeB2Op (fun x => ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹])
      (fun a => ![a 0, (1 + a 0 ^ 2) / a 1]) := by
  have h1 : (1 : Fin 2) ∉ typeB2.frozen := notMem_frozen_ofMatrix _ _ _ _ 1
  have h := IsSeedTorusMap.mutation (K := K) (s := typeB2) 1 h1
  rw [typeB2_mutate, funext (xMutation_typeB2_one (K := K)),
    funext (aMutation_typeB2_one (K := K))] at h
  exact h

/-- Value, an isomorphism: exchanging the two vertices is an isomorphism from the seed of type
`A₂` to the seed with the opposite orientation, and its maps exchange the two coordinates. -/
theorem isSeedTorusMap_typeA2_swap :
    IsSeedTorusMap (K := K) typeA2 typeA2Op (fun x => ![x 1, x 0]) (fun a => ![a 1, a 0]) := by
  have h := IsSeedTorusMap.iso (K := K) (s := typeA2) typeA2Op (Equiv.swap 0 1)
    (fun i => Iff.rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [typeA2, typeA2Op, ofMatrix])
    (fun i => rfl)
  have e : ∀ y : Fin 2 → K, (fun j => y ((Equiv.swap (0 : Fin 2) 1).symm j)) = ![y 1, y 0] := by
    intro y
    funext j
    fin_cases j <;> simp
  rw [funext e] at h
  exact h

/-- The identity of a seed is an isomorphism of seeds, with the identity maps of the tori. -/
theorem isSeedTorusMap_refl {I : Type*} [Fintype I] [DecidableEq I] (s : CoordinateSeed I) :
    IsSeedTorusMap (K := K) s s id id :=
  IsSeedTorusMap.iso (s := s) s (Equiv.refl I) (fun _ => Iff.rfl) (fun _ _ => rfl) fun _ => rfl

/-- The maps between the tori of two seeds exist only for seeds with as many vertices. -/
theorem nonempty_equiv_of_isSeedTorusMap {I J : Type u} [Fintype I] [DecidableEq I] [Finite J]
    {s : CoordinateSeed I} {t : CoordinateSeed J} {φ ψ : (I → K) → J → K}
    (h : IsSeedTorusMap s t φ ψ) : Nonempty (I ≃ J) := by
  cases h with
  | mutation k hk => exact ⟨Equiv.refl _⟩
  | iso t σ hf hε hd => exact ⟨σ⟩

/-- A seed all of whose vertices are frozen has no mutation: its maps are those of the
isomorphisms, which relabel the coordinates. -/
theorem exists_equiv_of_isSeedTorusMap_of_frozen {I J : Type u} [Fintype I] [DecidableEq I]
    [Finite J] {s : CoordinateSeed I} {t : CoordinateSeed J} {φ ψ : (I → K) → J → K}
    (hs : ∀ i, i ∈ s.frozen) (h : IsSeedTorusMap s t φ ψ) :
    ∃ σ : I ≃ J, (∀ x i, φ x (σ i) = x i) ∧ ∀ a i, ψ a (σ i) = a i := by
  cases h with
  | mutation k hk => exact absurd (hs k) hk
  | iso t σ hf hε hd =>
    exact ⟨σ, fun x i => congrArg x (σ.symm_apply_apply i),
      fun a i => congrArg a (σ.symm_apply_apply i)⟩

/-- Type `A₁` computed: the only maps from the tori of the seed of type `A₁` are those of its
mutation, `X ↦ X⁻¹` and `A ↦ 2 / A`, and the identity maps; they all lead to the same seed. -/
theorem eq_of_isSeedTorusMap_typeA1 {t : CoordinateSeed (Fin 1)}
    {φ ψ : (Fin 1 → K) → Fin 1 → K} (h : IsSeedTorusMap typeA1 t φ ψ) :
    t = typeA1 ∧ ((φ = (fun x _ => (x 0)⁻¹) ∧ ψ = fun a _ => 2 / a 0) ∨ (φ = id ∧ ψ = id)) := by
  cases h with
  | mutation k hk =>
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine ⟨?_, Or.inl ⟨funext xMutation_typeA1, funext aMutation_typeA1⟩⟩
    refine CoordinateSeed.ext rfl ?_ rfl
    funext i j
    show mutateExchange typeA1.ε 0 i j = typeA1.ε i j
    simp [mutateExchange, typeA1, ofMatrix]
  | iso t σ hf hε hd =>
    obtain rfl : σ = Equiv.refl _ := Subsingleton.elim _ _
    refine ⟨CoordinateSeed.ext ?_ ?_ ?_, Or.inr ⟨rfl, rfl⟩⟩
    · ext i
      exact hf i
    · funext i j
      exact hε i j
    · funext i
      exact hd i

/-- An isomorphism of seeds between two of the seeds of type `B₂` and of the opposite
orientation keeps each vertex: the multipliers `2` and `1` are kept. -/
theorem eq_refl_of_d_typeB2 {d' : Fin 2 → ℚ} (σ : Fin 2 ≃ Fin 2) (h0 : d' 0 = 2)
    (h1 : d' 1 = 1) (hd : ∀ i, d' (σ i) = typeB2.d i) : σ = Equiv.refl _ := by
  have e : ∀ i, σ i = i := by
    intro i
    have hi := hd i
    generalize σ i = j at hi
    fin_cases i <;> fin_cases j <;> simp_all [typeB2, ofMatrix]
  exact Equiv.ext e

/-- Type `B₂` computed: the only maps from the tori of the seed of type `B₂` to those of the
seed with the opposite orientation are the maps of the two mutations; the exchange function is
not skew-symmetric, and the exponents `2` stand at `1 + X_0` and at `A_0`. -/
theorem eq_of_isSeedTorusMap_typeB2 {φ ψ : (Fin 2 → K) → Fin 2 → K}
    (h : IsSeedTorusMap typeB2 typeB2Op φ ψ) :
    (φ = (fun x => ![(x 0)⁻¹, x 1 * (1 + x 0) ^ 2]) ∧ ψ = fun a => ![(a 1 + 1) / a 0, a 1]) ∨
      (φ = (fun x => ![x 0 * (1 + (x 1)⁻¹)⁻¹, (x 1)⁻¹]) ∧
        ψ = fun a => ![a 0, (1 + a 0 ^ 2) / a 1]) := by
  generalize ht : typeB2Op = t at h
  cases h with
  | mutation k hk =>
    fin_cases k
    · exact Or.inl ⟨funext xMutation_typeB2_zero, funext aMutation_typeB2_zero⟩
    · exact Or.inr ⟨funext xMutation_typeB2_one, funext aMutation_typeB2_one⟩
  | iso t σ hf hε hd =>
    subst ht
    obtain rfl := eq_refl_of_d_typeB2 σ rfl rfl hd
    have h01 := hε 0 1
    simp [typeB2, typeB2Op, ofMatrix] at h01
    norm_num at h01

/-- The only maps from the tori of the seed of type `B₂` to themselves are the identity maps:
a mutation changes the seed. -/
theorem eq_of_isSeedTorusMap_typeB2_self {φ ψ : (Fin 2 → K) → Fin 2 → K}
    (h : IsSeedTorusMap typeB2 typeB2 φ ψ) : φ = id ∧ ψ = id := by
  obtain ⟨t, ht, h⟩ : ∃ t, typeB2 = t ∧ IsSeedTorusMap typeB2 t φ ψ := ⟨_, rfl, h⟩
  cases h with
  | mutation k hk =>
    rw [typeB2_mutate] at ht
    have h01 := congrArg (fun s => s.ε 0 1) ht
    simp [typeB2, typeB2Op, ofMatrix] at h01
    norm_num at h01
  | iso t σ hf hε hd =>
    subst ht
    obtain rfl := eq_refl_of_d_typeB2 σ rfl rfl hd
    exact ⟨rfl, rfl⟩

/-- There is no map from the tori of the seed of type `A₂` to those of the seed of type `B₂`:
the multipliers differ. -/
theorem not_isSeedTorusMap_typeA2_typeB2 {φ ψ : (Fin 2 → K) → Fin 2 → K} :
    ¬ IsSeedTorusMap typeA2 typeB2 φ ψ := by
  intro h
  generalize ht : typeB2 = t at h
  cases h with
  | mutation k hk =>
    rw [typeA2_mutate] at ht
    have h0 := congrArg (fun s => s.d 0) ht
    simp [typeB2, typeA2Op, ofMatrix] at h0
  | iso t σ hf hε hd =>
    subst ht
    have h0 := hd (σ.symm 0)
    rw [Equiv.apply_symm_apply] at h0
    simp [typeB2, typeA2, ofMatrix] at h0

end SeedTorusMap

section SeedTorusMapPositive

open NNReal

universe u

variable {I J : Type u} [Fintype I] [DecidableEq I]

/-- The maps are positive: they take the points with positive real coordinates to such
points. -/
theorem pos_of_isSeedTorusMap [Finite J] {s : CoordinateSeed I} {t : CoordinateSeed J}
    {φ ψ : (I → ℝ≥0) → J → ℝ≥0} (h : IsSeedTorusMap s t φ ψ) :
    (∀ x, (∀ i, 0 < x i) → ∀ j, 0 < φ x j) ∧ ∀ a, (∀ i, 0 < a i) → ∀ j, 0 < ψ a j := by
  cases h with
  | mutation k hk => exact ⟨fun x hx => xMutation_pos s k x hx, fun a ha => aMutation_pos s k a ha⟩
  | iso t σ hf hε hd => exact ⟨fun x hx j => hx _, fun a ha j => ha _⟩

/-- The maps are birational isomorphisms: there are maps in the other direction, again those of
a mutation or of an isomorphism of seeds, that undo them on the points with positive real
coordinates. -/
theorem exists_inverse_of_isSeedTorusMap [Fintype J] [DecidableEq J] {s : CoordinateSeed I}
    {t : CoordinateSeed J} {φ ψ : (I → ℝ≥0) → J → ℝ≥0} (h : IsSeedTorusMap s t φ ψ) :
    ∃ (φ' ψ' : (J → ℝ≥0) → I → ℝ≥0), IsSeedTorusMap t s φ' ψ' ∧
      (∀ x, (∀ i, 0 < x i) → φ' (φ x) = x) ∧ ∀ a, (∀ i, 0 < a i) → ψ' (ψ a) = a := by
  cases h with
  | mutation k hk =>
    rename_i instF instD instF' instD'
    obtain rfl : instF' = instF := Subsingleton.elim _ _
    obtain rfl : instD' = instD := Subsingleton.elim _ _
    have hk' : k ∉ (s.mutate k hk).frozen := hk
    have ht : (s.mutate k hk).mutate k hk' = s := mutate_mutate s k hk hk'
    have h := IsSeedTorusMap.mutation (K := ℝ≥0) (s := s.mutate k hk) k hk'
    rw [ht] at h
    refine ⟨_, _, h, fun x hx => ?_, fun a ha => ?_⟩
    · exact xMutation_mutate_xMutation s hk x (hx k).ne'
        (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
    · exact aMutation_mutate_aMutation s hk a (ha k).ne'
        (add_pos_of_pos_of_nonneg (Finset.prod_pos fun j _ => pow_pos (ha j) _) zero_le).ne'
  | iso t σ hf hε hd =>
    refine ⟨_, _, IsSeedTorusMap.iso (K := ℝ≥0) (s := t) s σ.symm (fun j => ?_) (fun i j => ?_)
      (fun j => ?_), fun x hx => ?_, fun a ha => ?_⟩
    · rw [← hf, Equiv.apply_symm_apply]
    · rw [← hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [← hd, Equiv.apply_symm_apply]
    · funext i
      simp
    · funext i
      simp

end SeedTorusMapPositive

section SeedTorusMapEnsemble

universe u

variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J]

/-- The maps commute with the cluster ensemble maps `X_i = ∏_j A_j ^ ε_ij` of the two seeds, on
the points with positive real coordinates: the map of `A`-tori followed by the ensemble map of
the second seed is the ensemble map of the first seed followed by the map of `X`-tori. -/
theorem ensemblePoint_of_isSeedTorusMap {s : CoordinateSeed I} {t : CoordinateSeed J}
    {φ ψ : (I → ℝ) → J → ℝ} (h : IsSeedTorusMap s t φ ψ) (a : I → ℝ) (ha : ∀ i, 0 < a i) :
    φ (ensemblePoint s a) = ensemblePoint t (ψ a) := by
  cases h with
  | mutation k hk =>
    rename_i instF instD instF'
    obtain rfl : instF' = instF := Subsingleton.elim _ _
    exact xMutation_ensemblePoint s hk a (fun j => (ha j).ne')
      (add_pos (Finset.prod_pos fun j _ => pow_pos (ha j) _)
        (Finset.prod_pos fun j _ => pow_pos (ha j) _)).ne'
  | iso t σ hf hε hd =>
    funext j
    show ∏ i, a i ^ ⌊s.ε (σ.symm j) i⌋ = ∏ j', a (σ.symm j') ^ ⌊t.ε j j'⌋
    rw [← Equiv.prod_comp σ fun j' => a (σ.symm j') ^ ⌊t.ε j j'⌋]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.symm_apply_apply, ← hε, Equiv.apply_symm_apply]

end SeedTorusMapEnsemble

section Scheme

open AlgebraicGeometry AlgebraicGeometry.latticeTorus

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The inclusion of the Laurent polynomials with rational coefficients in the field of rational
functions of the split torus with coordinates indexed by `I`. -/
noncomputable abbrev toRational :
    AddMonoidAlgebra ℚ (I →₀ ℤ) →+* (torusScheme ℚ (I →₀ ℤ)).functionField :=
  algebraMap _ _

/-- The split torus with coordinates indexed by `I`. -/
noncomputable abbrev coordinateTorus (I : Type) [Fintype I] : PositiveTorus :=
  { Λ := I →₀ ℤ }

/-- The homomorphism `n` of the lattice of exponents with `n e_i = -ε_ik`. -/
noncomputable def mutationExponent (s : CoordinateSeed I) (k : I) : (I →₀ ℤ) →+ ℤ :=
  -Finsupp.liftAddHom fun i => AddMonoidHom.mulRight ⌊s.ε i k⌋

omit [DecidableEq I] in
/-- The value of `n` on a multiple of a basis vector. -/
theorem mutationExponent_single (s : CoordinateSeed I) (k i : I) (c : ℤ) :
    mutationExponent s k (Finsupp.single i c) = -(c * ⌊s.ε i k⌋) := by
  simp [mutationExponent]

omit [DecidableEq I] in
/-- The exponent of the mutated direction vanishes on that direction. -/
theorem mutationExponent_self (s : CoordinateSeed I) (k : I) :
    mutationExponent s k (Finsupp.single k (1 : ℤ)) = 0 := by
  rw [mutationExponent_single, floor_ε_self, mul_zero, neg_zero]

/-- On the split torus with the coordinates `X_i`, the mutation of the `X`-torus is a rational
map: at the point of the field of rational functions given by the coordinate functions, the
coordinates of the image are the pullbacks, along the elementary positive birational isomorphism
`μ_(e_k, n)` with `n e_i = -ε_ik`, of the characters of the mutated basis
`e_i' = e_i + [ε_ik]₊ e_k`, `e_k' = -e_k` of the lattice of exponents. -/
theorem xMutation_coordinates_eq_pullback (s : CoordinateSeed I) (k i : I) :
    IsSeedTorusMap.xMutation s k
        (fun j => toRational (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) i =
      (PositiveTorus.elementaryIso (coordinateTorus I) (m := Finsupp.single k (1 : ℤ))
          (n := mutationExponent s k) (mutationExponent_self s k)).pullback
        (toRational (AddMonoidAlgebra.single
          (mutatedBasis (Finsupp.basisSingleOne (R := ℤ)) (Matrix.of fun i j => ⌊s.ε i j⌋) k i)
          1)) := by
  have hx : toRational (AddMonoidAlgebra.single (Finsupp.single k (1 : ℤ)) (1 : ℚ)) ≠ 0 := by
    intro h
    have h2 := IsFractionRing.injective _ _ (h.trans (map_zero _).symm)
    exact absurd h2 (by simp)
  have hadd : ∀ v w : I →₀ ℤ, toRational (AddMonoidAlgebra.single (v + w) (1 : ℚ)) =
      toRational (AddMonoidAlgebra.single v (1 : ℚ)) *
        toRational (AddMonoidAlgebra.single w (1 : ℚ)) := fun v w => by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hone : toRational (AddMonoidAlgebra.single (0 : I →₀ ℤ) (1 : ℚ)) = 1 := by
    rw [← AddMonoidAlgebra.one_def, map_one]
  have hzpow : ∀ c : ℤ,
      toRational (AddMonoidAlgebra.single (c • Finsupp.single k (1 : ℤ)) (1 : ℚ)) =
        toRational (AddMonoidAlgebra.single (Finsupp.single k (1 : ℤ)) (1 : ℚ)) ^ c := by
    intro c
    induction c using Int.induction_on with
    | zero => rw [zero_smul, zpow_zero, hone]
    | succ n ih => rw [add_smul, one_smul, hadd, ih, zpow_add_one₀ hx]
    | pred n ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg, hadd, ih, zpow_sub_one₀ hx]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hadd, neg_add_cancel, hone]
  change _ = elementaryPullback (mutationExponent_self s k) _
  rw [(elementaryPullback_algebraMap _ _).1, algebraMap_elementaryLocHom, map_add, map_one]
  unfold IsSeedTorusMap.xMutation
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl, mutatedBasis_self, Finsupp.coe_basisSingleOne, map_neg,
      mutationExponent_single, floor_ε_self, mul_zero, neg_zero, neg_zero, zpow_zero, mul_one]
    have h := hzpow (-1)
    rw [neg_one_smul, zpow_neg_one] at h
    exact h.symm
  · rw [if_neg hik, mutatedBasis_of_ne _ _ hik, Finsupp.coe_basisSingleOne, map_add, map_zsmul,
      mutationExponent_single, mutationExponent_single, floor_ε_self, mul_zero, neg_zero,
      smul_zero, add_zero, one_mul, hadd, hzpow, Matrix.of_apply, mul_assoc]
    congr 1
    set X := toRational (AddMonoidAlgebra.single (Finsupp.single k (1 : ℤ)) (1 : ℚ)) with hX
    rcases lt_trichotomy ⌊s.ε i k⌋ 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, max_eq_right h.le, zpow_zero, one_mul]
    · rw [h, neg_zero, zpow_zero, zpow_zero, max_self, zpow_zero, one_mul]
    · rw [Int.sign_eq_one_of_pos h, zpow_neg_one, max_eq_left h.le]
      have e : 1 + X⁻¹ = X⁻¹ * (1 + X) := by
        rw [mul_add, mul_one, inv_mul_cancel₀ hx, add_comm]
      rw [e, mul_zpow, inv_zpow', neg_neg]

end Scheme

section EnsembleMap

universe u

variable {I : Type u} [Fintype I] {F : Type*} [Field F]

/-- The cluster ensemble map on points is the cluster ensemble map of the split tori: a point of
the seed `A`-torus with values in a field `F` is a homomorphism `φ` from the ring of Laurent
polynomials to `F`, with the coordinates `φ A_j`; its image under the cluster ensemble map
`Cluster.CoordinateSeed.ensembleMap` is the homomorphism `φ` composed with the pullback of
functions, and the coordinates of the image are given by `ensemblePoint`. -/
theorem ensemblePoint_eq_ensemblePullback (s : CoordinateSeed I)
    (φ : AddMonoidAlgebra ℤ (I →₀ ℤ) →+* F) (i : I) :
    ensemblePoint s (fun j => φ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℤ))) i =
      φ (s.ensemblePullback (AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : ℤ))) := by
  classical
  have hadd : ∀ v w : I →₀ ℤ, φ (AddMonoidAlgebra.single (v + w) (1 : ℤ)) =
      φ (AddMonoidAlgebra.single v (1 : ℤ)) * φ (AddMonoidAlgebra.single w (1 : ℤ)) :=
    fun v w => by rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hone : φ (AddMonoidAlgebra.single (0 : I →₀ ℤ) (1 : ℤ)) = 1 := by
    rw [← AddMonoidAlgebra.one_def, map_one]
  have hne : ∀ v : I →₀ ℤ, φ (AddMonoidAlgebra.single v (1 : ℤ)) ≠ 0 := fun v h => by
    have h1 := hadd v (-v)
    rw [add_neg_cancel, hone, h, zero_mul] at h1
    exact one_ne_zero h1
  have hzpow : ∀ (j : I) (c : ℤ),
      φ (AddMonoidAlgebra.single (Finsupp.single j c) (1 : ℤ)) =
        φ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℤ)) ^ c := by
    intro j c
    induction c using Int.induction_on with
    | zero => rw [Finsupp.single_zero, zpow_zero, hone]
    | succ n ih => rw [Finsupp.single_add, hadd, ih, zpow_add_one₀ (hne _)]
    | pred n ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, hadd, ih, ← sub_eq_add_neg, zpow_sub_one₀ (hne _)]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hadd, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, hone]
  have hsum : ∀ (t : Finset I) (c : I → ℤ),
      φ (AddMonoidAlgebra.single (∑ j ∈ t, Finsupp.single j (c j)) (1 : ℤ)) =
        ∏ j ∈ t, φ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℤ)) ^ c j := by
    intro t c
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, hone]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih, hzpow]
  have hchar : s.ensembleCharacter (Finsupp.single i (1 : ℤ)) =
      ∑ j, Finsupp.single j (⌊s.ε i j⌋) := by
    unfold ensembleCharacter
    rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
    ext j
    simp [exponent, Finsupp.single_apply]
  unfold ensemblePoint ensemblePullback
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, hchar, hsum]

end EnsembleMap

end Cluster.SeedTorusMutationSanity

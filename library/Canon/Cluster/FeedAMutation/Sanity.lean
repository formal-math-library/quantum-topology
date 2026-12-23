import Canon.Cluster.FeedAMutation
import Canon.Cluster.FeedAVariety
import Canon.Cluster.SeedTorusMutation
import Canon.Lemmas.Cluster.FeedExamples
import Canon.Skein.Cluster.Ensemble.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tests for the cluster `A`-mutation of a feed

* The formulas of the source: the coordinates other than the one at the direction are kept, and
  the exchange relation holds, with the two monomials written over the indices `j` with
  `ε_kj > 0` and with `ε_kj < 0`, or with the positive parts of `ε_kj` and of `-ε_kj` as
  exponents.
* Properties: the mutation of the mutated feed in the same direction undoes the mutation where
  the coordinate at the direction and the sum of the two monomials do not vanish; the mutation
  commutes with homomorphisms of fields and with relabellings of feeds; it depends on the row of
  the direction only, and does not change when that row changes sign.
* The generic point: in the field of rational functions of the torus, at the family of the
  coordinate functions, the values are the pullbacks of the coordinates; the new coordinate is
  not zero, and the mutation back gives the coordinate functions again.
* Values for the feeds of the types `A₁`, `A₂`, `B₂` and `A₃`; the mutation is not the identity,
  and it takes a point of the torus with `1 + A_1 = 0` in type `A₂` outside the torus.
* The pentagon: for the feed of type `A₂`, five mutations in the directions `0, 1, 0, 1, 0`
  interchange the two coordinates.
* Agreement with the mutation of the feed `A`-tori on coordinates of the cluster `A`-variety,
  with the mutation of the seed `A`-tori, and with the mutation of clusters of the feeds with
  integer multipliers.
-/

namespace Cluster.FeedAMutationSanity

open RationalFeed RationalFeed.ClusterTransformation

section Formula

variable {I : Type*} {K : Type*} [Field K]

/-- The mutation keeps the coordinates other than the one at the direction:
`μ_k^* A'_j = A_j` for `j ≠ k`. -/
theorem aMutation_of_ne [Finite I] (i : RationalFeed I) {k j : I} (h : j ≠ k) (a : I → K) :
    aMutation i k a j = a j := by
  simp only [aMutation, if_neg h]

/-- The formula of the source for the new coordinate, with the products over the finite sets of
the indices `j` with `ε_kj > 0` and with `ε_kj < 0`. -/
theorem aMutation_self [Fintype I] (i : RationalFeed I) (k : I) (a : I → K) :
    aMutation i k a k =
      (a k)⁻¹ * (∏ j ∈ Finset.univ.filter (fun j => 0 < i.ε k j), a j ^ i.ε k j +
        ∏ j ∈ Finset.univ.filter (fun j => i.ε k j < 0), a j ^ (-i.ε k j)) := by
  simp only [aMutation, if_true]
  rw [finprod_cond_eq_prod_of_cond_iff _ (t := Finset.univ.filter (fun j => 0 < i.ε k j))
      (by simp),
    finprod_cond_eq_prod_of_cond_iff _ (t := Finset.univ.filter (fun j => i.ε k j < 0))
      (by simp)]

/-- The new coordinate with the two monomials `A_k^+ = ∏_j A_j ^ [ε_kj]_+` and
`A_k^- = ∏_j A_j ^ [-ε_kj]_+`, products over all indices with the positive parts as
exponents. -/
theorem aMutation_self_eq_prod [Fintype I] (i : RationalFeed I) (k : I) (a : I → K) :
    aMutation i k a k =
      (a k)⁻¹ * (∏ j, a j ^ (i.ε k j).toNat + ∏ j, a j ^ (-i.ε k j).toNat) := by
  have key : ∀ (y : K) (n : ℤ), y ^ n.toNat = if 0 < n then y ^ n else 1 := fun y n => by
    split_ifs with h
    · rw [← zpow_natCast, Int.toNat_of_nonneg h.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]
  rw [aMutation_self, Finset.prod_filter, Finset.prod_filter]
  congr 2
  · exact Finset.prod_congr rfl fun j _ => (key _ _).symm
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [key]
    simp only [Left.neg_pos_iff]

/-- The exchange relation: on the torus, the product of the old and the new coordinate at the
direction is the sum of the two monomials. -/
theorem mul_aMutation_self [Fintype I] (i : RationalFeed I) (k : I) (a : I → K) (hk : a k ≠ 0) :
    a k * aMutation i k a k =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < i.ε k j), a j ^ i.ε k j +
        ∏ j ∈ Finset.univ.filter (fun j => i.ε k j < 0), a j ^ (-i.ε k j) := by
  rw [aMutation_self, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

end Formula

section Properties

variable {I : Type*} {K : Type*} [Field K]

/-- The mutation depends on the feed through the row of the direction in its exchange matrix,
and does not change when the row changes sign: the two monomials are interchanged. -/
theorem aMutation_congr [Finite I] {i i' : RationalFeed I} {k : I}
    (h : (∀ j, i'.ε k j = i.ε k j) ∨ ∀ j, i'.ε k j = -i.ε k j) (a : I → K) :
    aMutation i' k a = aMutation i k a := by
  cases nonempty_fintype I
  funext j
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self, aMutation_self]
    rcases h with h | h
    · simp only [h]
    · simp only [h, Left.neg_pos_iff, Left.neg_neg_iff, neg_neg]
      rw [add_comm]
  · rw [aMutation_of_ne _ hj, aMutation_of_ne _ hj]

/-- The diagonal entries of the exchange matrix of a feed vanish. -/
theorem ε_self [Finite I] (i : RationalFeed I) (k : I) : i.ε k k = 0 := by
  have h := i.skew k k
  have hd := (i.d_pos k).ne'
  field_simp at h
  have h2 : (i.ε k k : ℚ) = 0 := by linarith
  exact_mod_cast h2

/-- The row of the direction in the exchange matrix of the mutated feed is the opposite of the
row of the feed. -/
theorem mutation_ε_row [Finite I] (i : RationalFeed I) (k j : I) :
    (mutation i k).ε k j = -i.ε k j := by
  simp [mutation, mutationMatrix]

/-- Birationality: the mutation of the mutated feed in the same direction takes the mutated
point back, when the coordinate at the direction and the sum of the two monomials do not
vanish. -/
theorem aMutation_aMutation [Fintype I] (i : RationalFeed I) (k : I) (a : I → K) (hk : a k ≠ 0)
    (hs : ∏ j, a j ^ (i.ε k j).toNat + ∏ j, a j ^ (-i.ε k j).toNat ≠ 0) :
    aMutation (mutation i k) k (aMutation i k a) = a := by
  have key : ∀ e : I → ℤ, e k = 0 →
      ∏ j, aMutation i k a j ^ (e j).toNat = ∏ j, a j ^ (e j).toNat := fun e he => by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · rw [hj, he, Int.toNat_zero, pow_zero, pow_zero]
    · rw [aMutation_of_ne i hj]
  rw [aMutation_congr (i := i) (Or.inr (mutation_ε_row i k))]
  funext j
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod, aMutation_self_eq_prod,
      key (fun l => i.ε j l) (ε_self i j), key (fun l => -i.ε j l) (by rw [ε_self, neg_zero])]
    field_simp
  · rw [aMutation_of_ne _ hj, aMutation_of_ne _ hj]

/-- The mutation is given by the same formulas over every field: it commutes with
homomorphisms of fields. -/
theorem map_aMutation [Finite I] {L : Type*} [Field L] (φ : K →+* L) (i : RationalFeed I)
    (k : I) (a : I → K) : aMutation i k (fun j => φ (a j)) = fun j => φ (aMutation i k a j) := by
  cases nonempty_fintype I
  funext j
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod, aMutation_self_eq_prod, map_mul, map_inv₀, map_add, map_prod,
      map_prod]
    simp only [map_pow]
  · rw [aMutation_of_ne _ hj, aMutation_of_ne _ hj]

/-- The mutation commutes with the relabellings of feeds, whose maps of feed `A`-tori are given
by `σ^* A'_{σ j} = A_j`: relabelling the coordinates and mutating in the direction `σ k` is
mutating in the direction `k` and relabelling. -/
theorem aMutation_relabel [Finite I] {I' : Type*} [Finite I'] (σ : I ≃ I') {i : RationalFeed I}
    {i' : RationalFeed I'} (h : IsRelabelling σ i i') (k : I) (a : I → K) :
    aMutation i' (σ k) (a ∘ σ.symm) = aMutation i k a ∘ σ.symm := by
  cases nonempty_fintype I
  cases nonempty_fintype I'
  have hε : ∀ j, i'.ε (σ k) (σ j) = i.ε k j := fun j => h.1 k j
  funext j'
  obtain ⟨j, rfl⟩ := σ.surjective j'
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod, aMutation_self_eq_prod, Function.comp_apply,
      Equiv.symm_apply_apply, ← Equiv.prod_comp σ, ← Equiv.prod_comp σ
        (fun j' => (a ∘ σ.symm) j' ^ (-i'.ε (σ j) j').toNat)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hε]
  · rw [aMutation_of_ne _ (fun h' => hj (σ.injective h')), aMutation_of_ne _ hj,
      Function.comp_apply, Equiv.symm_apply_apply]

end Properties

section GenericPoint

variable {I : Type*}

/-- A monomial in the coordinate functions, with natural exponents, is a polynomial with value
`1` at the point `(1, …, 1)`. -/
theorem exists_monomial [Fintype I] (e : I → ℕ) :
    ∃ p : MvPolynomial I ℤ, MvPolynomial.eval (fun _ => (1 : ℤ)) p = 1 ∧
      ∏ j, (coordinate j : FractionRing (MvPolynomial I ℤ)) ^ e j =
        algebraMap (MvPolynomial I ℤ) _ p :=
  ⟨∏ j, MvPolynomial.X j ^ e j, by simp, by simp [coordinate]⟩

/-- The sum of the two monomials of an exchange relation is not zero in the field of rational
functions of the torus: it is a polynomial with value `2` at the point `(1, …, 1)`. -/
theorem monomials_add_ne_zero [Fintype I] (e e' : I → ℕ) :
    ∏ j, (coordinate j : FractionRing (MvPolynomial I ℤ)) ^ e j +
      ∏ j, (coordinate j : FractionRing (MvPolynomial I ℤ)) ^ e' j ≠ 0 := by
  obtain ⟨p, hp, hp'⟩ := exists_monomial e
  obtain ⟨q, hq, hq'⟩ := exists_monomial e'
  rw [hp', hq', ← map_add]
  intro h
  have h2 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ))
    (IsFractionRing.injective (MvPolynomial I ℤ) _ (h.trans (map_zero _).symm))
  rw [map_add, hp, hq, map_zero] at h2
  omega

/-- The pullbacks of the coordinates: in the field of rational functions of the feed `A`-torus
of a feed, at the family of the coordinate functions `A_j`, the mutation gives `A_j` for
`j ≠ k`, and at `k` the rational function
`A_k⁻¹ * (∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj))`. -/
theorem aMutation_coordinate [Fintype I] (i : RationalFeed I) (k : I) :
    (∀ j, j ≠ k → aMutation i k (fun l => (coordinate l : FractionRing (MvPolynomial I ℤ))) j =
      coordinate j) ∧
    aMutation i k (fun l => (coordinate l : FractionRing (MvPolynomial I ℤ))) k =
      (coordinate k)⁻¹ *
        (∏ j ∈ Finset.univ.filter (fun j => 0 < i.ε k j), coordinate j ^ i.ε k j +
          ∏ j ∈ Finset.univ.filter (fun j => i.ε k j < 0), coordinate j ^ (-i.ε k j)) :=
  ⟨fun _ hj => aMutation_of_ne i hj _, aMutation_self i k _⟩

/-- The pullback of the coordinate at the direction is not the zero function: the mutation
takes the generic point of the first torus into the second torus. -/
theorem aMutation_coordinate_ne_zero [Fintype I] (i : RationalFeed I) (k j : I) :
    aMutation i k (fun l => (coordinate l : FractionRing (MvPolynomial I ℤ))) j ≠ 0 := by
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod]
    exact mul_ne_zero (inv_ne_zero (algebraMap_X_ne_zero j)) (monomials_add_ne_zero _ _)
  · rw [aMutation_of_ne _ hj]
    exact algebraMap_X_ne_zero j

/-- Birationality at the generic point, without conditions: the mutation of the mutated feed in
the same direction takes the pullbacks of the coordinates back to the coordinate functions, so
`μ_k μ_k` is the identity as a rational map. -/
theorem aMutation_aMutation_coordinate [Fintype I] (i : RationalFeed I) (k : I) :
    aMutation (mutation i k) k
        (aMutation i k fun l => (coordinate l : FractionRing (MvPolynomial I ℤ))) =
      fun l => coordinate l :=
  aMutation_aMutation i k _ (algebraMap_X_ne_zero k) (monomials_add_ne_zero _ _)

end GenericPoint

section Values

variable {K : Type*} [Field K]

/-- Value: in type `A₁` both monomials are empty products, and the new coordinate is `2 / A`. -/
theorem aMutation_typeA1 (a : Fin 1 → K) : aMutation typeA1 0 a = fun _ => (a 0)⁻¹ * 2 := by
  funext j
  rw [Subsingleton.elim j 0, aMutation_self_eq_prod]
  simp [typeA1, one_add_one_eq_two]

/-- Value: in type `A₂` the mutation at `0` takes `(A_0, A_1)` to `((A_1 + 1) / A_0, A_1)`. -/
theorem aMutation_typeA2_zero (a : Fin 2 → K) :
    aMutation typeA2 0 a = ![(a 0)⁻¹ * (a 1 + 1), a 1] := by
  funext j
  fin_cases j
  · change aMutation typeA2 0 a 0 = (a 0)⁻¹ * (a 1 + 1)
    rw [aMutation_self_eq_prod]
    simp [typeA2, Fin.prod_univ_two]
  · exact aMutation_of_ne typeA2 (by decide) _

/-- Value: in type `A₂` the mutation at `1` takes `(A_0, A_1)` to `(A_0, (1 + A_0) / A_1)`. -/
theorem aMutation_typeA2_one (a : Fin 2 → K) :
    aMutation typeA2 1 a = ![a 0, (a 1)⁻¹ * (1 + a 0)] := by
  funext j
  fin_cases j
  · exact aMutation_of_ne typeA2 (by decide) _
  · change aMutation typeA2 1 a 1 = (a 1)⁻¹ * (1 + a 0)
    rw [aMutation_self_eq_prod]
    simp [typeA2, Fin.prod_univ_two]

/-- Value: in type `B₂`, with the exchange matrix `!![0, 1; -2, 0]`, the mutation at `1` takes
`(A_0, A_1)` to `(A_0, (1 + A_0 ^ 2) / A_1)`: the exponent is the entry `ε_10` of the row `1`,
not the entry `ε_01` of the column `1`. -/
theorem aMutation_typeB2_one (a : Fin 2 → K) :
    aMutation typeB2 1 a = ![a 0, (a 1)⁻¹ * (1 + a 0 ^ 2)] := by
  funext j
  fin_cases j
  · exact aMutation_of_ne typeB2 (by decide) _
  · change aMutation typeB2 1 a 1 = (a 1)⁻¹ * (1 + a 0 ^ 2)
    rw [aMutation_self_eq_prod]
    simp [typeB2, Fin.prod_univ_two]

/-- Value: in type `B₂` the mutation at `0` takes `(A_0, A_1)` to `((A_1 + 1) / A_0, A_1)`. -/
theorem aMutation_typeB2_zero (a : Fin 2 → K) :
    aMutation typeB2 0 a = ![(a 0)⁻¹ * (a 1 + 1), a 1] := by
  funext j
  fin_cases j
  · change aMutation typeB2 0 a 0 = (a 0)⁻¹ * (a 1 + 1)
    rw [aMutation_self_eq_prod]
    simp [typeB2, Fin.prod_univ_two]
  · exact aMutation_of_ne typeB2 (by decide) _

/-- Value: in type `A₃` with the orientation `0 → 1 → 2` the mutation at the middle index takes
`(A_0, A_1, A_2)` to `(A_0, (A_2 + A_0) / A_1, A_2)`: both monomials have one factor. -/
theorem aMutation_typeA3_one (a : Fin 3 → K) :
    aMutation typeA3 1 a = ![a 0, (a 1)⁻¹ * (a 2 + a 0), a 2] := by
  funext j
  fin_cases j
  · exact aMutation_of_ne typeA3 (by decide) _
  · change aMutation typeA3 1 a 1 = (a 1)⁻¹ * (a 2 + a 0)
    rw [aMutation_self_eq_prod]
    simp [typeA3, Fin.prod_univ_three]
  · exact aMutation_of_ne typeA3 (by decide) _

/-- Value: in type `A₂` the mutation at `0` takes the rational point `(2, 5)` to `(3, 5)`. -/
theorem aMutation_typeA2_two_five : aMutation typeA2 0 ![(2 : ℚ), 5] = ![3, 5] := by
  rw [aMutation_typeA2_zero]
  norm_num

/-- Value: in type `B₂` the mutation at `1` takes the rational point `(2, 5)` to `(2, 1)`. -/
theorem aMutation_typeB2_two_five : aMutation typeB2 1 ![(2 : ℚ), 5] = ![2, 1] := by
  rw [aMutation_typeB2_one]
  norm_num

/-- The mutation is not the identity map of the family of coordinates. -/
theorem aMutation_typeA2_ne : aMutation typeA2 0 ![(2 : ℚ), 5] ≠ ![2, 5] := by
  rw [aMutation_typeA2_two_five]
  intro h
  have := congrFun h 0
  norm_num at this

/-- The mutation is a rational map and not a morphism of the tori: in type `A₂` the point
`(2, -1)` of the torus, where the sum `A_1 + 1` of the two monomials vanishes, goes to a family
with a coordinate `0`, outside the torus; and the mutation back does not return it. -/
theorem aMutation_typeA2_two_neg_one :
    aMutation typeA2 0 ![(2 : ℚ), -1] = ![0, -1] ∧
      aMutation (mutation typeA2 0) 0 (aMutation typeA2 0 ![(2 : ℚ), -1]) ≠ ![2, -1] := by
  have h1 : aMutation typeA2 0 ![(2 : ℚ), -1] = ![0, -1] := by
    rw [aMutation_typeA2_zero]
    norm_num
  refine ⟨h1, ?_⟩
  rw [aMutation_congr (i := typeA2) (Or.inr (mutation_ε_row typeA2 0)), h1,
    aMutation_typeA2_zero]
  intro h
  have := congrFun h 0
  norm_num at this

end Values

section Pentagon

variable {K : Type*} [Field K]

/-- A mutation of a feed whose exchange matrix is that of the feed of type `A₂` or its opposite
gives a feed of the same kind. -/
theorem mutation_typeA2_or (f : RationalFeed (Fin 2)) (k : Fin 2)
    (h : f.ε = typeA2.ε ∨ f.ε = -typeA2.ε) :
    (mutation f k).ε = typeA2.ε ∨ (mutation f k).ε = -typeA2.ε := by
  rcases h with h | h
  · right
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [mutation, mutationMatrix, h, typeA2]
  · left
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [mutation, mutationMatrix, h, typeA2]

/-- On a feed whose exchange matrix is that of the feed of type `A₂` or its opposite, the
mutations are those of the feed of type `A₂`. -/
theorem aMutation_of_typeA2_or (f : RationalFeed (Fin 2)) (k : Fin 2)
    (h : f.ε = typeA2.ε ∨ f.ε = -typeA2.ε) (a : Fin 2 → K) :
    aMutation f k a = aMutation typeA2 k a := by
  rcases h with h | h
  · exact aMutation_congr (Or.inl fun j => by rw [h]) a
  · exact aMutation_congr (Or.inr fun j => by rw [h, Matrix.neg_apply]) a

/-- The pentagon relation of type `A₂`, the `(h + 2)`-gon relation of the source for `h = 3`:
five mutations in the directions `0, 1, 0, 1, 0`, each of the feed reached so far, take the
point `(A_0, A_1)` to `(A_1, A_0)`, the image under the interchange of the two indices, where no
denominator vanishes. -/
theorem aMutation_pentagon (a : Fin 2 → K) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h2 : a 0 + 1 ≠ 0)
    (h3 : a 1 + 1 ≠ 0) (h4 : a 0 + a 1 + 1 ≠ 0) :
    aMutation (mutation (mutation (mutation (mutation typeA2 0) 1) 0) 1) 0
      (aMutation (mutation (mutation (mutation typeA2 0) 1) 0) 1
        (aMutation (mutation (mutation typeA2 0) 1) 0
          (aMutation (mutation typeA2 0) 1 (aMutation typeA2 0 a)))) = ![a 1, a 0] := by
  have e1 := mutation_typeA2_or typeA2 0 (Or.inl rfl)
  have e2 := mutation_typeA2_or _ 1 e1
  have e3 := mutation_typeA2_or _ 0 e2
  have e4 := mutation_typeA2_or _ 1 e3
  rw [aMutation_of_typeA2_or _ 0 e4, aMutation_of_typeA2_or _ 1 e3, aMutation_of_typeA2_or _ 0 e2,
    aMutation_of_typeA2_or _ 1 e1]
  simp only [aMutation_typeA2_zero, aMutation_typeA2_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hy1 : (a 1)⁻¹ * (1 + (a 0)⁻¹ * (a 1 + 1)) = (a 0 + a 1 + 1) / (a 0 * a 1) := by
    field_simp
    ring
  have hx2 : ((a 0)⁻¹ * (a 1 + 1))⁻¹ * ((a 0 + a 1 + 1) / (a 0 * a 1) + 1) = (a 0 + 1) / a 1 := by
    field_simp
    ring
  have hy2 : ((a 0 + a 1 + 1) / (a 0 * a 1))⁻¹ * (1 + (a 0 + 1) / a 1) = a 0 := by
    field_simp
    ring
  have hx3 : ((a 0 + 1) / a 1)⁻¹ * (a 0 + 1) = a 1 := by
    field_simp
  rw [hy1, hx2, hy2, hx3]

/-- The pentagon relation at the generic point, without conditions: as a rational map, the
composite of the five mutations is the interchange of the two coordinates. -/
theorem aMutation_pentagon_coordinate :
    aMutation (mutation (mutation (mutation (mutation typeA2 0) 1) 0) 1) 0
      (aMutation (mutation (mutation (mutation typeA2 0) 1) 0) 1
        (aMutation (mutation (mutation typeA2 0) 1) 0
          (aMutation (mutation typeA2 0) 1 (aMutation typeA2 0
            fun l => (coordinate l : FractionRing (MvPolynomial (Fin 2) ℤ)))))) =
      ![coordinate 1, coordinate 0] := by
  have key : ∀ p : MvPolynomial (Fin 2) ℤ, MvPolynomial.eval (fun _ => (1 : ℤ)) p ≠ 0 →
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)) p ≠ 0 :=
    fun p hp h => hp (by
      rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _ (h.trans (map_zero _).symm),
        map_zero])
  refine aMutation_pentagon _ (algebraMap_X_ne_zero 0) (algebraMap_X_ne_zero 1) ?_ ?_ ?_
  · have := key (MvPolynomial.X 0 + 1) (by simp)
    rwa [map_add, map_one] at this
  · have := key (MvPolynomial.X 1 + 1) (by simp)
    rwa [map_add, map_one] at this
  · have := key (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) (by simp)
    rwa [map_add, map_add, map_one] at this

end Pentagon

section Links

variable {I : Type*} {K : Type*} [Field K]

/-- The mutation is the mutation of feed `A`-tori on coordinates that the cluster `A`-variety of
a feed is built from. -/
theorem aMutation_eq_mutateA [Finite I] (i : RationalFeed I) (k : I) (a : I → K) :
    aMutation i k a = mutateA i k a := by
  cases nonempty_fintype I
  funext j
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod]
    simp only [mutateA, Function.update_self, finprod_eq_prod_of_fintype]
  · rw [aMutation_of_ne _ hj]
    simp only [mutateA, Function.update_apply, if_neg hj]

/-- The seed in coordinate form of a feed: no vertex is frozen. -/
def toCoordinateSeed [Finite I] (i : RationalFeed I) : CoordinateSeed I where
  frozen := ∅
  ε j l := i.ε j l
  d := i.d
  integral j l _ := ⟨i.ε j l, rfl⟩
  d_pos := i.d_pos
  skew := i.skew

/-- The mutation of the feed `A`-torus is the mutation of the seed `A`-torus of the seed of the
feed. -/
theorem aMutation_eq_seed_aMutation [Fintype I] [DecidableEq I] (i : RationalFeed I) (k : I)
    (a : I → K) :
    aMutation i k a = CoordinateSeed.IsSeedTorusMap.aMutation (toCoordinateSeed i) k a := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod, CoordinateSeed.IsSeedTorusMap.aMutation, Function.update_self,
      div_eq_inv_mul]
    simp only [toCoordinateSeed, Int.floor_intCast]
  · rw [aMutation_of_ne i hj, CoordinateSeed.IsSeedTorusMap.aMutation, Function.update_of_ne hj]

/-- The feed with rational multipliers of a feed with integer multipliers. -/
def ofFeed [Finite I] (f : ClusterAlgebra.Feed I) : RationalFeed I where
  ε := f.ε
  d j := f.d j
  d_pos j := by exact_mod_cast f.d_pos j
  skew j l := by
    have hj : (f.d j : ℚ) ≠ 0 := by exact_mod_cast (f.d_pos j).ne'
    have hl : (f.d l : ℚ) ≠ 0 := by exact_mod_cast (f.d_pos l).ne'
    have h : (f.ε j l : ℚ) * f.d j = -(f.ε l j * f.d l) := by exact_mod_cast f.skew j l
    field_simp
    linear_combination h

/-- For a feed with integer multipliers the mutation is the mutation of clusters
`ClusterAlgebra.Feed.mutateACluster`. -/
theorem aMutation_eq_mutateACluster [Fintype I] [DecidableEq I] (f : ClusterAlgebra.Feed I)
    (k : I) (a : I → K) : aMutation (ofFeed f) k a = f.mutateACluster k a := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [aMutation_self_eq_prod, ClusterAlgebra.Feed.mutateACluster, Function.update_self]
    rfl
  · rw [aMutation_of_ne _ hj, ClusterAlgebra.Feed.mutateACluster, Function.update_of_ne hj]

end Links

end Cluster.FeedAMutationSanity

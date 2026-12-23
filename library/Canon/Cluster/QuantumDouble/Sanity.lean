/-
Tests for the quantum double.
-/
import Canon.Cluster.FeedQuantumTorus.Sanity
import Canon.Cluster.QuantumDouble
import Canon.Cluster.QuantumXVariety.Sanity
import Canon.Cluster.SymplecticDouble
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.QuantumDouble
import Canon.Lemmas.Cluster.QuantumDoubleInvolution
import Canon.Models.Cluster.QuantumDoubleA2

/-!
# Tests for `Cluster.IsQuantumDouble`

* The quantum torus algebra of the double: the entries of the matrix of
  `Cluster.IsQuantumDouble.doubleFeed`, the relations of the generators `B k` and `X k` in the
  form of the source (`inv_mul_X_mul_B_self`, `X_mul_B_of_ne`, `B_mul_B`, `X_mul_X`), the
  monomials in the generators `B k`, and the involution (`star_B_X_qRoot`).
* The formula: values of the factor and of the images of the generators `B'` in `ℚ` for the
  feed of type `B₂`, where `q_0 = q` and `q_1 = q ^ (1 / 2)` (`mutationImageB_b2`), the image of
  `B' k` in the form of the source (`mutationImageB_self`) and in its closed form
  `(B⁻ k + q_k * X k * B⁺ k) * (B k)⁻¹ * (1 + q_k⁻¹ * X k)⁻¹` (`mutationImageB_eq_closed_form`),
  and the mutation of the symplectic double at `q = 1` (`mutationImageB_one`).
* The quantum mutation as a morphism of `QTor*`: for every feed, with any multipliers, the
  formulas give an isomorphism of `QTor*`, the composite of the monomial map and of the
  conjugation by the ratio of quantum dilogarithms (`exists_iso_doubleMutation`); the feed of
  type `A₂` (`exists_iso_doubleMutation_a2`); the quantum mutations of a feed and of its mutation
  in the same direction are inverse to each other (`mutation_comp_mutation`).
* The groupoid: a feed has at most one quantum double (`eq_of_isQuantumDouble`); the values
  of a quantum double on the morphisms given by feed isomorphisms and by mutations
  (`torusMap_isoHom`, `torusMap_mutationHom`), in the form of the source; a quantum mutation
  followed by the quantum mutation of the mutated feed in the same direction is the identity;
  the homomorphisms commute with the involutions (`star_torusMap`); the multipliers of the feed
  are integers (`not_isQuantumDouble_halfPointFeed`).
* An example: a feed on one index has a quantum double, and exactly one, in which a mutation
  inverts the generators `B` and `X` (`existsUnique_isQuantumDouble_pointFeed`,
  `exists_isQuantumDouble_punit`); the functor that sends the mutations to relabellings is not
  one (`not_isQuantumDouble_pointRelabelFunctor`).
* The degenerate case: the feed on the empty index set has a quantum double, whose algebras
  have no generators `B` and `X` (`isQuantumDouble_emptyDouble`).
* An example with `ε ≠ 0`: the feed of Kronecker type has a quantum double, and exactly one
  (`existsUnique_isQuantumDouble_kroneckerFeed`); the images of the generators `B'` under its
  quantum mutations (`torusMap_mutationHom_kroneckerFeed`).
* An example with a polygon relation: the groupoid of the feed of type `A₂` has a pentagon
  relation, and the feed has a quantum double, and exactly one
  (`existsUnique_isQuantumDouble_a2Feed`).
-/

namespace Cluster

namespace QuantumDoubleSanity

open CategoryTheory Opposite SaturatedCoordinateGroupoid IsQuantumDouble Feed
open IsQuantumXVariety (isoHom mutationHom mutationImage mutationFactor)
open Feed.SkewField (qRoot)

/-! ### The quantum torus algebra of the double -/

section Torus

variable {I : Type} [Finite I]

/-- The matrix of the feed of the double vanishes at two generators `B`. -/
theorem doubleFeed_ε_inl_inl (f : Feed I) (k l : I) :
    (doubleFeed f).ε (Sum.inl k) (Sum.inl l) = 0 := by
  simp [doubleFeed]

/-- The matrix of the feed of the double at two generators `X` is the matrix of the feed. -/
theorem doubleFeed_ε_inr_inr (f : Feed I) (k l : I) :
    (doubleFeed f).ε (Sum.inr k) (Sum.inr l) = f.ε k l := by
  simp [doubleFeed]

/-- The matrix of the feed of the double has the entry `1` at `(X k, B k)` and `-1` at
`(B k, X k)`. -/
theorem doubleFeed_ε_self (f : Feed I) (k : I) :
    (doubleFeed f).ε (Sum.inr k) (Sum.inl k) = 1 ∧
      (doubleFeed f).ε (Sum.inl k) (Sum.inr k) = -1 := by
  simp [doubleFeed]

/-- The matrix of the feed of the double vanishes at `(X k, B l)` and `(B l, X k)` for
`k ≠ l`. -/
theorem doubleFeed_ε_of_ne (f : Feed I) {k l : I} (h : k ≠ l) :
    (doubleFeed f).ε (Sum.inr k) (Sum.inl l) = 0 ∧
      (doubleFeed f).ε (Sum.inl l) (Sum.inr k) = 0 := by
  classical
  simp [doubleFeed, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

/-- Both copies of the index set carry the multipliers of the feed. -/
theorem doubleFeed_d (f : Feed I) (k : I) :
    (doubleFeed f).d (Sum.inl k) = f.d k ∧ (doubleFeed f).d (Sum.inr k) = f.d k :=
  ⟨rfl, rfl⟩

/-- The least common multiple `N` of the multipliers of the double is that of the feed, so
that the quantum torus algebra of the double has the same scalars. -/
theorem lcmD_doubleFeed (f : Feed I) :
    QuantumTorus.lcmD (doubleFeed f) = QuantumTorus.lcmD f :=
  IsQuantumDouble.lcmD_doubleFeed f

/-- The relation of the generators `X k` and `B k`: `X k * B k = q_k ^ 2 * (B k * X k)`,
where `q_k = q ^ (1 / d k)` is the power of `q ^ (1 / N)` of exponent `N / d k`. -/
theorem X_mul_B_self (f : Feed I) (k : I) :
    IsQuantumDouble.X f k * B f k =
      (qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k)) ^ 2 *
        (B f k * IsQuantumDouble.X f k) := by
  have h : IsQuantumDouble.X f k * B f k = _ :=
    QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr k) (Sum.inl k)
  rw [scaledSkew_inr_inl, if_pos rfl] at h
  rw [h, ← pow_mul, ← zpow_natCast]
  congr 2
  push_cast
  ring

/-- The relation of the generators `X k` and `B k` in the form of the source:
`q_k⁻¹ * X k * B k = q_k * B k * X k`. -/
theorem inv_mul_X_mul_B_self (f : Feed I) (k : I) :
    (qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k))⁻¹ * IsQuantumDouble.X f k * B f k =
      qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k) * B f k * IsQuantumDouble.X f k := by
  have h0 : qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k) ≠ 0 :=
    pow_ne_zero _ (QuantumTorusCatSanity.qRoot_ne_zero _)
  rw [mul_assoc, X_mul_B_self, pow_two, mul_assoc, inv_mul_cancel_left₀ h0, mul_assoc]

/-- The sign of the exponent in the relation of `X k` and `B k`: the product `X k * B k` is
not `q_k ^ (-2) * (B k * X k)`, as `q ^ (1 / N)` is not a root of unity. -/
theorem X_mul_B_self_ne (f : Feed I) (k : I) :
    IsQuantumDouble.X f k * B f k ≠
      ((qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k)) ^ 2)⁻¹ *
        (B f k * IsQuantumDouble.X f k) := by
  intro h
  rw [X_mul_B_self] at h
  have hBX : B f k * IsQuantumDouble.X f k ≠ 0 :=
    mul_ne_zero (QuantumTorusCatSanity.X_ne_zero _ _) (QuantumTorusCatSanity.X_ne_zero _ _)
  have h1 := mul_right_cancel₀ hBX h
  have hq0 : qRoot (doubleFeed f) ≠ 0 := QuantumTorusCatSanity.qRoot_ne_zero _
  have h2 : qRoot (doubleFeed f) ^ ((4 * (QuantumTorus.lcmD f / f.d k) : ℕ) : ℤ) =
      qRoot (doubleFeed f) ^ (0 : ℤ) := by
    have h3 : (qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k)) ^ 2 *
        (qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k)) ^ 2 = 1 := by
      nth_rewrite 2 [h1]
      exact mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hq0))
    rw [zpow_zero, zpow_natCast, ← h3, ← pow_mul, ← pow_add]
    congr 1
    ring
  have h4 : ((4 * (QuantumTorus.lcmD f / f.d k) : ℕ) : ℤ) = 0 :=
    QuantumTorusCatSanity.qRoot_zpow_injective (doubleFeed f) h2
  have hpos : 0 < QuantumTorus.lcmD f / f.d k :=
    Nat.div_pos (Nat.le_of_dvd (QuantumTorus.lcmD_pos f) (QuantumTorus.d_dvd_lcmD f k))
      (f.d_pos k)
  omega

/-- The generators `X k` and `B l` commute for `k ≠ l`. -/
theorem X_mul_B_of_ne (f : Feed I) {k l : I} (h : k ≠ l) :
    IsQuantumDouble.X f k * B f l = B f l * IsQuantumDouble.X f k := by
  have h1 := QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr k) (Sum.inl l)
  rw [scaledSkew_inr_inl, if_neg h, mul_zero, zpow_zero, one_mul] at h1
  exact h1

/-- The generators `B k` commute with each other. -/
theorem B_mul_B (f : Feed I) (k l : I) : B f k * B f l = B f l * B f k := by
  have h1 := QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inl k) (Sum.inl l)
  rw [scaledSkew_inl_inl, mul_zero, zpow_zero, one_mul] at h1
  exact h1

/-- The relation of the generators `X k` and `X l` is that of the quantum torus algebra of the
feed: `X k * X l = q ^ (2 * ε̂ k l) * (X l * X k)`, where `q ^ r` is the power of `q ^ (1 / N)`
of exponent `N * r`; in the form of the source,
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k`. -/
theorem X_mul_X (f : Feed I) (k l : I) :
    IsQuantumDouble.X f k * IsQuantumDouble.X f l =
      qRoot (doubleFeed f) ^ (2 * QuantumTorus.scaledSkew f k l) *
        (IsQuantumDouble.X f l * IsQuantumDouble.X f k) := by
  have h1 := QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr k) (Sum.inr l)
  rw [scaledSkew_inr_inr] at h1
  exact h1

/-- The monomial in the generators `B l` with all exponents zero is the unit. -/
theorem monomialB_zero (f : Feed I) : monomialB f 0 = 1 := by
  let : Fintype I := Fintype.ofFinite I
  exact IsQuantumDouble.monomialB_zero f

/-- The monomial in the generators `B l` with the exponent `1` at `k` and `0` elsewhere is the
generator `B k`. -/
theorem monomialB_single [DecidableEq I] (f : Feed I) (k : I) :
    monomialB f (Pi.single k 1) = B f k := by
  let : Fintype I := Fintype.ofFinite I
  exact IsQuantumDouble.monomialB_single f k

/-- The monomials in the generators `B l` multiply by adding the exponents: `monomialB f a` is
the product of the powers `(B l) ^ (a l)`. -/
theorem monomialB_add (f : Feed I) (a b : I → ℤ) :
    monomialB f (a + b) = monomialB f a * monomialB f b := by
  let : Fintype I := Fintype.ofFinite I
  classical
  exact IsQuantumDouble.monomialB_add f a b

/-- The monomial with the opposite exponents is the inverse. -/
theorem monomialB_neg (f : Feed I) (a : I → ℤ) : monomialB f (-a) = (monomialB f a)⁻¹ := by
  let : Fintype I := Fintype.ofFinite I
  exact IsQuantumDouble.monomialB_neg f a

/-- For a feed on two indices, the monomial with the exponents `(m, n)` is
`(B 0) ^ m * (B 1) ^ n`. -/
theorem monomialB_fin_two (f : Feed (Fin 2)) (m n : ℤ) :
    monomialB f ![m, n] = B f 0 ^ m * B f 1 ^ n := by
  have h : (![m, n] : Fin 2 → ℤ) = m • Pi.single 0 1 + n • Pi.single 1 1 := by
    ext l
    fin_cases l <;> simp
  rw [h, IsQuantumDouble.monomialB_add, IsQuantumDouble.monomialB_zsmul,
    IsQuantumDouble.monomialB_zsmul, IsQuantumDouble.monomialB_single,
    IsQuantumDouble.monomialB_single]

/-- Distinct exponents give distinct monomials in the generators `B l`. -/
theorem monomialB_injective (f : Feed I) : Function.Injective (monomialB f) := by
  let : Fintype I := Fintype.ofFinite I
  exact IsQuantumDouble.monomialB_injective f

/-- The generator `X k` commutes with the monomial `∏ l, B l ^ ε k l`, as `ε k k = 0`: the
element `X̃ k` is their product in either order. -/
theorem X_mul_monomialB_comm (f : Feed I) (k : I) :
    IsQuantumDouble.X f k * monomialB f (f.ε k) = monomialB f (f.ε k) * IsQuantumDouble.X f k := by
  let : Fintype I := Fintype.ofFinite I
  classical
  have h0 : (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) (Sum.elim (f.ε k) 0) = 0 := by
    rw [Skein.QuantumTorus.form_swap (doubleFeed f).torusForm_self (Sum.elim (f.ε k) 0),
      form_single_inr, expX_apply]
    simp [ε_self]
  have h := (isTwisted_gen f).mul_comm' (Pi.single (Sum.inr k) 1) (Sum.elim (f.ε k) 0)
  rw [h0, Skein.QuantumTorus.form_swap (doubleFeed f).torusForm_self (Pi.single (Sum.inr k) 1),
    h0, neg_zero, sub_zero, zpow_zero, Units.val_one, one_smul] at h
  rw [X_eq_gen]
  exact h

/-- The involution of the quantum torus algebra of the double fixes the generators `B k` and
`X k` and sends `q ^ (1 / N)` to its inverse. -/
theorem star_B_X_qRoot (f : Feed I) (k : I) :
    Feed.SkewField.star (doubleFeed f) (B f k) = MulOpposite.op (B f k) ∧
      Feed.SkewField.star (doubleFeed f) (IsQuantumDouble.X f k) =
        MulOpposite.op (IsQuantumDouble.X f k) ∧
      Feed.SkewField.star (doubleFeed f) (qRoot (doubleFeed f)) =
        MulOpposite.op (qRoot (doubleFeed f))⁻¹ :=
  ⟨QuantumTorusCatSanity.star_X _ _, QuantumTorusCatSanity.star_X _ _,
    QuantumTorusCatSanity.star_qRoot _⟩

end Torus

/-! ### The quantum mutation formula -/

section Formula

/-- A value of the factor of the image of `B' k`: for `q_k = 2`, `X k = 3` and `X̃ k = 5` it
is `(1 + 2 * 5) / (1 + 2 * 3) = 11 / 7`. -/
theorem mutationFactorB_two_three_five : mutationFactorB (2 : ℚ) 3 5 = 11 / 7 := by
  norm_num [mutationFactorB]

/-- Setting `q = 1` gives the factor `(1 + X̃ k) / (1 + X k)` of the mutation of the
symplectic double. -/
theorem mutationFactorB_one_left {K : Type*} [Field K] (x y : K) :
    mutationFactorB 1 x y = (1 + y) / (1 + x) := by
  rw [mutationFactorB, one_mul, one_mul, div_eq_mul_inv]

/-- If `X̃ k = X k`, as for a feed with the zero matrix, the factor is `1`. -/
theorem mutationFactorB_self {D : Type*} [DivisionRing D] (q x : D) (h : 1 + q * x ≠ 0) :
    mutationFactorB q x x = 1 :=
  mul_inv_cancel₀ h

variable {I : Type} [Finite I] {D : Type*} [DivisionRing D]

/-- The image of `B' j` for `j ≠ k` is `B j`, the monomial of the basis vector of `j`. -/
theorem mutationImageB_of_ne [DecidableEq I] (f : Feed I) (t : D) (Bm : (I → ℤ) → D) (X : I → D)
    {k j : I} (h : j ≠ k) : mutationImageB f t Bm X k j = Bm (Pi.single j 1) := by
  let : Fintype I := Fintype.ofFinite I
  exact IsQuantumDouble.mutationImageB_of_ne f t Bm X h

/-- The image of `B' k`, when the monomials are multiplicative in the exponents: it is
`(1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹ * ((B k)⁻¹ * B⁻ k)` with `X̃ k = X k * ∏ l, B l ^ ε k l`
and `B⁻ k = ∏ l, B l ^ max (-ε k l) 0`, the product over the `l` with `ε k l < 0` of the
powers `B l ^ (-ε k l)`. -/
theorem mutationImageB_self [DecidableEq I] (f : Feed I) (t : D) (Bm : (I → ℤ) → D) (X : I → D)
    (k : I) (hBm : ∀ a b, Bm (a + b) = Bm a * Bm b) (hneg : ∀ a, Bm (-a) = (Bm a)⁻¹) :
    mutationImageB f t Bm X k k =
      (1 + t ^ (QuantumTorus.lcmD f / f.d k) * (X k * Bm (f.ε k))) *
          (1 + t ^ (QuantumTorus.lcmD f / f.d k) * X k)⁻¹ *
        ((Bm (Pi.single k 1))⁻¹ * Bm fun l => max (-f.ε k l) 0) := by
  let : Fintype I := Fintype.ofFinite I
  have h : (fun l => max (-f.ε k l) 0 - (Pi.single k 1 : I → ℤ) l) =
      -Pi.single k 1 + fun l => max (-f.ε k l) 0 := by
    funext l
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [IsQuantumDouble.mutationImageB_self, h, hBm, hneg, mutationFactorB]

/-- Values of the images of the generators `B'` for a feed of type `B₂`, with the matrix of
rows `0, 2` and `-1, 0` and `d = (1, 2)`, so that `N = 2`, `q_0 = q` and `q_1 = q ^ (1 / 2)`.
For `q ^ (1 / 2) = 2`, `B = (3, 5)` and `X = (7, 11)`: in the direction `0`, where `q_0 = 4`,
`X̃ 0 = 7 * 5 ^ 2 = 175` and `(B 0)⁻¹ * B⁻ 0 = 1 / 3`, the image of `B' 0` is
`(1 + 4 * 175) / (1 + 4 * 7) * (1 / 3) = 701 / 87`, and the image of `B' 1` is `B 1 = 5`; in the
direction `1`, where `q_1 = 2`, `X̃ 1 = 11 / 3` and `(B 1)⁻¹ * B⁻ 1 = 3 / 5`, the image of
`B' 1` is `(1 + 2 * (11 / 3)) / (1 + 2 * 11) * (3 / 5) = 5 / 23`. -/
theorem mutationImageB_b2 (f : Feed (Fin 2)) (hε : f.ε = !![0, 2; -1, 0]) (hd : f.d = ![1, 2]) :
    mutationImageB f (2 : ℚ) (fun a => 3 ^ a 0 * 5 ^ a 1) ![7, 11] 0 0 = 701 / 87 ∧
      mutationImageB f (2 : ℚ) (fun a => 3 ^ a 0 * 5 ^ a 1) ![7, 11] 0 1 = 5 ∧
      mutationImageB f (2 : ℚ) (fun a => 3 ^ a 0 * 5 ^ a 1) ![7, 11] 1 1 = 5 / 23 := by
  have hN : QuantumTorus.lcmD f = 2 :=
    QuantumXVarietySanity.lcmD_of_d f (by rw [hd]; rfl) (by rw [hd]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · rw [IsQuantumDouble.mutationImageB_self, mutationFactorB, hN, hε, hd]
    norm_num
  · rw [IsQuantumDouble.mutationImageB_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
  · rw [IsQuantumDouble.mutationImageB_self, mutationFactorB, hN, hε, hd]
    norm_num

/-- Setting `q = 1` returns the classical mutation formulas: for `q ^ (1 / N) = 1`, in a field,
with the monomials `∏ l, B l ^ a l` of non-zero elements `B l`, the images of the generators
`B' j` and `X' j` under the quantum mutation of the double are the coordinates of the mutation
`Cluster.Feed.doubleMutation` of the symplectic double. -/
theorem mutationImageB_one {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (f : Feed I) (b x : I → K) (hb : ∀ l, b l ≠ 0) (k : I) :
    ((fun j => mutationImageB f 1 (fun a => ∏ l, b l ^ a l) x k j,
      fun j => mutationImage f 1 x k j) : (I → K) × (I → K)) =
      Cluster.Feed.doubleMutation f.ε k (b, x) := by
  have hsingle : ∀ j, ∏ l, b l ^ (Pi.single j 1 : I → ℤ) l = b j := by
    intro j
    rw [Finset.prod_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zpow_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases hj : j = k
    · subst hj
      have hm : ∏ l, b l ^ (max (-f.ε j l) 0 - (Pi.single j 1 : I → ℤ) l) =
          (∏ l, b l ^ (-f.ε j l).toNat) / b j := by
        rw [← hsingle j, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [zpow_sub₀ (hb l), ← Int.toNat_eq_max, zpow_natCast]
      have hp : ∏ l, b l ^ f.ε j l =
          (∏ l, b l ^ (f.ε j l).toNat) / ∏ l, b l ^ (-f.ε j l).toNat := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hb l), Int.toNat_sub_toNat_neg]
      have hne : ∏ l, b l ^ (-f.ε j l).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hb l)
      change mutationImageB f 1 (fun a => ∏ l, b l ^ a l) x j j =
        Function.update b j ((∏ l, b l ^ (-f.ε j l).toNat + x j * ∏ l, b l ^ (f.ε j l).toNat) /
          (b j * (1 + x j))) j
      rw [Function.update_self, IsQuantumDouble.mutationImageB_self, one_pow,
        mutationFactorB_one_left, hm, hp]
      by_cases hx : 1 + x j = 0
      · simp [hx]
      · have hbj := hb j
        field_simp
    · change mutationImageB f 1 (fun a => ∏ l, b l ^ a l) x k j = Function.update b k _ j
      rw [Function.update_of_ne hj, IsQuantumDouble.mutationImageB_of_ne f _ _ _ hj, hsingle]
  · change mutationImage f 1 x k j =
      if j = k then (x k)⁻¹ else x j * (1 + x k ^ (-(f.ε j k).sign)) ^ (-f.ε j k)
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, QuantumXVarietySanity.mutationImage_self]
    · rw [if_neg hj, QuantumXVarietySanity.mutationImage_of_ne f 1 x hj, one_pow,
        QuantumXVarietySanity.mutationFactor_one_left]

/-- In a division ring, for an element `q` that commutes with `b`, elements `x` and `b` with
`x * b = q ^ 2 * (b * x)` and an element `m ≠ 0` that commutes with `q`, `x` and `b`:
`(1 + q * (x * (p * m⁻¹))) * (1 + q * x)⁻¹ * (b⁻¹ * m) =
(m + q * x * p) * b⁻¹ * (1 + q⁻¹ * x)⁻¹`. -/
theorem factor_mul_eq_closed_form {q x b m p : D} (hqb : Commute q b)
    (hxb : x * b = q ^ 2 * (b * x)) (hmq : Commute m q) (hmx : Commute m x) (hmb : Commute m b)
    (hm : m ≠ 0) (hq : q ≠ 0) :
    (1 + q * (x * (p * m⁻¹))) * (1 + q * x)⁻¹ * (b⁻¹ * m) =
      (m + q * x * p) * b⁻¹ * (1 + q⁻¹ * x)⁻¹ := by
  have h1 : (1 + q⁻¹ * x) * b = b * (1 + q * x) := by
    have e : q⁻¹ * q ^ 2 = q := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    rw [add_mul, one_mul, mul_assoc, hxb, ← mul_assoc q⁻¹ (q ^ 2) (b * x), e, mul_add, mul_one,
      ← mul_assoc q b x, hqb.eq, mul_assoc b q x]
  have h2 : b⁻¹ * (1 + q⁻¹ * x)⁻¹ = (1 + q * x)⁻¹ * b⁻¹ := by
    rw [← mul_inv_rev, h1, mul_inv_rev]
  have hm1 : Commute m (1 + q * x) := (Commute.one_right m).add_right (hmq.mul_right hmx)
  have h3 : (1 + q * x)⁻¹ * (b⁻¹ * m) = m * ((1 + q * x)⁻¹ * b⁻¹) := by
    rw [← mul_assoc]
    exact (hm1.inv_right₀.mul_right hmb.inv_right₀).eq.symm
  have h4 : (1 + q * (x * (p * m⁻¹))) * m = m + q * x * p := by
    rw [add_mul, one_mul]
    simp only [mul_assoc, inv_mul_cancel₀ hm, mul_one]
  rw [mul_assoc, h3, ← mul_assoc, h4, mul_assoc (m + q * x * p), h2]

/-- The generator `X k` commutes with the monomials in the generators `B l` without `B k`. -/
theorem X_mul_monomialB_of_eq_zero (f : Feed I) (k : I) {a : I → ℤ} (ha : a k = 0) :
    IsQuantumDouble.X f k * monomialB f a = monomialB f a * IsQuantumDouble.X f k := by
  let : Fintype I := Fintype.ofFinite I
  classical
  have h0 : (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) (Sum.elim a 0) = 0 := by
    rw [Skein.QuantumTorus.form_swap (doubleFeed f).torusForm_self (Sum.elim a 0),
      form_single_inr, expX_apply]
    simp [ha]
  have h := (isTwisted_gen f).mul_comm' (Pi.single (Sum.inr k) 1) (Sum.elim a 0)
  rw [h0, Skein.QuantumTorus.form_swap (doubleFeed f).torusForm_self (Pi.single (Sum.inr k) 1),
    h0, neg_zero, sub_zero, zpow_zero, Units.val_one, one_smul] at h
  rw [X_eq_gen]
  exact h

/-- The image of `B' k` in the closed form of the source (its Lemma 3.2):
`(B⁻ k + q_k * X k * B⁺ k) * (B k)⁻¹ * (1 + q_k⁻¹ * X k)⁻¹`, where `B⁺ k` is the product of the
powers `B l ^ (ε k l)` over the `l` with `ε k l > 0`, `B⁻ k` is the product of the powers
`B l ^ (-ε k l)` over the `l` with `ε k l < 0`, and `q_k` is the power of `q ^ (1 / N)` of
exponent `N / d k`. -/
theorem mutationImageB_eq_closed_form [DecidableEq I] (f : Feed I) (k : I) :
    mutationImageB f (qRoot (doubleFeed f)) (monomialB f) (IsQuantumDouble.X f) k k =
      ((monomialB f fun l => max (-f.ε k l) 0) +
          qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k) * IsQuantumDouble.X f k *
            monomialB f fun l => max (f.ε k l) 0) * (B f k)⁻¹ *
        (1 + (qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k))⁻¹ *
          IsQuantumDouble.X f k)⁻¹ := by
  let : Fintype I := Fintype.ofFinite I
  have hc : ∀ y : (doubleFeed f).SkewField,
      Commute (qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k)) y := fun y =>
    (show Commute (qRoot (doubleFeed f)) y from
      QuantumTorusCatSanity.qRoot_central (doubleFeed f) y).pow_left _
  have hmon : monomialB f (f.ε k) = monomialB f (fun l => max (f.ε k l) 0) *
      (monomialB f fun l => max (-f.ε k l) 0)⁻¹ := by
    rw [← monomialB_neg, ← monomialB_add]
    congr 1
    funext l
    simp only [Pi.add_apply, Pi.neg_apply]
    rcases le_total 0 (f.ε k l) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), neg_zero, add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add, neg_neg]
  have hm0 : monomialB f (fun l => max (-f.ε k l) 0) ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (b := monomialB f (-fun l => max (-f.ε k l) 0)) ?_
    rw [← monomialB_add, add_neg_cancel, monomialB_zero]
  have hmx : Commute (monomialB f fun l => max (-f.ε k l) 0) (IsQuantumDouble.X f k) :=
    (X_mul_monomialB_of_eq_zero f k (by simp [IsQuantumDouble.ε_self])).symm
  have hmb : Commute (monomialB f fun l => max (-f.ε k l) 0) (B f k) := by
    change _ * _ = _ * _
    rw [← monomialB_single, ← monomialB_add, ← monomialB_add, add_comm]
  rw [mutationImageB_self f _ _ _ k (monomialB_add f) (monomialB_neg f), monomialB_single, hmon]
  exact factor_mul_eq_closed_form (hc _) (X_mul_B_self f k) (hc _).symm hmx hmb hm0
    (pow_ne_zero _ (QuantumTorusCatSanity.qRoot_ne_zero _))

end Formula


/-! ### The quantum mutation as an isomorphism of `QTor*` -/

section Mutation

open Feed.SkewField (star subtractionFree)

/-- The quantum mutation of the double is an isomorphism of `QTor*`, for every feed. For feeds
`f` and `f'` on the same index set with the same multipliers such that the matrix of `f'` is
the mutation of the matrix of `f` in the direction `k`, there is an isomorphism from the
quantum torus algebra of the double of `f'` to that of the double of `f` that fixes
`q ^ (1 / N)` and sends the generators `B' j` and `X' j` to the right-hand sides of the
formulas of the definition. It is the composite of the monomial isomorphism of the mutation and
of the conjugation by the ratio of the quantum dilogarithms of `X k` and `X̃ k`, the
isomorphism `Cluster.IsQuantumDouble.doubleMutation`. -/
theorem exists_iso_doubleMutation {I : Type} [Finite I] [DecidableEq I] (f f' : Feed I) (k : I)
    (hd : f'.d = f.d) (hε : f'.ε = matrixMutation id f.ε k) :
    ∃ μ : QuantumTorusCat.of (doubleFeed f') ≅ QuantumTorusCat.of (doubleFeed f),
      TorusHom.toRingHom μ.hom (qRoot (doubleFeed f')) = qRoot (doubleFeed f) ∧
      (∀ j, TorusHom.toRingHom μ.hom (B f' j) =
        mutationImageB f (qRoot (doubleFeed f)) (monomialB f) (IsQuantumDouble.X f) k j) ∧
      ∀ j, TorusHom.toRingHom μ.hom (IsQuantumDouble.X f' j) =
        mutationImage f (qRoot (doubleFeed f)) (IsQuantumDouble.X f) k j := by
  let : Fintype I := Fintype.ofFinite I
  let φ := doubleMutation f f' k hd hε
  exact ⟨⟨⟨(φ : (doubleFeed f').SkewField →+* (doubleFeed f).SkewField),
      star_doubleMutation f f' k hd hε, mapsTo_doubleMutation f f' k hd hε⟩,
    ⟨(φ.symm : (doubleFeed f).SkewField →+* (doubleFeed f').SkewField),
      star_doubleMutation_symm f f' k hd hε, mapsTo_doubleMutation_symm f f' k hd hε⟩,
    Subtype.ext (RingHom.ext fun x => φ.symm_apply_apply x),
    Subtype.ext (RingHom.ext fun x => φ.apply_symm_apply x)⟩,
    doubleMutation_qRoot f f' k hd hε, doubleMutation_B f f' k hd hε,
    doubleMutation_X f f' k hd hε⟩

open QuantumTorusCatSanity (a2 a2') in
/-- The quantum mutation of the double of the feed of type `A₂`, where
`X 0 * X 1 = q ^ 2 * (X 1 * X 0)`, in the direction `0`: an isomorphism of `QTor*` that sends
`B' 0` to `(1 + q * X 0 * B 1) * (1 + q * X 0)⁻¹ * (B 0)⁻¹`, as `X̃ 0 = X 0 * B 1` and
`B⁻ 0 = 1`, fixes `B 1`, and sends `X' 0` to `(X 0)⁻¹` and `X' 1` to `X 1 * (1 + q * X 0)`. -/
theorem exists_iso_doubleMutation_a2 :
    ∃ μ : QuantumTorusCat.of (doubleFeed a2') ≅ QuantumTorusCat.of (doubleFeed a2),
      TorusHom.toRingHom μ.hom (qRoot (doubleFeed a2')) = qRoot (doubleFeed a2) ∧
      TorusHom.toRingHom μ.hom (B a2' 0) =
        (1 + qRoot (doubleFeed a2) * (IsQuantumDouble.X a2 0 * B a2 1)) *
          (1 + qRoot (doubleFeed a2) * IsQuantumDouble.X a2 0)⁻¹ * (B a2 0)⁻¹ ∧
      TorusHom.toRingHom μ.hom (B a2' 1) = B a2 1 ∧
      TorusHom.toRingHom μ.hom (IsQuantumDouble.X a2' 0) = (IsQuantumDouble.X a2 0)⁻¹ ∧
      TorusHom.toRingHom μ.hom (IsQuantumDouble.X a2' 1) =
        IsQuantumDouble.X a2 1 * (1 + qRoot (doubleFeed a2) * IsQuantumDouble.X a2 0) := by
  have hε : a2'.ε = matrixMutation id a2.ε 0 := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [a2, a2', matrixMutation]
  have hd : ∀ l, a2.d l = 1 := fun l => by fin_cases l <;> rfl
  have hN : QuantumTorus.lcmD a2 / a2.d 0 = 1 :=
    QuantumXVarietySanity.lcmD_div_d_of_d_eq_one a2 hd 0
  have h0 : a2.ε 0 = ![0, 1] := by
    funext l
    fin_cases l <;> simp [a2]
  have h1 : (fun l => max (-a2.ε 0 l) 0) = (0 : Fin 2 → ℤ) := by
    funext l
    fin_cases l <;> simp [a2]
  obtain ⟨μ, hq, hB, hX⟩ := exists_iso_doubleMutation a2 a2' 0 rfl hε
  refine ⟨μ, hq, ?_, ?_, ?_, ?_⟩
  · rw [hB 0, mutationImageB_self a2 _ _ _ 0 (monomialB_add a2) (monomialB_neg a2), hN, pow_one,
      h1, h0, monomialB_fin_two, monomialB_zero, monomialB_single, zpow_zero, zpow_one, one_mul,
      mul_one]
  · rw [hB 1, mutationImageB_of_ne a2 _ _ _ (by decide : (1 : Fin 2) ≠ 0), monomialB_single]
  · rw [hX 0, QuantumXVarietySanity.mutationImage_self]
  · have h10 : a2.ε 1 0 = -1 := by simp [a2]
    rw [hX 1, QuantumXVarietySanity.mutationImage_of_ne a2 _ _ (by decide : (1 : Fin 2) ≠ 0), hN,
      pow_one, h10, QuantumXVarietySanity.mutationFactor_neg_one]

/-- The quantum mutations of the doubles of a feed `f` and of its mutation `f'` in the same
direction `k` are inverse to each other: a morphism `μ'` of `QTor*` from the algebra of the
double of `f` to that of the double of `f'` and a morphism `μ` back, both given on the
generators by the formulas of the definition, compose to the identity. -/
theorem mutation_comp_mutation {I : Type} [Finite I] [DecidableEq I] (f f' : Feed I) (k : I)
    (hd : f'.d = f.d) (hε : f'.ε = matrixMutation id f.ε k)
    (μ : QuantumTorusCat.of (doubleFeed f') ⟶ QuantumTorusCat.of (doubleFeed f))
    (μ' : QuantumTorusCat.of (doubleFeed f) ⟶ QuantumTorusCat.of (doubleFeed f'))
    (hq : TorusHom.toRingHom μ (qRoot (doubleFeed f')) = qRoot (doubleFeed f))
    (hB : ∀ j, TorusHom.toRingHom μ (B f' j) =
      mutationImageB f (qRoot (doubleFeed f)) (monomialB f) (IsQuantumDouble.X f) k j)
    (hX : ∀ j, TorusHom.toRingHom μ (IsQuantumDouble.X f' j) =
      mutationImage f (qRoot (doubleFeed f)) (IsQuantumDouble.X f) k j)
    (hq' : TorusHom.toRingHom μ' (qRoot (doubleFeed f)) = qRoot (doubleFeed f'))
    (hB' : ∀ j, TorusHom.toRingHom μ' (B f j) =
      mutationImageB f' (qRoot (doubleFeed f')) (monomialB f') (IsQuantumDouble.X f') k j)
    (hX' : ∀ j, TorusHom.toRingHom μ' (IsQuantumDouble.X f j) =
      mutationImage f' (qRoot (doubleFeed f')) (IsQuantumDouble.X f') k j) :
    μ' ≫ μ = 𝟙 _ := by
  let : Fintype I := Fintype.ofFinite I
  have hε' : f.ε = matrixMutation id f'.ε k := by
    rw [hε, matrixMutation_matrixMutation]
  let ν : QuantumTorusCat.of (doubleFeed f') ⟶ QuantumTorusCat.of (doubleFeed f) :=
    ⟨(doubleMutation f f' k hd hε : (doubleFeed f').SkewField →+* (doubleFeed f).SkewField),
      star_doubleMutation f f' k hd hε, mapsTo_doubleMutation f f' k hd hε⟩
  let ν' : QuantumTorusCat.of (doubleFeed f) ⟶ QuantumTorusCat.of (doubleFeed f') :=
    ⟨(doubleMutation f' f k hd.symm hε' : (doubleFeed f).SkewField →+* (doubleFeed f').SkewField),
      star_doubleMutation f' f k hd.symm hε', mapsTo_doubleMutation f' f k hd.symm hε'⟩
  have e : μ = ν := QuantumTorusCatSanity.hom_ext (fun j => by
    rcases j with j | j
    · exact (hB j).trans (doubleMutation_B f f' k hd hε j).symm
    · exact (hX j).trans (doubleMutation_X f f' k hd hε j).symm)
    (hq.trans (doubleMutation_qRoot f f' k hd hε).symm)
  have e' : μ' = ν' := QuantumTorusCatSanity.hom_ext (fun j => by
    rcases j with j | j
    · exact (hB' j).trans (doubleMutation_B f' f k hd.symm hε' j).symm
    · exact (hX' j).trans (doubleMutation_X f' f k hd.symm hε' j).symm)
    (hq'.trans (doubleMutation_qRoot f' f k hd.symm hε').symm)
  rw [e, e']
  exact Subtype.ext (RingHom.ext fun x =>
    doubleMutation_doubleMutation f f' k hd hε hd.symm hε' x)

end Mutation

/-! ### The homomorphisms of a functor and the uniqueness of the quantum double -/

section Functor

variable {i : IndexedFeed.{0}} {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
  {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}

/-- The homomorphism of skew fields of the identity of a class is the identity. -/
theorem torusMap_id (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c : SaturatedCoordinateGroupoid i) :
    IsQuantumDouble.torusMap F t hobj (𝟙 c) = RingHom.id _ := by
  have h : eqToHom (hobj c).symm ≫ F.map (𝟙 c) ≫ eqToHom (hobj c) = 𝟙 _ := by simp
  unfold IsQuantumDouble.torusMap
  rw [h]
  rfl

/-- The homomorphism of skew fields of a composite `w ≫ w'` is that of `w'` followed by that
of `w`: the functor is contravariant on skew fields. -/
theorem torusMap_comp (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    {c c' c'' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') (w' : c' ⟶ c'') :
    IsQuantumDouble.torusMap F t hobj (w ≫ w') =
      (IsQuantumDouble.torusMap F t hobj w).comp (IsQuantumDouble.torusMap F t hobj w') := by
  have h : eqToHom (hobj c).symm ≫ F.map (w ≫ w') ≫ eqToHom (hobj c'') =
      (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')) ≫
        (eqToHom (hobj c').symm ≫ F.map w' ≫ eqToHom (hobj c'')) := by simp
  unfold IsQuantumDouble.torusMap
  rw [h]
  rfl

/-- The homomorphisms of skew fields of a functor to `QPos*` commute with the involutions of
the algebras of the doubles, so that the quantum mutations of a quantum double do. -/
theorem star_torusMap (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c') (x : (doubleFeed (t c')).SkewField) :
    Feed.SkewField.star (doubleFeed (t c)) (IsQuantumDouble.torusMap F t hobj w x) =
      MulOpposite.op (IsQuantumDouble.torusMap F t hobj w
        (Feed.SkewField.star (doubleFeed (t c')) x).unop) :=
  (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')).unop.2.1 x

/-- The quantum double of a feed is unique: two functors that satisfy the definition are
equal. The rules fix the functor on the morphisms given by feed isomorphisms and by mutations,
and every morphism of the saturated coordinate groupoid is a composite of these. -/
theorem eq_of_isQuantumDouble {F G : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
    (hF : IsQuantumDouble i F) (hG : IsQuantumDouble i G) : F = G := by
  obtain ⟨t, ht, hobj, hiso, hmut⟩ := hF
  obtain ⟨t', ht', hobj', hiso', hmut'⟩ := hG
  obtain rfl : t = t' := funext fun c =>
    QuantumXVarietySanity.toRationalFeed_injective ((ht c).trans (ht' c).symm)
  have key : ∀ {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c'),
      eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c') =
        eqToHom (hobj' c).symm ≫ G.map w ≫ eqToHom (hobj' c') := by
    intro c c' w
    induction w using QuantumXVarietySanity.hom_induction with
    | @comp c c' c'' w w' hw hw' =>
      have h1 : eqToHom (hobj c).symm ≫ F.map (w ≫ w') ≫ eqToHom (hobj c'') =
          (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')) ≫
            (eqToHom (hobj c').symm ≫ F.map w' ≫ eqToHom (hobj c'')) := by simp
      have h2 : eqToHom (hobj' c).symm ≫ G.map (w ≫ w') ≫ eqToHom (hobj' c'') =
          (eqToHom (hobj' c).symm ≫ G.map w ≫ eqToHom (hobj' c')) ≫
            (eqToHom (hobj' c').symm ≫ G.map w' ≫ eqToHom (hobj' c'')) := by simp
      rw [h1, h2, hw, hw']
    | iso c c' σ h =>
      apply Quiver.Hom.unop_inj
      refine QuantumTorusCatSanity.hom_ext (fun l => ?_) ?_
      · rcases l with l | l
        · obtain ⟨j, rfl⟩ := σ.surjective l
          exact ((hiso c c' σ h).2 j).1.trans ((hiso' c c' σ h).2 j).1.symm
        · obtain ⟨j, rfl⟩ := σ.surjective l
          exact ((hiso c c' σ h).2 j).2.trans ((hiso' c c' σ h).2 j).2.symm
      · exact (hiso c c' σ h).1.trans (hiso' c c' σ h).1.symm
    | mutation c c' k μ h =>
      apply Quiver.Hom.unop_inj
      refine QuantumTorusCatSanity.hom_ext (fun l => ?_) ?_
      · rcases l with l | l
        · obtain ⟨j, rfl⟩ := μ.surjective l
          exact ((hmut c c' k μ h).2 j).1.trans ((hmut' c c' k μ h).2 j).1.symm
        · obtain ⟨j, rfl⟩ := μ.surjective l
          exact ((hmut c c' k μ h).2 j).2.trans ((hmut' c c' k μ h).2 j).2.symm
      · exact (hmut c c' k μ h).1.trans (hmut' c c' k μ h).1.symm
  refine CategoryTheory.Functor.ext (fun c => (hobj c).trans (hobj' c).symm) fun c c' w => ?_
  have h1 : F.map w = eqToHom (hobj c) ≫
      (eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c')) ≫ eqToHom (hobj c').symm := by
    simp
  rw [h1, key w]
  simp

end Functor

/-! ### The values of the quantum double -/

section Values

variable {i : IndexedFeed.{0}} {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
  {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}

/-- The family of feeds with integer multipliers in the definition is the family of the
representatives, so the rules hold for every such family `t` with `F.obj c` the quantum torus
algebra of the double of `t c`. A feed isomorphism `σ` goes to the relabelling: its
homomorphism fixes `q ^ (1 / N)` and sends `B' (σ j)` to `B j` and `X' (σ j)` to `X j`. -/
theorem torusMap_isoHom (hF : IsQuantumDouble i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid i) (σ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsIsomorphism (representative c').2 σ) :
    IsQuantumDouble.torusMap F t hobj (isoHom c c' σ h) (qRoot (doubleFeed (t c'))) =
        qRoot (doubleFeed (t c)) ∧
      ∀ j, IsQuantumDouble.torusMap F t hobj (isoHom c c' σ h) (B (t c') (σ j)) = B (t c) j ∧
        IsQuantumDouble.torusMap F t hobj (isoHom c c' σ h) (IsQuantumDouble.X (t c') (σ j)) =
          IsQuantumDouble.X (t c) j := by
  obtain ⟨t', ht', hobj', hiso, -⟩ := hF
  obtain rfl : t' = t := funext fun c =>
    QuantumXVarietySanity.toRationalFeed_injective ((ht' c).trans (ht c).symm)
  exact hiso c c' σ h

/-- A mutation `μ` in a direction `k` goes to the quantum mutation of the double: its
homomorphism fixes `q ^ (1 / N)` and sends `B' (μ j)` and `X' (μ j)` to the values of the
formulas. -/
theorem torusMap_mutationHom (hF : IsQuantumDouble i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (qRoot (doubleFeed (t c'))) =
        qRoot (doubleFeed (t c)) ∧
      ∀ j, IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (B (t c') (μ j)) =
          mutationImageB (t c) (qRoot (doubleFeed (t c))) (monomialB (t c))
            (IsQuantumDouble.X (t c)) k j ∧
        IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h)
            (IsQuantumDouble.X (t c') (μ j)) =
          mutationImage (t c) (qRoot (doubleFeed (t c))) (IsQuantumDouble.X (t c)) k j := by
  obtain ⟨t', ht', hobj', -, hmut⟩ := hF
  obtain rfl : t' = t := funext fun c =>
    QuantumXVarietySanity.toRationalFeed_injective ((ht' c).trans (ht c).symm)
  exact hmut c c' k μ h

/-- The quantum mutation in a direction `k` sends `B' (μ j)` to `B j` for `j ≠ k`. -/
theorem torusMap_mutationHom_B_of_ne (hF : IsQuantumDouble i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ)
    {j : (representative c).1} (hj : j ≠ k) :
    IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (B (t c') (μ j)) = B (t c) j := by
  classical
  rw [((torusMap_mutationHom hF ht hobj c c' k μ h).2 j).1, mutationImageB_of_ne _ _ _ _ hj,
    monomialB_single]

/-- The quantum mutation in a direction `k` sends `B' (μ k)` to
`(1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹ * ((B k)⁻¹ * B⁻ k)`, where `X̃ k` is the product of `X k`
and of the monomial `∏ l, B l ^ ε k l`, `B⁻ k` is the monomial `∏ l, B l ^ max (-ε k l) 0` and
`q_k` is the power of `q ^ (1 / N)` of exponent `N / d k`. -/
theorem torusMap_mutationHom_B_self (hF : IsQuantumDouble i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (B (t c') (μ k)) =
      (1 + qRoot (doubleFeed (t c)) ^ (QuantumTorus.lcmD (t c) / (t c).d k) *
            (IsQuantumDouble.X (t c) k * monomialB (t c) ((t c).ε k))) *
          (1 + qRoot (doubleFeed (t c)) ^ (QuantumTorus.lcmD (t c) / (t c).d k) *
            IsQuantumDouble.X (t c) k)⁻¹ *
        ((B (t c) k)⁻¹ * monomialB (t c) fun l => max (-(t c).ε k l) 0) := by
  classical
  rw [((torusMap_mutationHom hF ht hobj c c' k μ h).2 k).1,
    mutationImageB_self _ _ _ _ k (monomialB_add (t c)) (monomialB_neg (t c)), monomialB_single]

/-- The quantum mutation in a direction `k` sends `X' (μ k)` to `(X k)⁻¹`. -/
theorem torusMap_mutationHom_X_self (hF : IsQuantumDouble i F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h)
        (IsQuantumDouble.X (t c') (μ k)) = (IsQuantumDouble.X (t c) k)⁻¹ := by
  rw [((torusMap_mutationHom hF ht hobj c c' k μ h).2 k).2,
    QuantumXVarietySanity.mutationImage_self]

/-- The square of a quantum mutation is the identity: the quantum mutation in a direction `k`
composed with that of the mutated feed in the same direction is the identity of the skew
field. -/
theorem torusMap_mutationHom_comp_mutationHom
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid i)
    (k : (representative c).1) (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ)
    (h' : (representative c').2.IsMutation (representative c).2 (μ k) μ.symm) :
    (IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h)).comp
      (IsQuantumDouble.torusMap F t hobj (mutationHom c' c (μ k) μ.symm h')) = RingHom.id _ := by
  rw [← torusMap_comp, QuantumXVarietySanity.mutationHom_comp_mutationHom, torusMap_id]

/-- The multipliers of a feed with a quantum double are positive integers. -/
theorem exists_nat_of_isQuantumDouble (hF : IsQuantumDouble i F) (a : i.1) :
    ∃ n : ℕ, i.2.d a = n := by
  obtain ⟨t, ht, -⟩ := hF
  obtain ⟨σ, hσ⟩ := representative_mk (isEquivalent_refl i)
  refine ⟨(t (base i)).d (σ.symm a), ?_⟩
  have h1 : (representative (base i)).2.d (σ.symm a) = ((t (base i)).d (σ.symm a) : ℚ) :=
    (congrArg (fun f => f.d (σ.symm a)) (ht (base i))).symm
  have h2 : i.2.d (σ (σ.symm a)) = (representative (base i)).2.d (σ.symm a) :=
    hσ.2 (σ.symm a)
  rw [σ.apply_symm_apply] at h2
  exact h2.trans h1

/-- A feed with a multiplier that is not an integer has no quantum double: the feed on one
point with the multiplier `1 / 2`. -/
theorem not_isQuantumDouble_halfPointFeed
    (F : SaturatedCoordinateGroupoid QuantumXVarietySanity.halfPointFeed ⥤ QuantumTorusCatᵒᵖ) :
    ¬IsQuantumDouble QuantumXVarietySanity.halfPointFeed F := by
  intro hF
  obtain ⟨n, hn⟩ := exists_nat_of_isQuantumDouble hF PUnit.unit
  have h : (1 / 2 : ℚ) = n := hn
  have h2 : ((2 * n : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
    push_cast
    linarith
  have h3 : 2 * n = 1 := Nat.cast_injective h2
  omega

end Values

/-! ### The quantum double of a one-point feed -/

section PointFeed

open SaturatedTests (pointFeed)
open QuantumXVarietySanity (pointTorusFeed pointFunctor exists_equiv_punit
  subsingleton_representative toRationalFeed_pointTorusFeed op_hom_ext pointFunctor_map_isoHom
  pointFunctor_map_mutationHom)

/-- For a feed with the zero matrix, `X̃ k = X k` and `B⁻ k = 1`, and the image of `B' k` under
the quantum mutation in the direction `k` is `(B k)⁻¹`: the quantum mutation is the monomial
map. -/
theorem mutationImageB_of_ε_eq_zero {I : Type} [Finite I] (f : Feed I) (h0 : f.ε = 0) (k : I) :
    mutationImageB f (qRoot (doubleFeed f)) (monomialB f) (IsQuantumDouble.X f) k k =
      (B f k)⁻¹ := by
  classical
  have h1 : f.ε k = 0 := by
    rw [h0]
    rfl
  have h2 : (fun l => max (-f.ε k l) 0) = (0 : I → ℤ) := by
    funext l
    rw [h0]
    simp
  have h3 : 1 + qRoot (doubleFeed f) ^ (QuantumTorus.lcmD f / f.d k) * IsQuantumDouble.X f k ≠
      0 := by
    rw [← zpow_natCast]
    exact QuantumXVarietySanity.one_add_qRoot_zpow_mul_X_ne_zero (doubleFeed f) (Sum.inr k) _
  rw [mutationImageB_self f _ _ _ k (monomialB_add f) (monomialB_neg f), h2, h1, monomialB_zero,
    mul_one, mul_one, mul_inv_cancel₀ h3, one_mul, monomialB_single]

/-- In the skew field of the double of a feed the generator `X k` is not its own inverse. -/
theorem X_ne_inv {I : Type} [Finite I] (f : Feed I) (k : I) :
    IsQuantumDouble.X f k ≠ (IsQuantumDouble.X f k)⁻¹ := by
  let : Fintype I := Fintype.ofFinite I
  classical
  intro h
  rw [X_eq_gen, ← (isTwisted_gen f).map_neg (doubleFeed f).torusForm_self] at h
  have h1 := congrFun (gen_injective f h) (Sum.inr k)
  simp at h1

variable (n : ℕ)

/-- The relabelling between the skew fields of the doubles of two classes: it sends the
generators to the generators. -/
theorem exists_pointHom (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    ∃ φ : QuantumTorusCat.of (doubleFeed (pointTorusFeed n c')) ⟶
        QuantumTorusCat.of (doubleFeed (pointTorusFeed n c)),
      TorusHom.toRingHom φ (qRoot (doubleFeed (pointTorusFeed n c'))) =
          qRoot (doubleFeed (pointTorusFeed n c)) ∧
        ∀ a b, TorusHom.toRingHom φ (B (pointTorusFeed n c') b) = B (pointTorusFeed n c) a ∧
          TorusHom.toRingHom φ (IsQuantumDouble.X (pointTorusFeed n c') b) =
            IsQuantumDouble.X (pointTorusFeed n c) a := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  obtain ⟨σ', -⟩ := exists_equiv_punit n c'
  have := subsingleton_representative n c'
  obtain ⟨φ, hq, hB, hX⟩ := IsQuantumDouble.exists_hom_relabel (pointTorusFeed n c)
    (pointTorusFeed n c') (σ.trans σ'.symm) (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨φ, hq, fun a b => by
    rw [Subsingleton.elim b ((σ.trans σ'.symm) a)]
    exact ⟨hB a, hX a⟩⟩

/-- The inversion of the skew field of the double of a class: it sends the generators to
their inverses. -/
theorem exists_pointInv (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    ∃ ψ : QuantumTorusCat.of (doubleFeed (pointTorusFeed n c)) ⟶
        QuantumTorusCat.of (doubleFeed (pointTorusFeed n c)),
      TorusHom.toRingHom ψ (qRoot (doubleFeed (pointTorusFeed n c))) =
          qRoot (doubleFeed (pointTorusFeed n c)) ∧
        ∀ a, TorusHom.toRingHom ψ (B (pointTorusFeed n c) a) = (B (pointTorusFeed n c) a)⁻¹ ∧
          TorusHom.toRingHom ψ (IsQuantumDouble.X (pointTorusFeed n c) a) =
            (IsQuantumDouble.X (pointTorusFeed n c) a)⁻¹ := by
  obtain ⟨ψ, hq, hψ⟩ := QuantumTorusCat.exists_hom_relabel_zpow
    (doubleFeed (pointTorusFeed n c)) (doubleFeed (pointTorusFeed n c)) (Equiv.refl _)
    (fun _ => -1) (fun a b => by simp)
  refine ⟨ψ, hq, fun a => ⟨?_, ?_⟩⟩
  · have h := hψ (Sum.inl a)
    rw [Units.val_neg, Units.val_one, zpow_neg_one] at h
    exact h
  · have h := hψ (Sum.inr a)
    rw [Units.val_neg, Units.val_one, zpow_neg_one] at h
    exact h

/-- The relabelling of the skew fields of the doubles of two classes of feeds equivalent to a
one-point feed, as a morphism of `QPos*`. -/
noncomputable def pointRelabel (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    op (QuantumTorusCat.of (doubleFeed (pointTorusFeed n c))) ⟶
      op (QuantumTorusCat.of (doubleFeed (pointTorusFeed n c'))) :=
  (Classical.choose (exists_pointHom n c c')).op

/-- The relabelling fixes `q ^ (1 / N)`. -/
theorem pointRelabel_qRoot (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    TorusHom.toRingHom (pointRelabel n c c').unop (qRoot (doubleFeed (pointTorusFeed n c'))) =
      qRoot (doubleFeed (pointTorusFeed n c)) :=
  (Classical.choose_spec (exists_pointHom n c c')).1

/-- The relabelling sends the generator `B` to the generator `B`. -/
theorem pointRelabel_B (c c' : SaturatedCoordinateGroupoid (pointFeed n))
    (a : (representative c).1) (b : (representative c').1) :
    TorusHom.toRingHom (pointRelabel n c c').unop (B (pointTorusFeed n c') b) =
      B (pointTorusFeed n c) a :=
  ((Classical.choose_spec (exists_pointHom n c c')).2 a b).1

/-- The relabelling sends the generator `X` to the generator `X`. -/
theorem pointRelabel_X (c c' : SaturatedCoordinateGroupoid (pointFeed n))
    (a : (representative c).1) (b : (representative c').1) :
    TorusHom.toRingHom (pointRelabel n c c').unop (IsQuantumDouble.X (pointTorusFeed n c') b) =
      IsQuantumDouble.X (pointTorusFeed n c) a :=
  ((Classical.choose_spec (exists_pointHom n c c')).2 a b).2

/-- The inversion of the skew field of the double of a class of feeds equivalent to a
one-point feed, as a morphism of `QPos*`. -/
noncomputable def pointInv (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    op (QuantumTorusCat.of (doubleFeed (pointTorusFeed n c))) ⟶
      op (QuantumTorusCat.of (doubleFeed (pointTorusFeed n c))) :=
  (Classical.choose (exists_pointInv n c)).op

/-- The inversion fixes `q ^ (1 / N)`. -/
theorem pointInv_qRoot (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    TorusHom.toRingHom (pointInv n c).unop (qRoot (doubleFeed (pointTorusFeed n c))) =
      qRoot (doubleFeed (pointTorusFeed n c)) :=
  (Classical.choose_spec (exists_pointInv n c)).1

/-- The inversion sends the generator `B` to its inverse. -/
theorem pointInv_B (c : SaturatedCoordinateGroupoid (pointFeed n)) (a : (representative c).1) :
    TorusHom.toRingHom (pointInv n c).unop (B (pointTorusFeed n c) a) =
      (B (pointTorusFeed n c) a)⁻¹ :=
  ((Classical.choose_spec (exists_pointInv n c)).2 a).1

/-- The inversion sends the generator `X` to its inverse. -/
theorem pointInv_X (c : SaturatedCoordinateGroupoid (pointFeed n)) (a : (representative c).1) :
    TorusHom.toRingHom (pointInv n c).unop (IsQuantumDouble.X (pointTorusFeed n c) a) =
      (IsQuantumDouble.X (pointTorusFeed n c) a)⁻¹ :=
  ((Classical.choose_spec (exists_pointInv n c)).2 a).2

/-- Two morphisms of `QPos*` into the algebra of the double of a feed are equal if the
homomorphisms of skew fields under them agree on the generators `B k` and `X k` and on
`q ^ (1 / N)`. -/
theorem double_hom_ext {A : QuantumTorusCat} {I : Type} [Finite I] {f : Feed I}
    {φ ψ : op A ⟶ op (QuantumTorusCat.of (doubleFeed f))}
    (hB : ∀ k, TorusHom.toRingHom φ.unop (B f k) = TorusHom.toRingHom ψ.unop (B f k))
    (hX : ∀ k, TorusHom.toRingHom φ.unop (IsQuantumDouble.X f k) =
      TorusHom.toRingHom ψ.unop (IsQuantumDouble.X f k))
    (hq : TorusHom.toRingHom φ.unop (qRoot (doubleFeed f)) =
      TorusHom.toRingHom ψ.unop (qRoot (doubleFeed f))) : φ = ψ :=
  op_hom_ext (fun k => by
    rcases k with k | k
    · exact hB k
    · exact hX k) hq

/-- The relabelling of a class with itself is the identity. -/
theorem pointRelabel_self (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointRelabel n c c = 𝟙 _ :=
  double_hom_ext (fun k => pointRelabel_B n c c k k) (fun k => pointRelabel_X n c c k k)
    (pointRelabel_qRoot n c c)

/-- The relabellings compose. -/
theorem pointRelabel_comp (c c' c'' : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointRelabel n c c' ≫ pointRelabel n c' c'' = pointRelabel n c c'' := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  obtain ⟨σ', -⟩ := exists_equiv_punit n c'
  refine double_hom_ext (fun k => ?_) (fun k => ?_) ?_
  · change TorusHom.toRingHom (pointRelabel n c c').unop
      (TorusHom.toRingHom (pointRelabel n c' c'').unop (B (pointTorusFeed n c'') k)) = _
    rw [pointRelabel_B n c' c'' (σ'.symm PUnit.unit) k,
      pointRelabel_B n c c' (σ.symm PUnit.unit) (σ'.symm PUnit.unit),
      pointRelabel_B n c c'' (σ.symm PUnit.unit) k]
  · change TorusHom.toRingHom (pointRelabel n c c').unop
      (TorusHom.toRingHom (pointRelabel n c' c'').unop
        (IsQuantumDouble.X (pointTorusFeed n c'') k)) = _
    rw [pointRelabel_X n c' c'' (σ'.symm PUnit.unit) k,
      pointRelabel_X n c c' (σ.symm PUnit.unit) (σ'.symm PUnit.unit),
      pointRelabel_X n c c'' (σ.symm PUnit.unit) k]
  · change TorusHom.toRingHom (pointRelabel n c c').unop
      (TorusHom.toRingHom (pointRelabel n c' c'').unop
        (qRoot (doubleFeed (pointTorusFeed n c'')))) = _
    rw [pointRelabel_qRoot, pointRelabel_qRoot, pointRelabel_qRoot]

/-- The inversion is an involution. -/
theorem pointInv_comp_self (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointInv n c ≫ pointInv n c = 𝟙 _ := by
  refine double_hom_ext (fun k => ?_) (fun k => ?_) ?_
  · change TorusHom.toRingHom (pointInv n c).unop
      (TorusHom.toRingHom (pointInv n c).unop (B (pointTorusFeed n c) k)) =
        B (pointTorusFeed n c) k
    rw [pointInv_B, map_inv₀, pointInv_B, inv_inv]
  · change TorusHom.toRingHom (pointInv n c).unop
      (TorusHom.toRingHom (pointInv n c).unop (IsQuantumDouble.X (pointTorusFeed n c) k)) =
        IsQuantumDouble.X (pointTorusFeed n c) k
    rw [pointInv_X, map_inv₀, pointInv_X, inv_inv]
  · change TorusHom.toRingHom (pointInv n c).unop
      (TorusHom.toRingHom (pointInv n c).unop (qRoot (doubleFeed (pointTorusFeed n c)))) =
        qRoot (doubleFeed (pointTorusFeed n c))
    rw [pointInv_qRoot, pointInv_qRoot]

/-- The inversions commute with the relabellings. -/
theorem pointInv_comp_pointRelabel (c c' : SaturatedCoordinateGroupoid (pointFeed n)) :
    pointInv n c ≫ pointRelabel n c c' = pointRelabel n c c' ≫ pointInv n c' := by
  obtain ⟨σ, -⟩ := exists_equiv_punit n c
  refine double_hom_ext (fun k => ?_) (fun k => ?_) ?_
  · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop (B (pointTorusFeed n c') k)) =
      TorusHom.toRingHom (pointRelabel n c c').unop
        (TorusHom.toRingHom (pointInv n c').unop (B (pointTorusFeed n c') k))
    rw [pointRelabel_B n c c' (σ.symm PUnit.unit) k, pointInv_B n c, pointInv_B n c',
      map_inv₀ (TorusHom.toRingHom (pointRelabel n c c').unop),
      pointRelabel_B n c c' (σ.symm PUnit.unit) k]
  · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop
          (IsQuantumDouble.X (pointTorusFeed n c') k)) =
      TorusHom.toRingHom (pointRelabel n c c').unop
        (TorusHom.toRingHom (pointInv n c').unop (IsQuantumDouble.X (pointTorusFeed n c') k))
    rw [pointRelabel_X n c c' (σ.symm PUnit.unit) k, pointInv_X n c, pointInv_X n c',
      map_inv₀ (TorusHom.toRingHom (pointRelabel n c c').unop),
      pointRelabel_X n c c' (σ.symm PUnit.unit) k]
  · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop
          (qRoot (doubleFeed (pointTorusFeed n c')))) =
      TorusHom.toRingHom (pointRelabel n c c').unop
        (TorusHom.toRingHom (pointInv n c').unop (qRoot (doubleFeed (pointTorusFeed n c'))))
    rw [pointRelabel_qRoot, pointInv_qRoot, pointInv_qRoot, pointRelabel_qRoot]

/-- The quantum double of the one-point feed with multiplier `n + 1`: a class goes to the
quantum torus algebra in the generators `B` and `X` of the double of its representative, a
feed isomorphism to the relabelling and a mutation to the inversion `B ↦ B⁻¹`, `X ↦ X⁻¹`. -/
noncomputable def pointDouble :
    SaturatedCoordinateGroupoid (pointFeed n) ⥤ QuantumTorusCatᵒᵖ :=
  pointFunctor n (fun c => op (QuantumTorusCat.of (doubleFeed (pointTorusFeed n c))))
    (pointRelabel n) (pointInv n) (pointRelabel_self n) (pointRelabel_comp n)
    (pointInv_comp_self n) (pointInv_comp_pointRelabel n)

/-- The homomorphism of skew fields that a functor attaches to a morphism, from the image of
the morphism. -/
theorem torusMap_eq_of_eq {i : IndexedFeed.{0}}
    {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
    {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c')
    {m : (op (QuantumTorusCat.of (doubleFeed (t c))) : QuantumTorusCatᵒᵖ) ⟶
      op (QuantumTorusCat.of (doubleFeed (t c')))}
    (e : eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c') = m) :
    IsQuantumDouble.torusMap F t hobj w = TorusHom.toRingHom m.unop := by
  subst e
  rfl

/-- The one-point feeds have a quantum double: the functor `pointDouble`. -/
theorem isQuantumDouble_pointDouble : IsQuantumDouble (pointFeed n) (pointDouble n) := by
  refine ⟨pointTorusFeed n, toRationalFeed_pointTorusFeed n, fun c => rfl,
    fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · have e : IsQuantumDouble.torusMap (pointDouble n) (pointTorusFeed n) (fun c => rfl)
        (isoHom c c' σ h) = TorusHom.toRingHom (pointRelabel n c c').unop :=
      torusMap_eq_of_eq _ _ ((Category.id_comp _).trans ((Category.comp_id _).trans
        (pointFunctor_map_isoHom n _ _ _ _ _ _ _ c c' σ h)))
    exact ⟨(DFunLike.congr_fun e _).trans (pointRelabel_qRoot n c c'),
      fun j => ⟨(DFunLike.congr_fun e _).trans (pointRelabel_B n c c' j (σ j)),
        (DFunLike.congr_fun e _).trans (pointRelabel_X n c c' j (σ j))⟩⟩
  · have e : IsQuantumDouble.torusMap (pointDouble n) (pointTorusFeed n) (fun c => rfl)
        (mutationHom c c' k μ h) =
        TorusHom.toRingHom (pointInv n c ≫ pointRelabel n c c').unop :=
      torusMap_eq_of_eq _ _ ((Category.id_comp _).trans ((Category.comp_id _).trans
        (pointFunctor_map_mutationHom n _ _ _ _ _ _ _ c c' k μ h)))
    have := subsingleton_representative n c
    refine ⟨(DFunLike.congr_fun e _).trans ?_, fun j => ⟨(DFunLike.congr_fun e _).trans ?_,
      (DFunLike.congr_fun e _).trans ?_⟩⟩
    · change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop
          (qRoot (doubleFeed (pointTorusFeed n c')))) = _
      rw [pointRelabel_qRoot, pointInv_qRoot]
    · rw [Subsingleton.elim j k, mutationImageB_of_ε_eq_zero _ rfl]
      change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop (B (pointTorusFeed n c') (μ k))) = _
      rw [pointRelabel_B n c c' k (μ k), pointInv_B]
    · rw [Subsingleton.elim j k, QuantumXVarietySanity.mutationImage_self]
      change TorusHom.toRingHom (pointInv n c).unop
        (TorusHom.toRingHom (pointRelabel n c c').unop
          (IsQuantumDouble.X (pointTorusFeed n c') (μ k))) = _
      rw [pointRelabel_X n c c' k (μ k), pointInv_X]

/-- A one-point feed has a quantum double, and exactly one. -/
theorem existsUnique_isQuantumDouble_pointFeed :
    ∃! F : SaturatedCoordinateGroupoid (pointFeed n) ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumDouble (pointFeed n) F :=
  ⟨pointDouble n, isQuantumDouble_pointDouble n,
    fun _ hG => eq_of_isQuantumDouble hG (isQuantumDouble_pointDouble n)⟩

/-- The functor on the saturated coordinate groupoid of a one-point feed that sends every
class to the quantum torus algebra of the double of its representative and every morphism, the
mutations too, to the relabelling. -/
noncomputable def pointRelabelFunctor :
    SaturatedCoordinateGroupoid (pointFeed n) ⥤ QuantumTorusCatᵒᵖ :=
  pointFunctor n (fun c => op (QuantumTorusCat.of (doubleFeed (pointTorusFeed n c))))
    (pointRelabel n) (fun _ => 𝟙 _) (pointRelabel_self n) (pointRelabel_comp n)
    (fun _ => Category.id_comp _)
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The functor that sends the mutations to relabellings is not the quantum double: a mutation
must invert the generator `X k`, which is not its own inverse. -/
theorem not_isQuantumDouble_pointRelabelFunctor :
    ¬IsQuantumDouble (pointFeed n) (pointRelabelFunctor n) := by
  intro hF
  obtain ⟨k, μ, hμ⟩ :=
    QuantumXVarietySanity.exists_isMutation_representative n (base (pointFeed n))
  have h1 := torusMap_mutationHom_X_self hF (toRationalFeed_pointTorusFeed n) (fun c => rfl)
    (base (pointFeed n)) (base (pointFeed n)) k μ hμ
  have e : IsQuantumDouble.torusMap (pointRelabelFunctor n) (pointTorusFeed n) (fun c => rfl)
      (mutationHom (base (pointFeed n)) (base (pointFeed n)) k μ hμ) =
      TorusHom.toRingHom
        (𝟙 _ ≫ pointRelabel n (base (pointFeed n)) (base (pointFeed n))).unop :=
    torusMap_eq_of_eq _ _ ((Category.id_comp _).trans ((Category.comp_id _).trans
      (pointFunctor_map_mutationHom n _ _ _ _ _ _ _ _ _ k μ hμ)))
  rw [Category.id_comp] at e
  exact X_ne_inv (pointTorusFeed n (base (pointFeed n))) k
    (((pointRelabel_X n _ _ k (μ k)).symm.trans (DFunLike.congr_fun e _).symm).trans h1)

/-- A feed on one index whose multiplier is a positive integer has a quantum double. -/
theorem exists_isQuantumDouble_punit (f : RationalFeed PUnit.{1}) (n : ℕ)
    (hd : f.d PUnit.unit = n + 1) :
    ∃ F : SaturatedCoordinateGroupoid ⟨FintypeCat.of PUnit, f⟩ ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumDouble ⟨FintypeCat.of PUnit, f⟩ F := by
  obtain rfl : f = (pointFeed n).2 :=
    RationalFeed.ext (Matrix.ext fun a _ => SaturatedTests.ε_self f a) (funext fun _ => hd)
  exact ⟨pointDouble n, isQuantumDouble_pointDouble n⟩

end PointFeed

/-! ### The quantum double of the feed on the empty index set -/

section EmptyFeed

/-- The feed on the empty index set. -/
def emptyFeed : IndexedFeed.{0} :=
  ⟨FintypeCat.of PEmpty,
    { ε := 0
      d := fun k => k.elim
      d_pos := fun k => k.elim
      skew := fun k => k.elim }⟩

/-- The representative of a class of feeds equivalent to the feed on the empty index set has
no index. -/
theorem isEmpty_representative (c : SaturatedCoordinateGroupoid emptyFeed) :
    IsEmpty (representative c).1 := by
  have h := range_d_eq_of_isEquivalent (isEquivalent_representative c)
  have h0 : Set.range emptyFeed.2.d = ∅ := Set.range_eq_empty_iff.2 ⟨fun k => k.elim⟩
  exact Set.range_eq_empty_iff.1 (h.trans h0)

/-- The feed with integer multipliers of the representative of a class of feeds equivalent to
the feed on the empty index set. -/
def emptyTorusFeed (c : SaturatedCoordinateGroupoid emptyFeed) : Feed (representative c).1 where
  ε := 0
  d _ := 1
  d_pos _ := one_pos
  skew _ _ := by simp

/-- The relabelling between the algebras of the doubles of two classes, which have no
generators `B` and `X`: it fixes `q ^ (1 / N)`. -/
theorem exists_emptyHom (c c' : SaturatedCoordinateGroupoid emptyFeed) :
    ∃ φ : QuantumTorusCat.of (doubleFeed (emptyTorusFeed c')) ⟶
        QuantumTorusCat.of (doubleFeed (emptyTorusFeed c)),
      TorusHom.toRingHom φ (qRoot (doubleFeed (emptyTorusFeed c'))) =
        qRoot (doubleFeed (emptyTorusFeed c)) := by
  have := isEmpty_representative c
  have := isEmpty_representative c'
  obtain ⟨φ, hq, -⟩ := IsQuantumDouble.exists_hom_relabel (emptyTorusFeed c)
    (emptyTorusFeed c') (Equiv.equivOfIsEmpty _ _) (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨φ, hq⟩

/-- The relabelling between the algebras of the doubles of two classes of feeds equivalent to
the feed on the empty index set, as a morphism of `QPos*`. -/
noncomputable def emptyRelabel (c c' : SaturatedCoordinateGroupoid emptyFeed) :
    op (QuantumTorusCat.of (doubleFeed (emptyTorusFeed c))) ⟶
      op (QuantumTorusCat.of (doubleFeed (emptyTorusFeed c'))) :=
  (Classical.choose (exists_emptyHom c c')).op

/-- The relabelling fixes `q ^ (1 / N)`. -/
theorem emptyRelabel_qRoot (c c' : SaturatedCoordinateGroupoid emptyFeed) :
    TorusHom.toRingHom (emptyRelabel c c').unop (qRoot (doubleFeed (emptyTorusFeed c'))) =
      qRoot (doubleFeed (emptyTorusFeed c)) :=
  Classical.choose_spec (exists_emptyHom c c')

/-- The quantum double of the feed on the empty index set: every class goes to the quantum
torus algebra without generators `B` and `X`, the Laurent polynomials in `q ^ (1 / N)` in their
field of fractions, and every morphism to the map that fixes `q ^ (1 / N)`. -/
noncomputable def emptyDouble : SaturatedCoordinateGroupoid emptyFeed ⥤ QuantumTorusCatᵒᵖ where
  obj c := op (QuantumTorusCat.of (doubleFeed (emptyTorusFeed c)))
  map {c c'} _ := emptyRelabel c c'
  map_id c :=
    have := isEmpty_representative c
    double_hom_ext (fun k => isEmptyElim k) (fun k => isEmptyElim k) (emptyRelabel_qRoot c c)
  map_comp {c c' c''} _ _ := by
    have := isEmpty_representative c''
    refine (double_hom_ext (fun k => isEmptyElim k) (fun k => isEmptyElim k) ?_).symm
    change TorusHom.toRingHom (emptyRelabel c c').unop
      (TorusHom.toRingHom (emptyRelabel c' c'').unop
        (qRoot (doubleFeed (emptyTorusFeed c'')))) = _
    rw [emptyRelabel_qRoot, emptyRelabel_qRoot, emptyRelabel_qRoot]

/-- The degenerate case of the feed on the empty index set: it has a quantum double, the
functor `emptyDouble`, whose algebras are the scalars. -/
theorem isQuantumDouble_emptyDouble : IsQuantumDouble emptyFeed emptyDouble := by
  refine ⟨emptyTorusFeed, fun c => ?_, fun c => rfl, fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · have := isEmpty_representative c
    exact RationalFeed.ext (Matrix.ext fun a => isEmptyElim a) (funext fun a => isEmptyElim a)
  · have := isEmpty_representative c
    have e : IsQuantumDouble.torusMap emptyDouble emptyTorusFeed (fun c => rfl)
        (isoHom c c' σ h) = TorusHom.toRingHom (emptyRelabel c c').unop :=
      torusMap_eq_of_eq _ _ ((Category.id_comp _).trans (Category.comp_id _))
    exact ⟨(DFunLike.congr_fun e _).trans (emptyRelabel_qRoot c c'), fun j => isEmptyElim j⟩
  · exact ((isEmpty_representative c).false k).elim

end EmptyFeed

/-! ### The quantum double of the feed of Kronecker type -/

section Kronecker

open QuantumXVarietySanity (kroneckerFeed isKronecker_of_isEquivalent lcmD_div_d_of_d_eq_one)

/-- An example with `ε ≠ 0`: the feed of Kronecker type, with two indices, `ε 0 1 = 2` and
multipliers `1`, has a quantum double, and exactly one. -/
theorem existsUnique_isQuantumDouble_kroneckerFeed :
    ∃! F : SaturatedCoordinateGroupoid kroneckerFeed ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumDouble kroneckerFeed F := by
  obtain ⟨F, hF⟩ := IsQuantumDouble.exists_isQuantumDouble_kroneckerFeed
  exact ⟨F, hF, fun G hG => eq_of_isQuantumDouble hG hF⟩

/-- The values of the quantum double of the feed of Kronecker type, where `ε k j = ±2` for
`j ≠ k` and `q_k = q`: the quantum mutation in a direction `k` sends `B' (μ k)` to
`(1 + q * X k * (B j) ^ 2) * (1 + q * X k)⁻¹ * (B k)⁻¹` if `ε k j = 2`, where
`X̃ k = X k * (B j) ^ 2` and `B⁻ k = 1`, and to
`(1 + q * X k * (B j) ^ (-2)) * (1 + q * X k)⁻¹ * ((B k)⁻¹ * (B j) ^ 2)` if `ε k j = -2`, where
`X̃ k = X k * (B j) ^ (-2)` and `B⁻ k = (B j) ^ 2`. -/
theorem torusMap_mutationHom_kroneckerFeed
    {F : SaturatedCoordinateGroupoid kroneckerFeed ⥤ QuantumTorusCatᵒᵖ}
    {t : ∀ c : SaturatedCoordinateGroupoid kroneckerFeed, Feed (representative c).1}
    (hF : IsQuantumDouble kroneckerFeed F)
    (ht : ∀ c, (t c).toRationalFeed = (representative c).2)
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    (c c' : SaturatedCoordinateGroupoid kroneckerFeed) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) {j : (representative c).1}
    (hj : j ≠ k) :
    ((t c).ε k j = 2 ∧
        IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (B (t c') (μ k)) =
          (1 + qRoot (doubleFeed (t c)) * (IsQuantumDouble.X (t c) k * B (t c) j ^ 2)) *
            (1 + qRoot (doubleFeed (t c)) * IsQuantumDouble.X (t c) k)⁻¹ * (B (t c) k)⁻¹) ∨
      ((t c).ε k j = -2 ∧
        IsQuantumDouble.torusMap F t hobj (mutationHom c c' k μ h) (B (t c') (μ k)) =
          (1 + qRoot (doubleFeed (t c)) * (IsQuantumDouble.X (t c) k * (B (t c) j ^ 2)⁻¹)) *
            (1 + qRoot (doubleFeed (t c)) * IsQuantumDouble.X (t c) k)⁻¹ *
              ((B (t c) k)⁻¹ * B (t c) j ^ 2)) := by
  classical
  let : Fintype (representative c).1 := Fintype.ofFinite _
  obtain ⟨hc, hd, hε⟩ := isKronecker_of_isEquivalent (isEquivalent_representative c)
  have hd' : ∀ a, (t c).d a = 1 := fun a => by
    have h1 : (((t c).d a : ℕ) : ℚ) = (representative c).2.d a :=
      congrFun (congrArg RationalFeed.d (ht c)) a
    rw [hd a] at h1
    exact_mod_cast h1
  have hkj : |(t c).ε k j| = 2 := by
    have h1 : (t c).ε = (representative c).2.ε := congrArg RationalFeed.ε (ht c)
    rw [h1]
    exact hε k j hj.symm
  have hl : ∀ l, l = k ∨ l = j := by
    obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.1 hc
    have hx : ∀ z : (representative c).1, z = x ∨ z = y := fun z => by
      have hz : z ∈ ({x, y} : Set (representative c).1) := hxy ▸ Set.mem_univ z
      exact hz
    intro l
    rcases hx l with hl | hl <;> rcases hx k with hk | hk <;> rcases hx j with hj' | hj'
    · exact Or.inl (hl.trans hk.symm)
    · exact Or.inl (hl.trans hk.symm)
    · exact Or.inr (hl.trans hj'.symm)
    · exact absurd (hj'.trans hk.symm) hj
    · exact absurd (hj'.trans hk.symm) hj
    · exact Or.inr (hl.trans hj'.symm)
    · exact Or.inl (hl.trans hk.symm)
    · exact Or.inl (hl.trans hk.symm)
  have hrow : ∀ m : ℤ, (t c).ε k j = m →
      (t c).ε k = m • (Pi.single j 1 : (representative c).1 → ℤ) := by
    intro m hm
    funext l
    rcases hl l with rfl | rfl
    · rw [IsQuantumDouble.ε_self]
      simp [hj.symm]
    · simp [hm]
  have hm := torusMap_mutationHom_B_self hF ht hobj c c' k μ h
  rw [lcmD_div_d_of_d_eq_one _ hd', pow_one] at hm
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).1 hkj with h2 | h2
  · refine Or.inl ⟨h2, ?_⟩
    have hneg : (fun l => max (-(t c).ε k l) 0) = (0 : (representative c).1 → ℤ) := by
      funext l
      rcases hl l with rfl | rfl
      · rw [IsQuantumDouble.ε_self]
        simp
      · rw [h2]
        simp
    rw [hm, hneg, hrow 2 h2, monomialB_zero, mul_one, IsQuantumDouble.monomialB_zsmul,
      monomialB_single, zpow_ofNat]
  · refine Or.inr ⟨h2, ?_⟩
    have hneg : (fun l => max (-(t c).ε k l) 0) =
        (2 : ℤ) • (Pi.single j 1 : (representative c).1 → ℤ) := by
      funext l
      rcases hl l with rfl | rfl
      · rw [IsQuantumDouble.ε_self]
        simp [hj.symm]
      · rw [h2]
        simp
    rw [hm, hneg, hrow (-2) h2, IsQuantumDouble.monomialB_zsmul,
      IsQuantumDouble.monomialB_zsmul, monomialB_single, zpow_neg, zpow_ofNat]

end Kronecker

/-! ### The quantum double of the feed of type `A₂` -/

section TypeA2

open QuantumXVarietySanity (a2Feed)

/-- An example with a polygon relation: the feed of type `A₂`, with two indices, `ε 0 1 = 1`,
`ε 1 0 = -1` and multipliers `1`. Its groupoid has a pentagon relation: there is a formal
composite `(σ ∘ μ) ^ 5` from the feed to itself, `μ` being the mutation in the direction `1` and
`σ` the transposition of the two indices, which the groupoid identifies with the identity. The
feed has a quantum double, and exactly one: the fifth power of the relabelling of the doubles
followed by their quantum mutation is the identity
(`Cluster.IsQuantumDouble.comp_five_eq_id`). -/
theorem existsUnique_isQuantumDouble_a2Feed :
    (∃ w : (Paths.of IndexedFeed.{0}).obj a2Feed ⟶ (Paths.of IndexedFeed.{0}).obj a2Feed,
      IsPolygonWalk (I := FintypeCat.of (Fin 2)) 1 0 5 a2Feed.2 a2Feed.2 w) ∧
    ∃! F : SaturatedCoordinateGroupoid a2Feed ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumDouble a2Feed F := by
  obtain ⟨F, hF⟩ := IsQuantumDouble.exists_isQuantumDouble_a2Feed
  exact ⟨IsQuantumDouble.exists_isPolygonWalk_a2Feed 5,
    F, hF, fun G hG => eq_of_isQuantumDouble hG hF⟩

end TypeA2

end QuantumDoubleSanity

end Cluster

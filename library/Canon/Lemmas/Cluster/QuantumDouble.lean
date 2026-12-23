import Canon.Cluster.QuantumDouble
import Canon.Lemmas.Cluster.LaurentSkewField
import Canon.Lemmas.Cluster.QuantumTorusCat
import Canon.Lemmas.Cluster.ScaledSkew
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.QuantumTorus.FlipRelations

/-!
# The quantum mutation of the double of a feed

The quantum mutation of the double in a direction `k`, built as Fock and Goncharov define it:
the monomial isomorphism of the lattice map of the mutation, followed by the conjugation by the
ratio of the quantum dilogarithms of `X k` and of `X̃ k = X k * ∏ l, B l ^ ε k l`, of parameter
`q_k`. The two conjugations are the automorphisms `Skein.QuantumTorus.mutationEquiv` of the skew
field of fractions in the directions of the basis vector `e k` and of the vector of `X̃ k`.

## Main definitions

* `Cluster.IsQuantumDouble.latticeMap ε k`: the monomial part of the mutation, an involution of
  the lattice `ℤ ^ (I ⊕ I)` that carries the form of the double of the mutated feed to that of
  the feed (`form_latticeMap`).
* `Cluster.IsQuantumDouble.doubleMutation`: the quantum mutation, an isomorphism of the skew
  fields over the Laurent polynomials in `q ^ (1 / N)`.

## Main results

* `doubleMutation_B`, `doubleMutation_X`: the quantum mutation sends the generators `B' j` and
  `X' j` to the right-hand sides `Cluster.IsQuantumDouble.mutationImageB` and
  `Cluster.IsQuantumXVariety.mutationImage` of the formulas.
* `star_doubleMutation`, `mapsTo_doubleMutation`, `mapsTo_doubleMutation_symm`: the quantum
  mutation and its inverse commute with the involutions and are subtraction-free, so that the
  quantum mutation is an isomorphism of the category `QTor*`.
-/

noncomputable section

namespace Cluster

namespace IsQuantumDouble

open Feed Feed.QuantumTorus

section Feed

variable {I : Type*} [Finite I]

/-- The least common multiple of the multipliers of the double of a feed is that of the
feed. -/
theorem lcmD_doubleFeed (f : Feed I) : lcmD (doubleFeed f) = lcmD f := by
  unfold lcmD
  congr 1
  ext n
  simp [doubleFeed]

/-- The integers `N * ε̂` of the double at two generators `B`: zero. -/
theorem scaledSkew_inl_inl (f : Feed I) (k l : I) :
    scaledSkew (doubleFeed f) (Sum.inl k) (Sum.inl l) = 0 := by
  simp [scaledSkew, doubleFeed]

open Classical in
/-- The integers `N * ε̂` of the double at `(X k, B l)`: `N / d k` if `k = l` and zero
otherwise. -/
theorem scaledSkew_inr_inl (f : Feed I) (k l : I) :
    scaledSkew (doubleFeed f) (Sum.inr k) (Sum.inl l) =
      if k = l then ((lcmD f / f.d l : ℕ) : ℤ) else 0 := by
  rw [scaledSkew, lcmD_doubleFeed]
  by_cases h : k = l
  · subst h
    simp [doubleFeed]
  · simp [doubleFeed, Matrix.one_apply_ne h, h]

open Classical in
/-- The integers `N * ε̂` of the double at `(B k, X l)`: `-(N / d k)` if `k = l` and zero
otherwise. -/
theorem scaledSkew_inl_inr (f : Feed I) (k l : I) :
    scaledSkew (doubleFeed f) (Sum.inl k) (Sum.inr l) =
      if k = l then -((lcmD f / f.d l : ℕ) : ℤ) else 0 := by
  rw [scaledSkew, lcmD_doubleFeed]
  by_cases h : k = l
  · subst h
    simp [doubleFeed]
  · simp [doubleFeed, Matrix.one_apply_ne h, h]

/-- The integers `N * ε̂` of the double at two generators `X`: those of the feed. -/
theorem scaledSkew_inr_inr (f : Feed I) (k l : I) :
    scaledSkew (doubleFeed f) (Sum.inr k) (Sum.inr l) = scaledSkew f k l := by
  rw [scaledSkew, lcmD_doubleFeed]
  simp [scaledSkew, doubleFeed]

/-- The form of a feed takes the integers `N * ε̂` on the standard basis. -/
theorem torusForm_single {J : Type*} [Finite J] [DecidableEq J] (i : Feed J) (a b : J) :
    i.torusForm (Pi.single a 1) (Pi.single b 1) = scaledSkew i a b := by
  let : Fintype J := Fintype.ofFinite J
  exact TorusModel.form_single (Matrix.of (scaledSkew i)) a b

/-- Two biadditive forms on a lattice `ℤ ^ J` that agree on the standard basis are equal. -/
theorem form_ext {J : Type*} [Finite J] [DecidableEq J] {ω ω' : (J → ℤ) →+ (J → ℤ) →+ ℤ}
    (h : ∀ a b, ω (Pi.single a 1) (Pi.single b 1) = ω' (Pi.single a 1) (Pi.single b 1)) :
    ω = ω' := by
  have hs : ∀ (a : J) (m : ℤ), (Pi.single a m : J → ℤ) = m • Pi.single a 1 := fun a m => by
    ext j
    by_cases hj : j = a
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  refine AddMonoidHom.functions_ext _ _ _ fun a m => ?_
  refine AddMonoidHom.functions_ext _ _ _ fun b n => ?_
  simp only [hs a m, hs b n, map_zsmul, AddMonoidHom.smul_apply, h]

end Feed

section Lattice

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coefficients of the functional in the monomial part of the mutation in the direction
`k` on the generators `X`: `-2` at `k` and the positive part of `ε i k` at every other index
`i`, so that the basis vector `e i` goes to `e i + [ε i k]₊ e k` and `e k` to `-e k`. -/
def coeffX (ε : Matrix I I ℤ) (k : I) : I → ℤ :=
  fun i => if i = k then -2 else max (ε i k) 0

/-- The coefficients of the image of the vector `f k` under the monomial part of the mutation in
the direction `k` on the generators `B`, minus `f k`: `-2` at `k` and the positive part of
`-ε k j` at every other index `j`, so that `f k` goes to `-f k + ∑ j, [-ε k j]₊ f j`. -/
def coeffB (ε : Matrix I I ℤ) (k : I) : I → ℤ :=
  fun j => if j = k then -2 else max (-ε k j) 0

omit [Fintype I] in
/-- The coefficient at the direction. -/
theorem coeffX_self (ε : Matrix I I ℤ) (k : I) : coeffX ε k k = -2 :=
  if_pos rfl

omit [Fintype I] in
/-- The coefficient at another index. -/
theorem coeffX_of_ne (ε : Matrix I I ℤ) {k i : I} (hi : i ≠ k) : coeffX ε k i = max (ε i k) 0 :=
  if_neg hi

omit [Fintype I] in
/-- The coefficient at the direction. -/
theorem coeffB_self (ε : Matrix I I ℤ) (k : I) : coeffB ε k k = -2 :=
  if_pos rfl

omit [Fintype I] in
/-- The coefficient at another index. -/
theorem coeffB_of_ne (ε : Matrix I I ℤ) {k j : I} (hj : j ≠ k) :
    coeffB ε k j = max (-ε k j) 0 :=
  if_neg hj

/-- The monomial part of the mutation of the double in the direction `k`, on a vector `x` of
the lattice `ℤ ^ (I ⊕ I)`. -/
def latticeFun (ε : Matrix I I ℤ) (k : I) (x : I ⊕ I → ℤ) : I ⊕ I → ℤ :=
  x + (∑ i, coeffX ε k i * x (Sum.inr i)) • Pi.single (Sum.inr k) 1 +
    x (Sum.inl k) • Sum.elim (coeffB ε k) 0

/-- The monomial part is an involution. -/
theorem latticeFun_latticeFun (ε : Matrix I I ℤ) (k : I) (x : I ⊕ I → ℤ) :
    latticeFun ε k (latticeFun ε k x) = x := by
  ext (j | j)
  · simp only [latticeFun, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul,
      Pi.single_apply, reduceCtorEq, if_false, mul_zero, add_zero, coeffB_self]
    ring
  · have h : ∀ (y : I ⊕ I → ℤ) (l : I), latticeFun ε k y (Sum.inr l) =
        y (Sum.inr l) + if l = k then ∑ i, coeffX ε k i * y (Sum.inr i) else 0 := by
      intro y l
      by_cases hl : l = k
      · subst hl
        simp [latticeFun]
      · simp [latticeFun, hl]
    rw [h]
    by_cases hj : j = k
    · rw [if_pos hj]
      simp only [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, coeffX_self, if_pos hj]
      ring
    · rw [if_neg hj, add_zero, h, if_neg hj, add_zero]

/-- The monomial part of the mutation of the double in the direction `k`: the automorphism of
the lattice `ℤ ^ (I ⊕ I)`, with basis vectors `f i` for the generators `B i` and `e i` for the
generators `X i`, that sends `e i`, for `i ≠ k`, to `e i + [ε i k]₊ e k`, sends `e k` to `-e k`,
fixes `f i` for `i ≠ k` and sends `f k` to `-f k + ∑_{j ≠ k} [-ε k j]₊ f j`. It is its own
inverse. -/
def latticeMap (ε : Matrix I I ℤ) (k : I) : (I ⊕ I → ℤ) ≃+ (I ⊕ I → ℤ) where
  toFun := latticeFun ε k
  invFun := latticeFun ε k
  left_inv := latticeFun_latticeFun ε k
  right_inv := latticeFun_latticeFun ε k
  map_add' x y := by
    simp only [latticeFun, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]
    abel

/-- The monomial part on a basis vector `e i`. -/
theorem latticeMap_inr (ε : Matrix I I ℤ) (k i : I) :
    latticeMap ε k (Pi.single (Sum.inr i) 1) =
      Pi.single (Sum.inr i) 1 + coeffX ε k i • Pi.single (Sum.inr k) 1 := by
  change latticeFun ε k _ = _
  simp [latticeFun, Pi.single_apply]

/-- The monomial part on a basis vector `f i`. -/
theorem latticeMap_inl (ε : Matrix I I ℤ) (k i : I) :
    latticeMap ε k (Pi.single (Sum.inl i) 1) =
      Pi.single (Sum.inl i) 1 +
        (if i = k then 1 else 0 : ℤ) • ∑ j, coeffB ε k j • Pi.single (Sum.inl j) 1 := by
  change latticeFun ε k _ = _
  have hw : (Sum.elim (coeffB ε k) 0 : I ⊕ I → ℤ) =
      ∑ j, coeffB ε k j • Pi.single (Sum.inl j) 1 := by
    ext (l | l)
    · simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply]
  rw [← hw]
  by_cases hi : i = k
  · subst hi
    simp [latticeFun]
  · simp [latticeFun, hi, Ne.symm hi]

/-- The integers `N * ε̂` of the mutated feed in terms of those of the feed and of the
coefficients of the monomial part. -/
theorem scaledSkew_mutation (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (i j : I) :
    scaledSkew f' i j = scaledSkew f i j + coeffX f.ε k j * scaledSkew f i k +
      coeffX f.ε k i * scaledSkew f k j := by
  have hN : lcmD f' = lcmD f := by
    unfold lcmD
    simp only [hd]
  have hkk : scaledSkew f k k = 0 := by
    have := scaledSkew_antisymm f k k
    omega
  have hn : ∀ l, (0 : ℤ) ≤ ((lcmD f / f.d l : ℕ) : ℤ) := fun l => Int.natCast_nonneg _
  by_cases hi : i = k
  · subst hi
    rw [coeffX_self, hkk]
    simp only [scaledSkew, hN, hd, hε, matrixMutation, Matrix.of_apply, id, true_or, if_true]
    ring
  by_cases hj : j = k
  · subst hj
    rw [coeffX_self, hkk]
    simp only [scaledSkew, hN, hd, hε, matrixMutation, Matrix.of_apply, id, or_true, if_true]
    ring
  have h2 : |f.ε i k| * f.ε k j + f.ε i k * |f.ε k j| =
      2 * (max (-f.ε k j) 0 * f.ε i k + max (f.ε i k) 0 * f.ε k j) := by
    rcases le_total 0 (f.ε i k) with ha | ha <;> rcases le_total 0 (f.ε k j) with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left ha, max_eq_right (neg_nonpos.2 hb)]
      ring
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, max_eq_left ha, max_eq_left (neg_nonneg.2 hb)]
      ring
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, max_eq_right ha, max_eq_right (neg_nonpos.2 hb)]
      ring
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, max_eq_right ha, max_eq_left (neg_nonneg.2 hb)]
      ring
  have h3 : max (f.ε j k) 0 * ((lcmD f / f.d k : ℕ) : ℤ) =
      max (-f.ε k j) 0 * ((lcmD f / f.d j : ℕ) : ℤ) := by
    have h := scaledSkew_antisymm f j k
    unfold scaledSkew at h
    rw [max_mul_of_nonneg _ _ (hn k), max_mul_of_nonneg _ _ (hn j), h, zero_mul, zero_mul,
      neg_mul]
  rw [coeffX_of_ne _ hi, coeffX_of_ne _ hj]
  simp only [scaledSkew, hN, hd, hε, matrixMutation, Matrix.of_apply, id, hi, hj, or_self,
    if_false]
  rw [h2, Int.mul_ediv_cancel_left _ two_ne_zero]
  linear_combination (-f.ε i k) * h3

/-- The positive parts in the monomial part on the generators `B` and on the generators `X`
match: `[-ε k i]₊ * (N / d i) = [ε i k]₊ * (N / d k)`. -/
theorem coeffB_mul (f : Feed I) (k i : I) :
    coeffB f.ε k i * ((lcmD f / f.d i : ℕ) : ℤ) = coeffX f.ε k i * ((lcmD f / f.d k : ℕ) : ℤ) := by
  by_cases hi : i = k
  · subst hi
    rw [coeffB_self, coeffX_self]
  · have h := scaledSkew_antisymm f k i
    unfold scaledSkew at h
    rw [coeffB_of_ne _ hi, coeffX_of_ne _ hi,
      max_mul_of_nonneg _ _ (Int.natCast_nonneg _), max_mul_of_nonneg _ _ (Int.natCast_nonneg _),
      zero_mul, zero_mul, neg_mul, h, neg_neg]

/-- The monomial part of the mutation carries the form of the double of the mutated feed to
the form of the double of the feed. -/
theorem form_latticeMap (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (x y : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm (latticeMap f.ε k x) (latticeMap f.ε k y) =
      (doubleFeed f').torusForm x y := by
  have hN : lcmD f' = lcmD f := by
    unfold lcmD
    simp only [hd]
  have hanti : ∀ u v, (doubleFeed f).torusForm u v = -(doubleFeed f).torusForm v u :=
    fun u v => Skein.QuantumTorus.form_swap (doubleFeed f).torusForm_self v u
  have hanti' : ∀ u v, (doubleFeed f').torusForm u v = -(doubleFeed f').torusForm v u :=
    fun u v => Skein.QuantumTorus.form_swap (doubleFeed f').torusForm_self v u
  have hkk : scaledSkew f k k = 0 := by
    have := scaledSkew_antisymm f k k
    omega
  have mixed : ∀ i j : I, (doubleFeed f).torusForm (latticeMap f.ε k (Pi.single (Sum.inr i) 1))
      (latticeMap f.ε k (Pi.single (Sum.inl j) 1)) =
        (doubleFeed f').torusForm (Pi.single (Sum.inr i) 1) (Pi.single (Sum.inl j) 1) := by
    intro i j
    rw [latticeMap_inr, latticeMap_inl, torusForm_single, scaledSkew_inr_inl, hN, hd]
    simp only [map_add, map_zsmul, map_sum, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      torusForm_single, scaledSkew_inr_inl, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hj : j = k
    · subst hj
      simp only [if_true, coeffB_mul, coeffB_self]
      ring
    · rw [if_neg hj, if_neg (Ne.symm hj)]
      ring
  have key : ((doubleFeed f).torusForm.comp (latticeMap f.ε k).toAddMonoidHom).compl₂
      (latticeMap f.ε k).toAddMonoidHom = (doubleFeed f').torusForm := by
    refine form_ext fun a b => ?_
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    rcases a with i | i <;> rcases b with j | j
    · rw [latticeMap_inl, latticeMap_inl, torusForm_single, scaledSkew_inl_inl]
      simp only [map_add, map_zsmul, map_sum, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
        AddMonoidHom.finsetSum_apply, torusForm_single, scaledSkew_inl_inl, smul_zero,
        Finset.sum_const_zero, add_zero]
    · rw [hanti, mixed, ← hanti']
    · exact mixed i j
    · rw [latticeMap_inr, latticeMap_inr, torusForm_single, scaledSkew_inr_inr,
        scaledSkew_mutation f f' k hd hε]
      simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
        torusForm_single, scaledSkew_inr_inr, smul_eq_mul, hkk]
      ring
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

end Lattice

section Directions

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus LaurentPolynomial

/-- Two additive functionals on a lattice `ℤ ^ J` that agree on the standard basis are equal. -/
theorem functional_ext {J : Type*} [Finite J] [DecidableEq J] {g h : (J → ℤ) →+ ℤ}
    (H : ∀ a, g (Pi.single a 1) = h (Pi.single a 1)) : g = h := by
  have hs : ∀ (a : J) (m : ℤ), (Pi.single a m : J → ℤ) = m • Pi.single a 1 := fun a m => by
    ext j
    by_cases hj : j = a
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  refine AddMonoidHom.functions_ext _ _ _ fun a m => ?_
  rw [hs a m, map_zsmul, map_zsmul, H]

omit [DecidableEq I] in
/-- The diagonal entries of the matrix of a feed vanish. -/
theorem ε_self (f : Feed I) (k : I) : f.ε k k = 0 := by
  have h := f.skew k k
  have hd : ((f.d k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (f.d_pos k).ne'
  have h0 : (f.ε k k : ℚ) / f.d k = 0 := by linarith
  rcases div_eq_zero_iff.1 h0 with h1 | h1
  · exact_mod_cast h1
  · exact absurd h1 hd

/-- The unit `q_k = q ^ (1 / d k)` of the Laurent polynomials in `q ^ (1 / N)`: the power of
exponent `N / d k` of the variable. -/
def qk (f : Feed I) (k : I) : ℚ[T;T⁻¹]ˣ :=
  laurentRoot ^ (lcmD f / f.d k)

/-- The exponents of the conjugation by the quantum dilogarithm of `X k`: the functional with
values `ε i k` on the basis vectors `e i` and `-1` on `f k`, zero on the other `f i`. -/
def expX (f : Feed I) (k : I) : (I ⊕ I → ℤ) →+ ℤ :=
  ∑ i, f.ε i k • Pi.evalAddMonoidHom (fun _ : I ⊕ I => ℤ) (Sum.inr i) -
    Pi.evalAddMonoidHom (fun _ : I ⊕ I => ℤ) (Sum.inl k)

omit [DecidableEq I] in
/-- The value of the functional. -/
theorem expX_apply (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    expX f k x = ∑ i, f.ε i k * x (Sum.inr i) - x (Sum.inl k) := by
  simp [expX]

/-- The exponents of the conjugation by the quantum dilogarithm of `X̃ k`: the functional with
value `-1` on `f k`, zero on the other basis vectors. -/
def expT (k : I) : (I ⊕ I → ℤ) →+ ℤ :=
  -Pi.evalAddMonoidHom (fun _ : I ⊕ I => ℤ) (Sum.inl k)

omit [Fintype I] [DecidableEq I] in
/-- The value of the functional. -/
theorem expT_apply (k : I) (x : I ⊕ I → ℤ) : expT k x = -x (Sum.inl k) := rfl

/-- The lattice vector of `X̃ k = X k * ∏ l, B l ^ ε k l`. -/
def tildeVec (f : Feed I) (k : I) : I ⊕ I → ℤ :=
  Sum.elim (f.ε k) (Pi.single k 1)

/-- The vector of `X̃ k` as a combination of basis vectors. -/
theorem tildeVec_eq (f : Feed I) (k : I) :
    tildeVec f k = Pi.single (Sum.inr k) 1 + ∑ l, f.ε k l • Pi.single (Sum.inl l) 1 := by
  ext (l | l)
  · simp [tildeVec, Finset.sum_apply, Pi.single_apply]
  · simp [tildeVec, Finset.sum_apply, Pi.single_apply]

/-- The form of the double against the basis vector `e k`. -/
theorem form_single_inr (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm x (Pi.single (Sum.inr k) 1) =
      ((lcmD f / f.d k : ℕ) : ℤ) * expX f k x := by
  have key : (doubleFeed f).torusForm.flip (Pi.single (Sum.inr k) 1) =
      ((lcmD f / f.d k : ℕ) : ℤ) • expX f k := by
    refine functional_ext fun a => ?_
    rw [AddMonoidHom.flip_apply, torusForm_single, AddMonoidHom.smul_apply, expX_apply,
      smul_eq_mul]
    rcases a with i | i
    · rw [scaledSkew_inl_inr]
      by_cases hi : i = k
      · subst hi
        simp
      · simp [hi, Ne.symm hi]
    · rw [scaledSkew_inr_inr, scaledSkew]
      simp [Pi.single_apply, mul_comm]
  exact DFunLike.congr_fun key x

/-- The form of the double against the vector of `X̃ k`. -/
theorem form_tildeVec (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm x (tildeVec f k) = ((lcmD f / f.d k : ℕ) : ℤ) * expT k x := by
  have key : (doubleFeed f).torusForm.flip (tildeVec f k) =
      ((lcmD f / f.d k : ℕ) : ℤ) • expT k := by
    refine functional_ext fun a => ?_
    rw [AddMonoidHom.flip_apply, tildeVec_eq, map_add, map_sum, torusForm_single,
      AddMonoidHom.smul_apply, expT_apply, smul_eq_mul]
    simp only [map_zsmul, torusForm_single, smul_eq_mul]
    rcases a with i | i
    · simp only [scaledSkew_inl_inr, scaledSkew_inl_inl, mul_zero, Finset.sum_const_zero,
        add_zero]
      by_cases hi : i = k
      · subst hi
        simp
      · simp [hi, Ne.symm hi]
    · simp only [scaledSkew_inr_inr, scaledSkew_inr_inl, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have hr : (Pi.single (Sum.inr i) (1 : ℤ) : I ⊕ I → ℤ) (Sum.inl k) = 0 :=
        Pi.single_eq_of_ne (by simp) _
      rw [hr, neg_zero, mul_zero, scaledSkew_antisymm f i k, scaledSkew]
      ring
  exact DFunLike.congr_fun key x

/-- The vector `e k` with the functional `expX` is a direction for the parameter `q_k`. -/
theorem isDirection_inr (f : Feed I) (k : I) :
    DilogTwist.IsDirection laurentRoot (qk f k) (doubleFeed f).torusForm
      (Pi.single (Sum.inr k) 1) (expX f k) := by
  refine ⟨?_, fun x => ?_⟩
  · simp [expX_apply, Pi.single_apply, ε_self]
  · rw [form_swap (doubleFeed f).torusForm_self x, sub_neg_eq_add, form_single_inr, qk,
      ← zpow_natCast, ← zpow_mul]
    congr 1
    ring

/-- The vector of `X̃ k` with the functional `expT` is a direction for the parameter `q_k`. -/
theorem isDirection_tildeVec (f : Feed I) (k : I) :
    DilogTwist.IsDirection laurentRoot (qk f k) (doubleFeed f).torusForm (tildeVec f k)
      (expT k) := by
  refine ⟨?_, fun x => ?_⟩
  · simp [expT_apply, tildeVec, ε_self]
  · rw [form_swap (doubleFeed f).torusForm_self x, sub_neg_eq_add, form_tildeVec, qk,
      ← zpow_natCast, ← zpow_mul]
    congr 1
    ring

end Directions

section Ratio

open Skein XMutationModel MulOpposite

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- On negative integers the dilogarithm ratio is the inverse of the product of the first factors
for the inverse parameter: `F_(-n) (q; y) = ((1 + q⁻¹ y) (1 + q⁻³ y) ⋯ (1 + q ^ (1 - 2 n) y))⁻¹`. -/
theorem dilogRatio_neg_natCast_eq (q : Kˣ) (y : D) (n : ℕ) :
    dilogRatio q y (-(n : ℤ)) = (dilogPoly q⁻¹ y n)⁻¹ := by
  have hcomm : ∀ a b : ℕ, Commute (1 + ((q⁻¹ : Kˣ) : K) ^ (2 * a + 1) • y)
      (1 + ((q⁻¹ : Kˣ) : K) ^ (2 * b + 1) • y) :=
    fun a b => ((Commute.one_left _).add_left ((Commute.one_right _).smul_left _)).add_right
      (((Commute.one_left _).smul_right _).add_left (((Commute.refl y).smul_right _).smul_left _))
  rw [dilogRatio_neg_natCast, dilogPoly_eq_prod_range, dilogPoly_eq_prod_range,
    ← prod_map_range_reflect (fun a : ℕ => 1 + ((q⁻¹ : Kˣ) : K) ^ (2 * a + 1) • y) hcomm n]
  congr 2
  refine List.map_congr_left fun a ha => ?_
  have ha' : a < n := List.mem_range.1 ha
  have hu : q ^ (2 * a + 1) * q ^ (2 * (-(n : ℤ))) = q⁻¹ ^ (2 * (n - 1 - a) + 1) := by
    rw [← zpow_natCast, ← zpow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  rw [smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hu]

/-- A dilogarithm ratio moves through an element `g` with `g * y = q ^ (2 * s) • y * g` and
becomes the ratio for the inverse parameter: `F_s (q; y) * g = g * F_s (q⁻¹; y)`. -/
theorem dilogRatio_mul_eq {q : Kˣ} {y g : D} {s : ℤ}
    (h : g * y = (((q ^ (2 * s) : Kˣ) : K) • y) * g) :
    dilogRatio q y s * g = g * dilogRatio q⁻¹ y s := by
  have hinv : ∀ m : ℤ, g * y = (((q ^ m : Kˣ) : K) • y) * g →
      y * g = ((q ^ (-m) : Kˣ) : K) • (g * y) := by
    intro m hm
    rw [hm, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  rcases le_total 0 s with hs | hs
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    have h' : y * g = (((q⁻¹) ^ (2 * n) : Kˣ) : K) • (g * y) := by
      rw [hinv _ h]
      congr 2
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
    have key := prod_one_add_smul_mul q⁻¹ n h'
    rw [inv_inv] at key
    rw [dilogRatio_natCast, dilogRatio_natCast, dilogPoly_eq_prod_range, dilogPoly_eq_prod_range]
    exact key
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -(n : ℤ) := ⟨s.natAbs, by omega⟩
    have h' : y * g = ((q ^ (2 * n) : Kˣ) : K) • (g * y) := by
      rw [hinv _ h]
      congr 2
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    have key : SemiconjBy g (dilogPoly q y n) (dilogPoly q⁻¹ y n) := by
      rw [dilogPoly_eq_prod_range, dilogPoly_eq_prod_range]
      exact (prod_one_add_smul_mul q n h').symm
    rw [dilogRatio_neg_natCast_eq, dilogRatio_neg_natCast_eq, inv_inv]
    exact key.inv_right₀.eq.symm

/-- A ring antihomomorphism that is semilinear over a map of the scalars sending `q` to `q⁻¹` and
that fixes `y` sends the dilogarithm ratios of `y` to those for the inverse parameter. -/
theorem map_dilogRatio_op (q : Kˣ) (σ : K →+* K) (hσ : σ (q : K) = ((q⁻¹ : Kˣ) : K))
    (s : D →+* Dᵐᵒᵖ) (hs : ∀ (r : K) (x : D), s (r • x) = σ r • s x) {y : D}
    (hy : s y = op y) (m : ℤ) : s (dilogRatio q y m) = op (dilogRatio q⁻¹ y m) := by
  rcases le_total 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [dilogRatio_natCast, dilogRatio_natCast, dilogPoly_eq_prod_range, dilogPoly_eq_prod_range]
    exact map_prod_one_add_smul_op q σ hσ s hs hy (List.range n)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨m.natAbs, by omega⟩
    have hσ' : σ ((q⁻¹ : Kˣ) : K) = (((q⁻¹)⁻¹ : Kˣ) : K) := by
      have h := QuantumTorus.map_val_zpow σ hσ (-1)
      rw [zpow_neg_one, neg_neg, zpow_one] at h
      rw [h, inv_inv]
    have key := map_prod_one_add_smul_op q⁻¹ σ hσ' s hs hy (List.range n)
    rw [inv_inv] at key
    rw [dilogRatio_neg_natCast_eq, dilogRatio_neg_natCast_eq, inv_inv, map_inv₀,
      dilogPoly_eq_prod_range, dilogPoly_eq_prod_range, key, op_inv]

end Ratio

section Mutation

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

/-- The image in the skew field of fractions of the generator of the quantum torus algebra of
the double attached to a vector of the lattice `ℤ ^ (I ⊕ I)`. -/
abbrev gen (f : Feed I) (x : I ⊕ I → ℤ) : (doubleFeed f).SkewField :=
  toFractionField laurentRoot (doubleFeed f).torusForm
    (e laurentRoot (doubleFeed f).torusForm x)

omit [DecidableEq I] in
/-- The generators multiply by the rule of the quantum torus. -/
theorem isTwisted_gen (f : Feed I) :
    IsTwisted laurentRoot (doubleFeed f).torusForm (gen f) :=
  isTwisted_toFractionField_e _ _

omit [DecidableEq I] in
/-- The factors `1 + c • e v` at a generator `e v`, `v ≠ 0`, do not vanish. -/
theorem dilogFactor_gen_ne_zero (f : Feed I) (q : ℚ[T;T⁻¹]ˣ) {v : I ⊕ I → ℤ} (hv : v ≠ 0)
    (a : ℤ) : dilogFactor q (gen f v) a ≠ 0 := by
  have h : dilogFactor q (gen f v) a = toFractionField laurentRoot (doubleFeed f).torusForm
      (1 + ((q ^ (2 * a + 1) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) • e laurentRoot _ v) := by
    rw [dilogFactor, map_add, map_one, map_smul]
  rw [h]
  exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hv)

omit [DecidableEq I] in
/-- Distinct vectors of the lattice have distinct generators. -/
theorem gen_injective (f : Feed I) : Function.Injective (gen f) :=
  toFractionField_injective.comp e_injective

omit [Fintype I] in
/-- The basis vectors are not zero. -/
theorem single_ne_zero (a : I ⊕ I) : (Pi.single a 1 : I ⊕ I → ℤ) ≠ 0 := fun h => by
  have := congrFun h a
  simp at this

/-- The vector of `X̃ k` is not zero. -/
theorem tildeVec_ne_zero (f : Feed I) (k : I) : tildeVec f k ≠ 0 := fun h => by
  have := congrFun h (Sum.inr k)
  simp [tildeVec] at this

/-- The conjugation by the inverse of the quantum dilogarithm of `X k`, of parameter `q_k`: the
automorphism of the skew field with `e x ↦ F_(s x) (X k) * e x` for the functional `s = expX`
and the finite dilogarithm ratios `F`. -/
def twistX (f : Feed I) (k : I) : (doubleFeed f).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField :=
  mutationEquiv (qk f k) (Pi.single (Sum.inr k) 1) (expX f k) (isDirection_inr f k)
    (Pi.evalAddMonoidHom (fun _ : I ⊕ I => ℤ) (Sum.inr k)) (by simp)

/-- The conjugation by the inverse of the quantum dilogarithm of `X̃ k`, of parameter `q_k`: the
automorphism of the skew field with `e x ↦ F_(s x) (X̃ k) * e x` for the functional
`s = expT`. -/
def twistT (f : Feed I) (k : I) : (doubleFeed f).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField :=
  mutationEquiv (qk f k) (tildeVec f k) (expT k) (isDirection_tildeVec f k)
    (Pi.evalAddMonoidHom (fun _ : I ⊕ I => ℤ) (Sum.inr k)) (by simp [tildeVec])

/-- The values of the first conjugation on the generators. -/
theorem twistX_gen (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    twistX f k (gen f x) =
      dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1)) (expX f k x) * gen f x :=
  mutationEquiv_e _ _ _ _ _ _ x

/-- The values of the second conjugation on the generators. -/
theorem twistT_gen (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    twistT f k (gen f x) = dilogRatio (qk f k) (gen f (tildeVec f k)) (expT k x) * gen f x :=
  mutationEquiv_e _ _ _ _ _ _ x

/-- The values of the inverse of the first conjugation on the generators. -/
theorem twistX_symm_gen (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    (twistX f k).symm (gen f x) =
      (dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1)) (expX f k x))⁻¹ * gen f x := by
  have h0 : twistX f k (gen f (Pi.single (Sum.inr k) 1)) = gen f (Pi.single (Sum.inr k) 1) := by
    rw [twistX_gen, (isDirection_inr f k).1, dilogRatio_zero, one_mul]
  have hmap : ∀ y s, twistX f k (dilogRatio (qk f k) y s) =
      dilogRatio (qk f k) (twistX f k y) s := fun y s =>
    DilogTwist.map_ratio (twistX f k).toAlgHom (qk f k) y s
  apply (twistX f k).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, map_inv₀, hmap, h0, twistX_gen, inv_mul_cancel_left₀
      (dilogRatio_ne_zero (dilogFactor_gen_ne_zero f _ (single_ne_zero _)) _)]

/-- The quantum mutation of the double in the direction `k`, as an isomorphism of skew fields
over the Laurent polynomials: the monomial isomorphism of `latticeMap`, followed by the
conjugation by the inverse of the quantum dilogarithm of `X̃ k` and by the conjugation by the
quantum dilogarithm of `X k`. -/
def doubleMutation (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    (doubleFeed f').SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField :=
  (monomialEquiv (latticeMap f.ε k) (form_latticeMap f f' k hd hε)).trans
    ((twistT f k).trans (twistX f k).symm)

/-- The values of the quantum mutation of the double on the generators, with the exponents of the
two dilogarithm ratios as values of the functionals on the image under the monomial part. -/
theorem doubleMutation_gen_aux (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (x : I ⊕ I → ℤ) :
    doubleMutation f f' k hd hε (gen f' x) =
      dilogRatio (qk f k) (gen f (tildeVec f k)) (expT k (latticeMap f.ε k x)) *
        ((dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1))
          (expX f k (latticeMap f.ε k x)))⁻¹ * gen f (latticeMap f.ε k x)) := by
  have h0 : (twistX f k).symm (gen f (tildeVec f k)) = gen f (tildeVec f k) := by
    have hx : expX f k (tildeVec f k) = 0 := by
      simp [expX_apply, tildeVec, Pi.single_apply, ε_self]
    rw [twistX_symm_gen, hx, dilogRatio_zero, inv_one, one_mul]
  have hmap : ∀ y s, (twistX f k).symm (dilogRatio (qk f k) y s) =
      dilogRatio (qk f k) ((twistX f k).symm y) s := fun y s =>
    DilogTwist.map_ratio (twistX f k).symm.toAlgHom (qk f k) y s
  unfold doubleMutation
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, monomialEquiv_e, twistT_gen, map_mul, hmap,
    h0, twistX_symm_gen]

end Mutation

section Values

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial XMutationModel

/-- The functional of the second conjugation on the image of the monomial part. -/
theorem expT_latticeMap (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    expT k (latticeMap f.ε k x) = x (Sum.inl k) := by
  change -(latticeFun f.ε k x (Sum.inl k)) = _
  simp only [latticeFun, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul,
    Pi.single_apply, reduceCtorEq, if_false, mul_zero, add_zero, coeffB_self]
  ring

/-- The functional of the first conjugation on the image of the monomial part. -/
theorem expX_latticeMap (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    expX f k (latticeMap f.ε k x) = ∑ i, f.ε i k * x (Sum.inr i) + x (Sum.inl k) := by
  have h1 : ∀ i, latticeFun f.ε k x (Sum.inr i) =
      x (Sum.inr i) + if i = k then ∑ j, coeffX f.ε k j * x (Sum.inr j) else 0 := by
    intro i
    by_cases hi : i = k
    · subst hi
      simp [latticeFun]
    · simp [latticeFun, hi]
  have h2 : latticeFun f.ε k x (Sum.inl k) = -x (Sum.inl k) := by
    simp only [latticeFun, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul,
      Pi.single_apply, reduceCtorEq, if_false, mul_zero, add_zero, coeffB_self]
    ring
  rw [expX_apply]
  change ∑ i, f.ε i k * latticeFun f.ε k x (Sum.inr i) - latticeFun f.ε k x (Sum.inl k) = _
  simp only [h1, h2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ε_self, zero_mul]
  ring

/-- The values of the quantum mutation of the double on the generators: the generator of a
vector `x` goes to the generator of its image under the monomial part, times the dilogarithm
ratio of `X̃ k` with the exponent `x (f k)`, times the inverse of the dilogarithm ratio of `X k`
with the exponent `∑ i, ε i k * x (e i) + x (f k)`. -/
theorem doubleMutation_gen (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (x : I ⊕ I → ℤ) :
    doubleMutation f f' k hd hε (gen f' x) =
      dilogRatio (qk f k) (gen f (tildeVec f k)) (x (Sum.inl k)) *
        ((dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1))
          (∑ i, f.ε i k * x (Sum.inr i) + x (Sum.inl k)))⁻¹ * gen f (latticeMap f.ε k x)) := by
  rw [doubleMutation_gen_aux, expT_latticeMap, expX_latticeMap]

/-- The generator `B j` is the generator of the basis vector `f j`. -/
theorem B_eq_gen (f : Feed I) (j : I) : B f j = gen f (Pi.single (Sum.inl j) 1) := by
  unfold B Feed.SkewField.X gen
  congr!

/-- The generator `X j` is the generator of the basis vector `e j`. -/
theorem X_eq_gen (f : Feed I) (j : I) : X f j = gen f (Pi.single (Sum.inr j) 1) := by
  unfold X Feed.SkewField.X gen
  congr!

omit [DecidableEq I] in
/-- Multiplication by a power of the scalar `q_k` is multiplication by the power of the element
`q_k` of the skew field. -/
theorem qk_pow_smul (f : Feed I) (k : I) (n : ℕ) (y : (doubleFeed f).SkewField) :
    ((qk f k : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ n • y =
      (Feed.SkewField.qRoot (doubleFeed f) ^ (lcmD f / f.d k)) ^ n * y := by
  rw [Algebra.smul_def, map_pow, qk, Units.val_pow_eq_pow_val, map_pow]
  rfl

/-- The quantum mutation of the double fixes `q ^ (1 / N)`. -/
theorem doubleMutation_qRoot (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    doubleMutation f f' k hd hε (Feed.SkewField.qRoot (doubleFeed f')) =
      Feed.SkewField.qRoot (doubleFeed f) :=
  (doubleMutation f f' k hd hε).commutes (T 1)

/-- The monomial part on the basis vector `f k` of the direction: the vector with the entries
`[-ε k l]₊` at `f l`, for `l ≠ k`, and `-1` at `f k`. -/
theorem latticeMap_inl_self (f : Feed I) (k : I) :
    latticeMap f.ε k (Pi.single (Sum.inl k) 1) =
      Sum.elim (fun l => max (-f.ε k l) 0 - (Pi.single k 1 : I → ℤ) l) 0 := by
  change latticeFun f.ε k _ = _
  ext (l | l)
  · by_cases hl : l = k
    · subst hl
      simp [latticeFun, coeffB_self, ε_self]
    · simp [latticeFun, coeffB_of_ne _ hl, hl, Pi.single_apply]
  · simp [latticeFun]

/-- The image of `B' k` in the formula, with the decidable equality at hand. -/
theorem mutationImageB_self (f : Feed I) {D : Type*} [DivisionRing D] (t : D)
    (Bm : (I → ℤ) → D) (X : I → D) (k : I) :
    mutationImageB f t Bm X k k =
      mutationFactorB (t ^ (lcmD f / f.d k)) (X k) (X k * Bm (f.ε k)) *
        Bm fun l => max (-f.ε k l) 0 - (Pi.single k 1 : I → ℤ) l := by
  unfold mutationImageB
  rw [if_pos rfl]
  congr!

/-- The image of `B' j`, for `j ≠ k`, in the formula, with the decidable equality at hand. -/
theorem mutationImageB_of_ne (f : Feed I) {D : Type*} [DivisionRing D] (t : D)
    (Bm : (I → ℤ) → D) (X : I → D) {k j : I} (hj : j ≠ k) :
    mutationImageB f t Bm X k j = Bm (Pi.single j 1) := by
  unfold mutationImageB
  rw [if_neg hj]
  congr!

/-- The monomial in the generators `B l` of a basis vector is a generator. -/
theorem monomialB_single (f : Feed I) (j : I) : monomialB f (Pi.single j 1) = B f j := by
  have h : (Sum.elim (Pi.single j 1) 0 : I ⊕ I → ℤ) = Pi.single (Sum.inl j) 1 := by
    ext (l | l)
    · simp [Pi.single_apply]
    · simp
  rw [B_eq_gen, monomialB, h]

/-- The element `X̃ k`, the product of `X k` and of the monomial `∏ l, B l ^ ε k l`, which
commute, is the generator of its vector. -/
theorem X_mul_monomialB (f : Feed I) (k : I) :
    X f k * monomialB f (f.ε k) = gen f (tildeVec f k) := by
  have h0 : (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) (Sum.elim (f.ε k) 0) = 0 := by
    rw [form_swap (doubleFeed f).torusForm_self (Sum.elim (f.ε k) 0), form_single_inr,
      expX_apply]
    simp [ε_self]
  have h1 : tildeVec f k = Pi.single (Sum.inr k) 1 + Sum.elim (f.ε k) 0 := by
    ext (l | l)
    · simp [tildeVec]
    · simp [tildeVec, Pi.single_apply]
  rw [h1, (isTwisted_gen f).map_add, h0, neg_zero, zpow_zero, Units.val_one, one_smul,
    X_eq_gen]
  rfl

/-- The quantum mutation of the double sends `B' j` to `B j` for `j ≠ k`. -/
theorem doubleMutation_B_of_ne (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) {j : I} (hj : j ≠ k) :
    doubleMutation f f' k hd hε (B f' j) = B f j := by
  have h1 : (Pi.single (Sum.inl j) 1 : I ⊕ I → ℤ) (Sum.inl k) = 0 :=
    Pi.single_eq_of_ne (fun h => hj (Sum.inl.inj h).symm) _
  have h2 : ∀ i, (Pi.single (Sum.inl j) 1 : I ⊕ I → ℤ) (Sum.inr i) = 0 := fun i =>
    Pi.single_eq_of_ne (by simp) _
  rw [B_eq_gen, B_eq_gen, doubleMutation_gen]
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero, dilogRatio_zero, inv_one, one_mul]
  rw [latticeMap_inl, if_neg hj, zero_smul, add_zero]

/-- The quantum mutation of the double sends `B' k` to
`(1 + q_k * X̃ k) * (1 + q_k * X k)⁻¹ * ((B k)⁻¹ * B⁻ k)`. -/
theorem doubleMutation_B_self (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    doubleMutation f f' k hd hε (B f' k) =
      mutationImageB f (Feed.SkewField.qRoot (doubleFeed f)) (monomialB f) (X f) k k := by
  have h1 : (Pi.single (Sum.inl k) 1 : I ⊕ I → ℤ) (Sum.inl k) = 1 := Pi.single_eq_same _ _
  have h2 : ∀ i, (Pi.single (Sum.inl k) 1 : I ⊕ I → ℤ) (Sum.inr i) = 0 := fun i =>
    Pi.single_eq_of_ne (by simp) _
  have h3 := qk_pow_smul f k 1
  simp only [pow_one] at h3
  rw [mutationImageB_self, B_eq_gen, doubleMutation_gen]
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, zero_add, dilogRatio_one]
  rw [latticeMap_inl_self, X_mul_monomialB, X_eq_gen, mutationFactorB, mul_assoc, h3, h3]
  rfl

/-- The quantum mutation of the double sends `X' k` to `(X k)⁻¹`. -/
theorem doubleMutation_X_self (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    doubleMutation f f' k hd hε (X f' k) = (X f k)⁻¹ := by
  have h1 : (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) (Sum.inl k) = 0 :=
    Pi.single_eq_of_ne (by simp) _
  have h2 : ∑ i, f.ε i k * (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) (Sum.inr i) = 0 := by
    simp [Pi.single_apply, ε_self]
  have h3 : (Pi.single (Sum.inr k) 1 + (-2 : ℤ) • Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) =
      -Pi.single (Sum.inr k) 1 := by
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [X_eq_gen, X_eq_gen, doubleMutation_gen, h1, h2, add_zero, dilogRatio_zero,
    dilogRatio_zero, inv_one, one_mul, one_mul, latticeMap_inr, coeffX_self, h3,
    (isTwisted_gen f).map_neg (doubleFeed f).torusForm_self]

/-- The generators `X k` and `X i` commute up to the power of `q_k` of exponent `-2 * ε i k`. -/
theorem gen_inr_mul_gen_inr (f : Feed I) (i k : I) :
    gen f (Pi.single (Sum.inr k) 1) * gen f (Pi.single (Sum.inr i) 1) =
      ((qk f k ^ (-(2 * f.ε i k)) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) •
        (gen f (Pi.single (Sum.inr i) 1) * gen f (Pi.single (Sum.inr k) 1)) := by
  have h := (isTwisted_gen f).mul_comm' (Pi.single (Sum.inr k) 1) (Pi.single (Sum.inr i) 1)
  rw [torusForm_single, torusForm_single, scaledSkew_inr_inr, scaledSkew_inr_inr,
    scaledSkew_antisymm f k i] at h
  rw [h, qk, ← zpow_natCast, ← zpow_mul]
  congr 3
  rw [scaledSkew]
  ring

/-- For a nonpositive entry `ε i k`, the quantum mutation of the double sends `X' i` to
`X i * ((1 + q_k X k) (1 + q_k ^ 3 X k) ⋯ (1 + q_k ^ (2 |ε i k| - 1) X k))`. -/
theorem doubleMutation_X_of_nonpos (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) {i : I} (hi : i ≠ k) (h : f.ε i k ≤ 0) :
    doubleMutation f f' k hd hε (X f' i) =
      X f i * ((List.range (f.ε i k).natAbs).map fun a : ℕ =>
        1 + (Feed.SkewField.qRoot (doubleFeed f) ^ (lcmD f / f.d k)) ^ (2 * a + 1) *
          X f k).prod := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f.ε i k = -(n : ℤ) := ⟨(f.ε i k).natAbs, by omega⟩
  have h1 : (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inl k) = 0 :=
    Pi.single_eq_of_ne (by simp) _
  have h2 : ∑ j, f.ε j k * (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inr j) = -(n : ℤ) := by
    simp [Pi.single_apply, hn]
  have h3 : coeffX f.ε k i = 0 := by
    rw [coeffX_of_ne _ hi, hn]
    exact max_eq_right (neg_nonpos.2 (Int.natCast_nonneg n))
  have hc : gen f (Pi.single (Sum.inr k) 1) * gen f (Pi.single (Sum.inr i) 1) =
      ((qk f k ^ (2 * n) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) •
        (gen f (Pi.single (Sum.inr i) 1) * gen f (Pi.single (Sum.inr k) 1)) := by
    rw [gen_inr_mul_gen_inr, hn, ← zpow_natCast]
    congr 3
    push_cast
    ring
  have hfun : (fun a : ℕ => 1 +
      (Feed.SkewField.qRoot (doubleFeed f) ^ (lcmD f / f.d k)) ^ (2 * a + 1) *
        gen f (Pi.single (Sum.inr k) 1)) =
      fun a : ℕ => 1 + ((qk f k : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ (2 * a + 1) •
        gen f (Pi.single (Sum.inr k) 1) := by
    funext a
    rw [qk_pow_smul]
  rw [X_eq_gen, X_eq_gen, X_eq_gen, doubleMutation_gen, h1, h2, add_zero, dilogRatio_zero,
    one_mul, latticeMap_inr, h3, zero_smul, add_zero, dilogRatio_neg_natCast_eq, inv_inv,
    dilogPoly_eq_prod_range, hn, Int.natAbs_neg, Int.natAbs_natCast, hfun]
  exact prod_one_add_smul_mul (qk f k) n hc

/-- For a nonnegative entry `ε i k`, the quantum mutation of the double sends `X' i` to
`X i * ((1 + q_k (X k)⁻¹) (1 + q_k ^ 3 (X k)⁻¹) ⋯ (1 + q_k ^ (2 |ε i k| - 1) (X k)⁻¹))⁻¹`. -/
theorem doubleMutation_X_of_nonneg (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) {i : I} (hi : i ≠ k) (h : 0 ≤ f.ε i k) :
    doubleMutation f f' k hd hε (X f' i) =
      X f i * (((List.range (f.ε i k).natAbs).map fun a : ℕ =>
        1 + (Feed.SkewField.qRoot (doubleFeed f) ^ (lcmD f / f.d k)) ^ (2 * a + 1) *
          (X f k)⁻¹).prod)⁻¹ := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  have h1 : (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inl k) = 0 :=
    Pi.single_eq_of_ne (by simp) _
  have h2 : ∑ j, f.ε j k * (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inr j) = (n : ℤ) := by
    simp [Pi.single_apply, hn]
  have h3 : coeffX f.ε k i = (n : ℤ) := by
    rw [coeffX_of_ne _ hi, hn]
    exact max_eq_left (Int.natCast_nonneg n)
  have hX := isTwisted_gen f
  have hne : gen f (Pi.single (Sum.inr k) 1) ≠ 0 := hX.ne_zero _
  have hc : gen f (Pi.single (Sum.inr k) 1) * gen f (Pi.single (Sum.inr i) 1) =
      (((qk f k)⁻¹ ^ (2 * n) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) •
        (gen f (Pi.single (Sum.inr i) 1) * gen f (Pi.single (Sum.inr k) 1)) := by
    rw [gen_inr_mul_gen_inr, hn, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 3
  have hs : SemiconjBy (gen f (Pi.single (Sum.inr i) 1))
      (((List.range n).map fun a : ℕ => 1 + (((qk f k)⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ (2 * a + 1) •
        gen f (Pi.single (Sum.inr k) 1)).prod)
      (dilogPoly (qk f k) (gen f (Pi.single (Sum.inr k) 1)) n) := by
    have key := prod_one_add_smul_mul (qk f k)⁻¹ n hc
    rw [inv_inv] at key
    rw [dilogPoly_eq_prod_range]
    exact key.symm
  have hsum : gen f (Pi.single (Sum.inr i) 1 + (n : ℤ) • Pi.single (Sum.inr k) 1) =
      (((qk f k)⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ (n ^ 2) •
        (gen f (Pi.single (Sum.inr i) 1) * gen f (Pi.single (Sum.inr k) 1) ^ n) := by
    rw [hX.map_add, ← zpow_natCast (gen f (Pi.single (Sum.inr k) 1)) n,
      hX.zpow (doubleFeed f).torusForm_self, map_zsmul, torusForm_single, scaledSkew_inr_inr,
      ← Units.val_pow_eq_pow_val, qk, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 3
    rw [scaledSkew, hn]
    push_cast
    ring
  have hfun : (fun a : ℕ => 1 +
      (Feed.SkewField.qRoot (doubleFeed f) ^ (lcmD f / f.d k)) ^ (2 * a + 1) *
        (gen f (Pi.single (Sum.inr k) 1))⁻¹) =
      fun a : ℕ => 1 + ((qk f k : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ (2 * a + 1) •
        (gen f (Pi.single (Sum.inr k) 1))⁻¹ := by
    funext a
    rw [qk_pow_smul]
  rw [X_eq_gen, X_eq_gen, X_eq_gen, doubleMutation_gen, h1, h2, add_zero, dilogRatio_zero,
    one_mul, latticeMap_inr, h3, dilogRatio_natCast, hn, Int.natAbs_natCast, hfun,
    inv_prod_one_add_smul_inv (qk f k) hne n, hsum, mul_smul_comm, mul_smul_comm, ← mul_assoc,
    ← mul_assoc, hs.inv_right₀.eq]

/-- The factor of the quantum mutation formula for a nonpositive entry `e`: the product
`(1 + q_k x) (1 + q_k ^ 3 x) ⋯ (1 + q_k ^ (2 |e| - 1) x)`. -/
theorem mutationFactor_of_nonpos {D : Type*} [DivisionRing D] (q x : D) {e : ℤ} (he : e ≤ 0) :
    IsQuantumXVariety.mutationFactor q x e =
      ((List.range e.natAbs).map fun a : ℕ => 1 + q ^ (2 * a + 1) * x).prod := by
  rcases he.eq_or_lt with rfl | hlt
  · simp [IsQuantumXVariety.mutationFactor]
  · have hs : e.sign = -1 := Int.sign_eq_neg_one_of_neg hlt
    have hf : ((fun a : ℕ => (1 + q ^ (2 * a - 1) * x ^ (-(-1 : ℤ))) ^ (-(-1 : ℤ))) ∘
        fun a : ℕ => 1 + a) = fun a : ℕ => 1 + q ^ (2 * a + 1) * x := by
      funext a
      have h2 : 2 * (1 + a) - 1 = 2 * a + 1 := by omega
      simp only [Function.comp_apply, neg_neg, zpow_one, h2]
    rw [IsQuantumXVariety.mutationFactor, hs, List.range'_eq_map_range, List.map_map, hf]

/-- The factor of the quantum mutation formula for a nonnegative entry `e`, when `q_k` commutes
with `x`: the inverse of the product
`(1 + q_k x⁻¹) (1 + q_k ^ 3 x⁻¹) ⋯ (1 + q_k ^ (2 |e| - 1) x⁻¹)`. -/
theorem mutationFactor_of_nonneg {D : Type*} [DivisionRing D] {q x : D} (hc : Commute q x)
    {e : ℤ} (he : 0 ≤ e) :
    IsQuantumXVariety.mutationFactor q x e =
      (((List.range e.natAbs).map fun a : ℕ => 1 + q ^ (2 * a + 1) * x⁻¹).prod)⁻¹ := by
  have hcomm : ∀ a b : ℕ, Commute (1 + q ^ (2 * a + 1) * x⁻¹) (1 + q ^ (2 * b + 1) * x⁻¹) := by
    intro a b
    have h1 : Commute (q ^ (2 * a + 1) * x⁻¹) (q ^ (2 * b + 1) * x⁻¹) :=
      (((Commute.refl q).pow_pow _ _).mul_right (hc.pow_left _).inv_right₀).mul_left
        ((hc.pow_left _).inv_right₀.symm.mul_right (Commute.refl _))
    exact ((Commute.one_left _).add_left (Commute.one_right _)).add_right
      ((Commute.one_left _).add_left h1)
  have hprod : ∀ n : ℕ, ((List.range n).map fun a : ℕ => (1 + q ^ (2 * a + 1) * x⁻¹)⁻¹).prod =
      (((List.range n).map fun a : ℕ => 1 + q ^ (2 * a + 1) * x⁻¹).prod)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcp : Commute ((List.range n).map fun a : ℕ => 1 + q ^ (2 * a + 1) * x⁻¹).prod
          (1 + q ^ (2 * n + 1) * x⁻¹) :=
        Commute.list_prod_left _ _ fun y hy => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
          exact hcomm a n
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, hcp.eq, mul_inv_rev]
  rcases he.eq_or_lt with rfl | hlt
  · simp [IsQuantumXVariety.mutationFactor]
  · have hs : e.sign = 1 := Int.sign_eq_one_of_pos hlt
    have hf : ((fun a : ℕ => (1 + q ^ (2 * a - 1) * x ^ (-(1 : ℤ))) ^ (-(1 : ℤ))) ∘
        fun a : ℕ => 1 + a) = fun a : ℕ => (1 + q ^ (2 * a + 1) * x⁻¹)⁻¹ := by
      funext a
      have h2 : 2 * (1 + a) - 1 = 2 * a + 1 := by omega
      simp only [Function.comp_apply, zpow_neg_one, h2]
    rw [IsQuantumXVariety.mutationFactor, hs, List.range'_eq_map_range, List.map_map, hf, hprod]

omit [Fintype I] [DecidableEq I] in
/-- The element `q ^ (1 / N)` of the skew field is central. -/
theorem commute_qRoot [Finite I] (f : Feed I) (x : (doubleFeed f).SkewField) :
    Commute (Feed.SkewField.qRoot (doubleFeed f)) x :=
  Algebra.commute_algebraMap_left _ _

/-- The quantum mutation of the double sends the generators `B' j` to the right-hand sides
`mutationImageB` of the formula. -/
theorem doubleMutation_B (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (j : I) :
    doubleMutation f f' k hd hε (B f' j) =
      mutationImageB f (Feed.SkewField.qRoot (doubleFeed f)) (monomialB f) (X f) k j := by
  by_cases hj : j = k
  · subst hj
    exact doubleMutation_B_self f f' j hd hε
  · rw [doubleMutation_B_of_ne f f' k hd hε hj, mutationImageB_of_ne _ _ _ _ hj,
      monomialB_single]

/-- The quantum mutation of the double sends the generators `X' j` to the right-hand sides
`Cluster.IsQuantumXVariety.mutationImage` of the formula of the quantum cluster X-variety. -/
theorem doubleMutation_X (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (j : I) :
    doubleMutation f f' k hd hε (X f' j) =
      IsQuantumXVariety.mutationImage f (Feed.SkewField.qRoot (doubleFeed f)) (X f) k j := by
  by_cases hj : j = k
  · subst hj
    rw [doubleMutation_X_self, IsQuantumXVariety.mutationImage, if_pos rfl]
  · rw [IsQuantumXVariety.mutationImage, if_neg hj]
    rcases le_total (f.ε j k) 0 with h | h
    · rw [doubleMutation_X_of_nonpos f f' k hd hε hj h, mutationFactor_of_nonpos _ _ h]
    · rw [doubleMutation_X_of_nonneg f f' k hd hε hj h,
        mutationFactor_of_nonneg ((commute_qRoot f _).pow_left _) h]

end Values

section Morphism

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial MulOpposite

omit [DecidableEq I] in
/-- The involution fixes the generators of the quantum torus algebra of the double. -/
theorem star_gen (f : Feed I) (x : I ⊕ I → ℤ) :
    Feed.SkewField.star (doubleFeed f) (gen f x) = op (gen f x) :=
  FractionField.antiHom_toFractionField_e _ _ _ _ x

omit [DecidableEq I] in
/-- The involution is semilinear over the automorphism of the Laurent polynomials that inverts
the variable. -/
theorem star_smul (f : Feed I) (r : ℚ[T;T⁻¹]) (y : (doubleFeed f).SkewField) :
    Feed.SkewField.star (doubleFeed f) (r • y) =
      ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹]) r •
        Feed.SkewField.star (doubleFeed f) y :=
  FractionField.antiHom_smul _ _ _ _ r y

omit [DecidableEq I] in
/-- The automorphism of the Laurent polynomials that inverts the variable inverts `q_k`. -/
theorem invert_qk (f : Feed I) (k : I) :
    ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹])
        ((qk f k : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = (((qk f k)⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) := by
  have h := QuantumTorus.map_val_zpow (q := laurentRoot)
    ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹]) (invert_T 1)
    ((lcmD f / f.d k : ℕ) : ℤ)
  rw [zpow_natCast, zpow_neg, zpow_natCast] at h
  exact h

/-- The images of the generators under the quantum mutation of the double are fixed by the
involution. -/
theorem star_doubleMutation_gen (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (x : I ⊕ I → ℤ) :
    Feed.SkewField.star (doubleFeed f) (doubleMutation f f' k hd hε (gen f' x)) =
      op (doubleMutation f f' k hd hε (gen f' x)) := by
  have h1 := dilogRatio_mul_eq ((isDirection_tildeVec f k).mul_comm
    (toFractionField laurentRoot (doubleFeed f).torusForm) (latticeMap f.ε k x))
  have h2 : SemiconjBy (gen f (latticeMap f.ε k x))
      (dilogRatio (qk f k)⁻¹ (gen f (Pi.single (Sum.inr k) 1))
        (expX f k (latticeMap f.ε k x)))
      (dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1))
        (expX f k (latticeMap f.ε k x))) :=
    (dilogRatio_mul_eq ((isDirection_inr f k).mul_comm
      (toFractionField laurentRoot (doubleFeed f).torusForm) (latticeMap f.ε k x))).symm
  have hcomm : Commute (gen f (tildeVec f k)) (gen f (Pi.single (Sum.inr k) 1)) := by
    have h := (isDirection_tildeVec f k).mul_comm
      (toFractionField laurentRoot (doubleFeed f).torusForm) (Pi.single (Sum.inr k) 1)
    have h0 : expT k (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) = 0 := by simp [expT_apply]
    rw [h0, mul_zero, zpow_zero, Units.val_one, one_smul] at h
    exact h.symm
  have hF := (DilogTwist.commute_ratio_ratio (q := qk f k) hcomm
    (expT k (latticeMap f.ε k x)) (expX f k (latticeMap f.ε k x))).inv_right₀
  have hs1 := map_dilogRatio_op (qk f k) _ (invert_qk f k) (Feed.SkewField.star (doubleFeed f))
    (star_smul f) (star_gen f (tildeVec f k)) (expT k (latticeMap f.ε k x))
  have hs2 := map_dilogRatio_op (qk f k) _ (invert_qk f k) (Feed.SkewField.star (doubleFeed f))
    (star_smul f) (star_gen f (Pi.single (Sum.inr k) 1)) (expX f k (latticeMap f.ε k x))
  rw [doubleMutation_gen_aux, map_mul, map_mul, map_inv₀, hs1, hs2, star_gen, ← op_inv,
    ← op_mul, ← op_mul]
  congr 1
  calc gen f (latticeMap f.ε k x) *
        (dilogRatio (qk f k)⁻¹ (gen f (Pi.single (Sum.inr k) 1))
          (expX f k (latticeMap f.ε k x)))⁻¹ *
        dilogRatio (qk f k)⁻¹ (gen f (tildeVec f k)) (expT k (latticeMap f.ε k x))
      = (dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1))
          (expX f k (latticeMap f.ε k x)))⁻¹ * (gen f (latticeMap f.ε k x) *
            dilogRatio (qk f k)⁻¹ (gen f (tildeVec f k)) (expT k (latticeMap f.ε k x))) := by
        rw [h2.inv_right₀.eq, mul_assoc]
    _ = (dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1))
          (expX f k (latticeMap f.ε k x)))⁻¹ *
          dilogRatio (qk f k) (gen f (tildeVec f k)) (expT k (latticeMap f.ε k x)) *
            gen f (latticeMap f.ε k x) := by
        rw [mul_assoc]
        exact congrArg _ h1.symm
    _ = _ := by rw [← hF.eq, mul_assoc]

/-- The quantum mutation of the double commutes with the involutions. -/
theorem star_doubleMutation (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (y : (doubleFeed f').SkewField) :
    Feed.SkewField.star (doubleFeed f) (doubleMutation f f' k hd hε y) =
      op (doubleMutation f f' k hd hε (Feed.SkewField.star (doubleFeed f') y).unop) := by
  have hT : Feed.SkewField.star (doubleFeed f)
      (doubleMutation f f' k hd hε (algebraMap ℚ[T;T⁻¹] (doubleFeed f').SkewField (T 1))) =
      op (doubleMutation f f' k hd hε
        (algebraMap ℚ[T;T⁻¹] (doubleFeed f').SkewField (T (-1)))) := by
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
    exact @LaurentSkewField.antiHom_algebraMap_T (I ⊕ I) (Fintype.ofFinite _) laurentRoot
      (Matrix.of (scaledSkew (doubleFeed f))) _ _ _ 1
  exact @LaurentSkewField.antiHom_comm (I ⊕ I) (Fintype.ofFinite _) (Classical.decEq _)
    laurentRoot (Matrix.of (scaledSkew (doubleFeed f'))) _ _ _ (I ⊕ I) (Fintype.ofFinite _)
    (Classical.decEq _) laurentRoot (Matrix.of (scaledSkew (doubleFeed f))) _ _
    (scaledSkew_antisymm (doubleFeed f'))
    (doubleMutation f f' k hd hε : (doubleFeed f').SkewField →+* (doubleFeed f).SkewField)
    (fun a => star_doubleMutation_gen f f' k hd hε _) hT y

/-- The inverse of the quantum mutation of the double commutes with the involutions. -/
theorem star_doubleMutation_symm (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (y : (doubleFeed f).SkewField) :
    Feed.SkewField.star (doubleFeed f') ((doubleMutation f f' k hd hε).symm y) =
      op ((doubleMutation f f' k hd hε).symm (Feed.SkewField.star (doubleFeed f) y).unop) := by
  have h := star_doubleMutation f f' k hd hε ((doubleMutation f f' k hd hε).symm y)
  rw [AlgEquiv.apply_symm_apply] at h
  rw [h, unop_op, AlgEquiv.symm_apply_apply, op_unop]

end Morphism

section SubtractionFree

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial DivisionRing

omit [DecidableEq I] in
/-- The element `q ^ (1 / N)` of the skew field of the double is subtraction-free. -/
theorem qRoot_mem_subtractionFree (f : Feed I) :
    Feed.SkewField.qRoot (doubleFeed f) ∈ Feed.SkewField.subtractionFree (doubleFeed f) :=
  subset_subtractionFreeClosure (Or.inr rfl)

omit [DecidableEq I] in
/-- The unit of the skew field of the double is subtraction-free. -/
theorem one_mem_subtractionFree (f : Feed I) :
    (1 : (doubleFeed f).SkewField) ∈ Feed.SkewField.subtractionFree (doubleFeed f) :=
  one_mem_subtractionFreeClosure (qRoot_mem_subtractionFree f)
    (LaurentSkewField.algebraMap_T_ne_zero 1)

omit [DecidableEq I] in
/-- The multiples of a subtraction-free element by the powers of the variable of the Laurent
polynomials are subtraction-free. -/
theorem zpow_smul_mem_subtractionFree (f : Feed I) (z : ℤ) {y : (doubleFeed f).SkewField}
    (hy : y ∈ Feed.SkewField.subtractionFree (doubleFeed f)) :
    ((laurentRoot ^ z : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) • y ∈
      Feed.SkewField.subtractionFree (doubleFeed f) := by
  let g : ℚ[T;T⁻¹] →* (doubleFeed f).SkewField :=
    (algebraMap ℚ[T;T⁻¹] (doubleFeed f).SkewField : ℚ[T;T⁻¹] →+* (doubleFeed f).SkewField)
  have h : Units.map g (laurentRoot ^ z) = Units.map g laurentRoot ^ z :=
    map_zpow (Units.map g) laurentRoot z
  have h' : algebraMap ℚ[T;T⁻¹] (doubleFeed f).SkewField
      ((laurentRoot ^ z : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = Feed.SkewField.qRoot (doubleFeed f) ^ z := by
    have h2 := congrArg Units.val h
    rw [Units.val_zpow_eq_zpow_val] at h2
    exact h2
  rw [Algebra.smul_def, h']
  exact mul_mem_subtractionFreeClosure (zpow_mem_subtractionFreeClosure
    (qRoot_mem_subtractionFree f) (LaurentSkewField.algebraMap_T_ne_zero 1) z) hy

/-- The generators of the quantum torus algebra of the double, for all vectors of the lattice,
are subtraction-free: they are products of powers of the generators `B k`, `X k` and of
`q ^ (1 / N)`. -/
theorem gen_mem_subtractionFree (f : Feed I) (x : I ⊕ I → ℤ) :
    gen f x ∈ Feed.SkewField.subtractionFree (doubleFeed f) := by
  have hX := isTwisted_gen f
  let H : AddSubgroup (I ⊕ I → ℤ) :=
    { carrier := {x | gen f x ∈ Feed.SkewField.subtractionFree (doubleFeed f)}
      zero_mem' := by
        change gen f 0 ∈ Feed.SkewField.subtractionFree (doubleFeed f)
        rw [hX.map_zero]
        exact one_mem_subtractionFree f
      add_mem' := fun {a b} ha hb => by
        change gen f (a + b) ∈ Feed.SkewField.subtractionFree (doubleFeed f)
        rw [hX.map_add]
        exact zpow_smul_mem_subtractionFree f _ (mul_mem_subtractionFreeClosure ha hb)
      neg_mem' := fun {a} ha => by
        change gen f (-a) ∈ Feed.SkewField.subtractionFree (doubleFeed f)
        rw [hX.map_neg (doubleFeed f).torusForm_self]
        exact inv_mem_subtractionFreeClosure ha }
  have hs : ∀ a : I ⊕ I, (Pi.single a 1 : I ⊕ I → ℤ) ∈ H := fun a => by
    have h : gen f (Pi.single a 1) = Feed.SkewField.X (doubleFeed f) a := by
      unfold Feed.SkewField.X gen
      congr!
    change gen f (Pi.single a 1) ∈ Feed.SkewField.subtractionFree (doubleFeed f)
    rw [h]
    exact subset_subtractionFreeClosure (Or.inl ⟨a, rfl⟩)
  have hx : x = ∑ a, x a • (Pi.single a 1 : I ⊕ I → ℤ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact H.sum_mem fun a _ => H.zsmul_mem (hs a) _

omit [DecidableEq I] in
/-- The dilogarithm ratios, of parameter `q_k`, of a subtraction-free element are
subtraction-free. -/
theorem dilogRatio_mem_subtractionFree (f : Feed I) (k : I) {y : (doubleFeed f).SkewField}
    (hy : y ∈ Feed.SkewField.subtractionFree (doubleFeed f)) (s : ℤ) :
    dilogRatio (qk f k) y s ∈ Feed.SkewField.subtractionFree (doubleFeed f) := by
  have hpoly : ∀ (y : (doubleFeed f).SkewField),
      y ∈ Feed.SkewField.subtractionFree (doubleFeed f) → ∀ n : ℕ,
        dilogPoly (qk f k) y n ∈ Feed.SkewField.subtractionFree (doubleFeed f) := by
    intro y hy n
    induction n with
    | zero => exact one_mem_subtractionFree f
    | succ n ih =>
      rw [dilogPoly_succ]
      refine mul_mem_subtractionFreeClosure ih
        (add_mem_subtractionFreeClosure (one_mem_subtractionFree f) ?_)
      rw [qk, ← zpow_natCast, ← zpow_mul]
      exact zpow_smul_mem_subtractionFree f _ hy
  unfold dilogRatio
  split_ifs
  · exact hpoly y hy _
  · refine inv_mem_subtractionFreeClosure (hpoly _ ?_ _)
    rw [qk, ← zpow_natCast, ← zpow_mul]
    exact zpow_smul_mem_subtractionFree f _ hy

/-- The quantum mutation of the double is subtraction-free. -/
theorem mapsTo_doubleMutation (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    Set.MapsTo (doubleMutation f f' k hd hε) (Feed.SkewField.subtractionFree (doubleFeed f'))
      (Feed.SkewField.subtractionFree (doubleFeed f)) := by
  refine mapsTo_subtractionFreeClosure
    (doubleMutation f f' k hd hε : (doubleFeed f').SkewField →+* (doubleFeed f).SkewField) ?_
  rintro _ (⟨a, rfl⟩ | rfl)
  · have h : Feed.SkewField.X (doubleFeed f') a = gen f' (Pi.single a 1) := by
      unfold Feed.SkewField.X gen
      congr!
    change doubleMutation f f' k hd hε (Feed.SkewField.X (doubleFeed f') a) ∈ _
    rw [h, doubleMutation_gen_aux]
    exact mul_mem_subtractionFreeClosure
      (dilogRatio_mem_subtractionFree f k (gen_mem_subtractionFree f _) _)
      (mul_mem_subtractionFreeClosure (inv_mem_subtractionFreeClosure
        (dilogRatio_mem_subtractionFree f k (gen_mem_subtractionFree f _) _))
        (gen_mem_subtractionFree f _))
  · change doubleMutation f f' k hd hε (Feed.SkewField.qRoot (doubleFeed f')) ∈ _
    rw [doubleMutation_qRoot]
    exact qRoot_mem_subtractionFree f

/-- The quantum mutation of the double on the generator of the image of a vector under the
monomial part, which is an involution. -/
theorem doubleMutation_gen_latticeMap (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (v : I ⊕ I → ℤ) :
    doubleMutation f f' k hd hε (gen f' (latticeMap f.ε k v)) =
      dilogRatio (qk f k) (gen f (tildeVec f k)) (expT k v) *
        ((dilogRatio (qk f k) (gen f (Pi.single (Sum.inr k) 1)) (expX f k v))⁻¹ * gen f v) := by
  have h : latticeMap f.ε k (latticeMap f.ε k v) = v := latticeFun_latticeFun f.ε k v
  rw [doubleMutation_gen_aux, h]

/-- The values of the inverse of the quantum mutation of the double on the generators. -/
theorem doubleMutation_symm_gen (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (x : I ⊕ I → ℤ) :
    (doubleMutation f f' k hd hε).symm (gen f x) =
      dilogRatio (qk f k) (gen f' (latticeMap f.ε k (Pi.single (Sum.inr k) 1))) (expX f k x) *
        ((dilogRatio (qk f k) (gen f' (latticeMap f.ε k (tildeVec f k))) (expT k x))⁻¹ *
          gen f' (latticeMap f.ε k x)) := by
  have hmap : ∀ y s, doubleMutation f f' k hd hε (dilogRatio (qk f k) y s) =
      dilogRatio (qk f k) (doubleMutation f f' k hd hε y) s := fun y s =>
    DilogTwist.map_ratio (doubleMutation f f' k hd hε).toAlgHom (qk f k) y s
  have hk : doubleMutation f f' k hd hε (gen f' (latticeMap f.ε k (Pi.single (Sum.inr k) 1))) =
      gen f (Pi.single (Sum.inr k) 1) := by
    have h1 : expT k (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) = 0 := by simp [expT_apply]
    have h2 : expX f k (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) = 0 := (isDirection_inr f k).1
    rw [doubleMutation_gen_latticeMap, h1, h2, dilogRatio_zero, dilogRatio_zero, inv_one,
      one_mul, one_mul]
  have ht : doubleMutation f f' k hd hε (gen f' (latticeMap f.ε k (tildeVec f k))) =
      gen f (tildeVec f k) := by
    have h1 : expT k (tildeVec f k) = 0 := (isDirection_tildeVec f k).1
    have h2 : expX f k (tildeVec f k) = 0 := by
      simp [expX_apply, tildeVec, Pi.single_apply, ε_self]
    rw [doubleMutation_gen_latticeMap, h1, h2, dilogRatio_zero, dilogRatio_zero, inv_one,
      one_mul, one_mul]
  rw [AlgEquiv.symm_apply_eq, map_mul, map_mul, map_inv₀, hmap, hmap, hk, ht,
    doubleMutation_gen_latticeMap, inv_mul_cancel_left₀
      (dilogRatio_ne_zero (dilogFactor_gen_ne_zero f _ (tildeVec_ne_zero f k)) _),
    mul_inv_cancel_left₀
      (dilogRatio_ne_zero (dilogFactor_gen_ne_zero f _ (single_ne_zero _)) _)]

/-- The inverse of the quantum mutation of the double is subtraction-free. -/
theorem mapsTo_doubleMutation_symm (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    Set.MapsTo (doubleMutation f f' k hd hε).symm
      (Feed.SkewField.subtractionFree (doubleFeed f))
      (Feed.SkewField.subtractionFree (doubleFeed f')) := by
  have hq : qk f' k = qk f k := by
    unfold qk lcmD
    simp only [hd]
  refine mapsTo_subtractionFreeClosure ((doubleMutation f f' k hd hε).symm :
    (doubleFeed f).SkewField →+* (doubleFeed f').SkewField) ?_
  rintro _ (⟨a, rfl⟩ | rfl)
  · have h : Feed.SkewField.X (doubleFeed f) a = gen f (Pi.single a 1) := by
      unfold Feed.SkewField.X gen
      congr!
    change (doubleMutation f f' k hd hε).symm (Feed.SkewField.X (doubleFeed f) a) ∈ _
    rw [h, doubleMutation_symm_gen, ← hq]
    exact mul_mem_subtractionFreeClosure
      (dilogRatio_mem_subtractionFree f' k (gen_mem_subtractionFree f' _) _)
      (mul_mem_subtractionFreeClosure (inv_mem_subtractionFreeClosure
        (dilogRatio_mem_subtractionFree f' k (gen_mem_subtractionFree f' _) _))
        (gen_mem_subtractionFree f' _))
  · change (doubleMutation f f' k hd hε).symm (Feed.SkewField.qRoot (doubleFeed f)) ∈ _
    have h : (doubleMutation f f' k hd hε).symm (Feed.SkewField.qRoot (doubleFeed f)) =
        Feed.SkewField.qRoot (doubleFeed f') := (doubleMutation f f' k hd hε).symm.commutes (T 1)
    rw [h]
    exact qRoot_mem_subtractionFree f'

end SubtractionFree

section Monomials

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

/-- The form of the double vanishes on the vectors of the monomials in the generators `B l`. -/
theorem form_elim_elim (f : Feed I) (a b : I → ℤ) :
    (doubleFeed f).torusForm (Sum.elim a 0) (Sum.elim b 0) = 0 := by
  have hs : ∀ c : I → ℤ, (Sum.elim c 0 : I ⊕ I → ℤ) = ∑ l, c l • Pi.single (Sum.inl l) 1 := by
    intro c
    ext (l | l)
    · simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply]
  rw [hs a, hs b]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    torusForm_single, scaledSkew_inl_inl, smul_zero, Finset.sum_const_zero]

omit [DecidableEq I] in
/-- The monomial with all exponents zero is the unit. -/
theorem monomialB_zero (f : Feed I) : monomialB f 0 = 1 := by
  have h : (Sum.elim (0 : I → ℤ) 0 : I ⊕ I → ℤ) = 0 := by
    ext (l | l) <;> rfl
  rw [monomialB, h]
  exact (isTwisted_gen f).map_zero

/-- The monomials in the generators `B l` multiply by adding the exponents. -/
theorem monomialB_add (f : Feed I) (a b : I → ℤ) :
    monomialB f (a + b) = monomialB f a * monomialB f b := by
  have h : (Sum.elim (a + b) 0 : I ⊕ I → ℤ) = Sum.elim a 0 + Sum.elim b 0 := by
    ext (l | l) <;> simp
  have h1 := (isTwisted_gen f).map_add (Sum.elim a 0) (Sum.elim b 0)
  rw [form_elim_elim, neg_zero, zpow_zero, Units.val_one, one_smul] at h1
  rw [monomialB, h]
  exact h1

omit [DecidableEq I] in
/-- The monomial with the opposite exponents is the inverse. -/
theorem monomialB_neg (f : Feed I) (a : I → ℤ) : monomialB f (-a) = (monomialB f a)⁻¹ := by
  have h : (Sum.elim (-a) 0 : I ⊕ I → ℤ) = -Sum.elim a 0 := by
    ext (l | l) <;> simp
  rw [monomialB, h]
  exact (isTwisted_gen f).map_neg (doubleFeed f).torusForm_self _

omit [DecidableEq I] in
/-- The monomial with the exponents multiplied by an integer is the power. -/
theorem monomialB_zsmul (f : Feed I) (m : ℤ) (a : I → ℤ) :
    monomialB f (m • a) = monomialB f a ^ m := by
  have h : (Sum.elim (m • a) 0 : I ⊕ I → ℤ) = m • Sum.elim a 0 := by
    ext (l | l) <;> simp
  rw [monomialB, h]
  exact ((isTwisted_gen f).zpow (doubleFeed f).torusForm_self _ m).symm

omit [DecidableEq I] in
/-- Distinct exponents give distinct monomials. -/
theorem monomialB_injective (f : Feed I) : Function.Injective (monomialB f) := by
  intro a b h
  have h1 : (Sum.elim a 0 : I ⊕ I → ℤ) = Sum.elim b 0 := gen_injective f h
  funext l
  exact congrFun h1 (Sum.inl l)

end Monomials

section Relabelling

variable {I J : Type} [Finite I] [Finite J]

/-- An isomorphism of feeds gives a morphism of `QTor*` between the quantum torus algebras of
the doubles: a bijection `σ` of the index sets that carries the matrix and the multipliers of
the feed `i` to those of the feed `j` induces a morphism from the algebra of the double of `j`
to that of the double of `i` that fixes `q ^ (1 / N)` and sends the generators `B (σ a)` and
`X (σ a)` to `B a` and `X a`. -/
theorem exists_hom_relabel (i : Feed I) (j : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, j.ε (σ a) (σ b) = i.ε a b) (hd : ∀ a, j.d (σ a) = i.d a) :
    ∃ φ : QuantumTorusCat.of (doubleFeed j) ⟶ QuantumTorusCat.of (doubleFeed i),
      TorusHom.toRingHom φ (Feed.SkewField.qRoot (doubleFeed j)) =
          Feed.SkewField.qRoot (doubleFeed i) ∧
        (∀ a, TorusHom.toRingHom φ (B j (σ a)) = B i a) ∧
        ∀ a, TorusHom.toRingHom φ (X j (σ a)) = X i a := by
  classical
  obtain ⟨φ, hq, hφ⟩ := QuantumTorusCat.exists_hom_relabel (doubleFeed i) (doubleFeed j)
    (Equiv.sumCongr σ σ)
    (by
      rintro (a | a) (b | b)
      · simp [doubleFeed]
      · simp [doubleFeed, Matrix.one_apply, σ.injective.eq_iff]
      · simp [doubleFeed, Matrix.one_apply, σ.injective.eq_iff]
      · simpa [doubleFeed] using hε a b)
    (by
      rintro (a | a)
      · simpa [doubleFeed] using hd a
      · simpa [doubleFeed] using hd a)
  exact ⟨φ, hq, fun a => hφ (Sum.inl a), fun a => hφ (Sum.inr a)⟩

end Relabelling

end IsQuantumDouble

end Cluster

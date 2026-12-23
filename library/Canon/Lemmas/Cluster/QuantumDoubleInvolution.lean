import Canon.Lemmas.Cluster.QuantumDouble

/-!
# The quantum mutation of the double is an involution

For feeds `f` and `f'` that are mutations of each other in a direction `k`, the quantum mutations
of the double `Cluster.IsQuantumDouble.doubleMutation f f' k` and
`Cluster.IsQuantumDouble.doubleMutation f' f k` are inverse to each other.

The monomial parts of the two mutations compose to the map
`x ↦ x + s x • e k - t x • ṽ k` of the lattice, for the functionals `s = expX f k` and
`t = expT k` of the two dilogarithm twists and the vectors `e k` of `X k` and `ṽ k` of `X̃ k`,
while the twists of the second mutation are carried by the first to the twists in the opposite
directions; the ratios of dilogarithms of `x` and of `x⁻¹` at opposite indices multiply to a
monomial, `Skein.DilogTwist.ratio_inv_neg_mul_ratio`, which cancels the shift of the lattice.

## Main results

* `Cluster.IsQuantumDouble.latticeMap_latticeMap`: the composite of the two monomial parts.
* `Cluster.IsQuantumDouble.doubleMutation_doubleMutation`: the two quantum mutations of the
  double compose to the identity.
* `Cluster.IsQuantumDouble.doubleMutation_symm`: the inverse of the quantum mutation of the
  double is the quantum mutation of the double of the mutated feed in the same direction.
-/

noncomputable section

namespace Cluster

namespace IsQuantumDouble

open Feed Feed.QuantumTorus

section Lattice

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The entries of the column of the direction change sign under mutation. -/
theorem matrixMutation_apply_right (ε : Matrix I I ℤ) (k i : I) :
    matrixMutation id ε k i k = -ε i k := by
  simp [matrixMutation]

omit [Fintype I] in
/-- The entries of the row of the direction change sign under mutation. -/
theorem matrixMutation_apply_left (ε : Matrix I I ℤ) (k l : I) :
    matrixMutation id ε k k l = -ε k l := by
  simp [matrixMutation]

/-- The entries of the monomial part at the generators `B`. -/
theorem latticeMap_apply_inl (ε : Matrix I I ℤ) (k : I) (x : I ⊕ I → ℤ) (j : I) :
    latticeMap ε k x (Sum.inl j) = x (Sum.inl j) + x (Sum.inl k) * coeffB ε k j := by
  change latticeFun ε k x (Sum.inl j) = _
  simp [latticeFun]

/-- The entries of the monomial part at the generators `X`. -/
theorem latticeMap_apply_inr (ε : Matrix I I ℤ) (k : I) (x : I ⊕ I → ℤ) (j : I) :
    latticeMap ε k x (Sum.inr j) =
      x (Sum.inr j) + if j = k then ∑ i, coeffX ε k i * x (Sum.inr i) else 0 := by
  change latticeFun ε k x (Sum.inr j) = _
  by_cases hj : j = k
  · subst hj
    simp [latticeFun]
  · simp [latticeFun, hj]

/-- The monomial part sends the vector `e k` of the direction to its opposite. -/
theorem latticeMap_single_inr_self (ε : Matrix I I ℤ) (k : I) :
    latticeMap ε k (Pi.single (Sum.inr k) 1) = -Pi.single (Sum.inr k) 1 := by
  rw [latticeMap_inr, coeffX_self]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- The monomial part sends the vector of `X̃ k` of the mutated feed to the opposite of the
vector of `X̃ k`. -/
theorem latticeMap_tildeVec (f f' : Feed I) (k : I) (hε : f'.ε = matrixMutation id f.ε k) :
    latticeMap f.ε k (tildeVec f' k) = -tildeVec f k := by
  ext (j | j)
  · rw [latticeMap_apply_inl]
    simp only [tildeVec, Sum.elim_inl, Pi.neg_apply, hε, matrixMutation_apply_left, ε_self,
      neg_zero, zero_mul, add_zero]
  · rw [latticeMap_apply_inr]
    by_cases hj : j = k
    · subst hj
      have h : ∑ i, coeffX f.ε j i * (Pi.single j 1 : I → ℤ) i = -2 := by
        simp [Pi.single_apply, coeffX_self]
      simp only [tildeVec, Sum.elim_inr, Pi.neg_apply, if_true, h, Pi.single_eq_same]
      norm_num
    · simp [tildeVec, hj]

/-- The monomial parts of the mutations of a feed and of the mutated feed in the same direction
`k` compose to the shift by multiples of the vectors `e k` of `X k` and `ṽ k` of `X̃ k`, with
the functionals of the two dilogarithm twists as coefficients. -/
theorem latticeMap_latticeMap (f f' : Feed I) (k : I) (hε : f'.ε = matrixMutation id f.ε k)
    (x : I ⊕ I → ℤ) :
    latticeMap f.ε k (latticeMap f'.ε k x) =
      x + expX f k x • Pi.single (Sum.inr k) 1 - expT k x • tildeVec f k := by
  have hB : ∀ j, coeffB f'.ε k j - coeffB f.ε k j = f.ε k j := by
    intro j
    by_cases hj : j = k
    · subst hj
      rw [coeffB_self, coeffB_self, ε_self]
      norm_num
    · rw [coeffB_of_ne _ hj, coeffB_of_ne _ hj, hε, matrixMutation_apply_left, neg_neg]
      rcases le_total 0 (f.ε k j) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hX : ∀ i, coeffX f.ε k i - coeffX f'.ε k i = f.ε i k := by
    intro i
    by_cases hi : i = k
    · subst hi
      rw [coeffX_self, coeffX_self, ε_self]
      norm_num
    · rw [coeffX_of_ne _ hi, coeffX_of_ne _ hi, hε, matrixMutation_apply_right]
      rcases le_total 0 (f.ε i k) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  ext (j | j)
  · rw [latticeMap_apply_inl, latticeMap_apply_inl, latticeMap_apply_inl, coeffB_self]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, expT_apply, tildeVec,
      Sum.elim_inl, Pi.single_apply, reduceCtorEq, if_false, mul_zero, add_zero]
    linear_combination x (Sum.inl k) * hB j
  · rw [latticeMap_apply_inr]
    by_cases hj : j = k
    · subst hj
      have h1 : ∑ i, coeffX f.ε j i * latticeMap f'.ε j x (Sum.inr i) =
          ∑ i, coeffX f.ε j i * x (Sum.inr i) - 2 * ∑ i, coeffX f'.ε j i * x (Sum.inr i) := by
        simp only [latticeMap_apply_inr, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, coeffX_self]
        ring
      have h2 : ∑ i, coeffX f.ε j i * x (Sum.inr i) - ∑ i, coeffX f'.ε j i * x (Sum.inr i) =
          ∑ i, f.ε i j * x (Sum.inr i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← hX i]; ring
      rw [if_pos rfl, h1, latticeMap_apply_inr, if_pos rfl]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, expT_apply, expX_apply,
        tildeVec, Sum.elim_inr, Pi.single_eq_same, mul_one]
      linear_combination h2
    · rw [if_neg hj, add_zero, latticeMap_apply_inr, if_neg hj, add_zero]
      simp [tildeVec, hj]

end Lattice

section Ratio

open Skein

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- The inverse of the multiple of an element of a division algebra by a unit scalar. -/
theorem inv_units_smul (u : Kˣ) (y : D) : ((u : K) • y)⁻¹ = ((u⁻¹ : Kˣ) : K) • y⁻¹ := by
  by_cases hy : y = 0
  · simp [hy]
  · refine inv_eq_of_mul_eq_one_left ?_
    rw [smul_mul_smul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      inv_mul_cancel₀ hy]

/-- The dilogarithm ratios of two commuting elements `U`, `V` and of their inverses at opposite
indices cancel up to a monomial:
`F_{-s}(U⁻¹) * F_{-c}(V⁻¹)⁻¹ * F_s(U) * F_c(V)⁻¹ = q ^ (s² - c²) • U ^ s * V ^ (-c)`. -/
theorem dilogRatio_inv_cancel {q : Kˣ} {U V : D} (hU0 : U ≠ 0)
    (hU : ∀ a : ℤ, dilogFactor q U a ≠ 0) (hV0 : V ≠ 0) (hV : ∀ a : ℤ, dilogFactor q V a ≠ 0)
    (hc : Commute U V) (s c : ℤ) (G : D) :
    dilogRatio q U⁻¹ (-s) * ((dilogRatio q V⁻¹ (-c))⁻¹ *
        (dilogRatio q U s * ((dilogRatio q V c)⁻¹ * G))) =
      ((q ^ (s * s - c * c) : Kˣ) : K) • (U ^ s * (V ^ (-c) * G)) := by
  have h1 := DilogTwist.ratio_inv_neg_mul_ratio hU0 hU s
  have h2 := DilogTwist.ratio_inv_neg_mul_ratio hV0 hV c
  have c1 : Commute (dilogRatio q U s) (dilogRatio q V⁻¹ (-c))⁻¹ :=
    (DilogTwist.commute_ratio_ratio hc.inv_right₀ s (-c)).inv_right₀
  have c2 : Commute (dilogRatio q V⁻¹ (-c)) (dilogRatio q V c) :=
    DilogTwist.commute_ratio_ratio (Commute.refl V).inv_left₀ (-c) c
  rw [← mul_assoc (dilogRatio q V⁻¹ (-c))⁻¹ (dilogRatio q U s), ← c1.eq,
    mul_assoc (dilogRatio q U s), ← mul_assoc (dilogRatio q U⁻¹ (-s)),
    ← mul_assoc (dilogRatio q V⁻¹ (-c))⁻¹, ← mul_inv_rev, ← c2.eq, h1, h2, inv_units_smul,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_neg,
    ← zpow_add, ← zpow_neg, sub_eq_add_neg]

end Ratio

section Involution

variable {I : Type*} [Fintype I] [DecidableEq I]

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

omit [DecidableEq I] in
/-- The parameter `q_k` of a feed with the same multipliers. -/
theorem qk_congr {f f' : Feed I} (hd : f'.d = f.d) (k : I) : qk f' k = qk f k := by
  unfold qk lcmD
  simp only [hd]

/-- The form of the double with the basis vector `e k` in the first argument. -/
theorem form_single_inr_left (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm (Pi.single (Sum.inr k) 1) x =
      -(((lcmD f / f.d k : ℕ) : ℤ) * expX f k x) := by
  rw [form_swap (doubleFeed f).torusForm_self x, form_single_inr]

/-- The form of the double with the vector of `X̃ k` in the first argument. -/
theorem form_tildeVec_left (f : Feed I) (k : I) (x : I ⊕ I → ℤ) :
    (doubleFeed f).torusForm (tildeVec f k) x = -(((lcmD f / f.d k : ℕ) : ℤ) * expT k x) := by
  rw [form_swap (doubleFeed f).torusForm_self x, form_tildeVec]

/-- The functional of the first twist vanishes on the vector of `X̃ k`. -/
theorem expX_tildeVec (f : Feed I) (k : I) : expX f k (tildeVec f k) = 0 := by
  simp [expX_apply, tildeVec, Pi.single_apply, ε_self]

omit [Fintype I] in
/-- The functional of the second twist vanishes on the basis vector `e k`. -/
theorem expT_single_inr (k : I) : expT k (Pi.single (Sum.inr k) 1 : I ⊕ I → ℤ) = 0 := by
  simp [expT_apply]

/-- The generators `X k` and `X̃ k` of the two twists commute. -/
theorem commute_gen_tildeVec_gen_inr (f : Feed I) (k : I) :
    Commute (gen f (tildeVec f k)) (gen f (Pi.single (Sum.inr k) 1)) := by
  have h := (isTwisted_gen f).mul_comm' (tildeVec f k) (Pi.single (Sum.inr k) 1)
  rw [form_tildeVec_left, form_single_inr_left, expT_single_inr, expX_tildeVec, mul_zero,
    neg_zero, sub_zero, zpow_zero, Units.val_one, one_smul] at h
  exact h

/-- The quantum mutation of the double sends the generator `X̃' k` of the mutated feed to the
inverse of `X̃ k`. -/
theorem doubleMutation_gen_tildeVec (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    doubleMutation f f' k hd hε (gen f' (tildeVec f' k)) = (gen f (tildeVec f k))⁻¹ := by
  have h1 : tildeVec f' k (Sum.inl k) = 0 := by simp [tildeVec, ε_self]
  have h2 : ∑ i, f.ε i k * tildeVec f' k (Sum.inr i) = 0 := by
    simp [tildeVec, Pi.single_apply, ε_self]
  rw [doubleMutation_gen, h1, h2, add_zero, dilogRatio_zero, dilogRatio_zero, inv_one, one_mul,
    one_mul, latticeMap_tildeVec f f' k hε, (isTwisted_gen f).map_neg (doubleFeed f).torusForm_self]

/-- The quantum mutation of the double sends the generator `X' k` of the mutated feed to the
inverse of `X k`. -/
theorem doubleMutation_gen_inr_self (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) :
    doubleMutation f f' k hd hε (gen f' (Pi.single (Sum.inr k) 1)) =
      (gen f (Pi.single (Sum.inr k) 1))⁻¹ := by
  rw [← X_eq_gen, ← X_eq_gen, doubleMutation_X_self]

/-- The quantum mutations of the double of a feed and of the mutated feed in the same direction
compose to the identity on the generators of the quantum torus algebra. -/
theorem doubleMutation_doubleMutation_gen (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (hd' : f.d = f'.d)
    (hε' : f.ε = matrixMutation id f'.ε k) (x : I ⊕ I → ℤ) :
    doubleMutation f f' k hd hε (doubleMutation f' f k hd' hε' (gen f x)) = gen f x := by
  have hq : qk f' k = qk f k := qk_congr hd k
  have hω := (doubleFeed f).torusForm_self
  have hT := isTwisted_gen f
  have hmap : ∀ y s, doubleMutation f f' k hd hε (dilogRatio (qk f k) y s) =
      dilogRatio (qk f k) (doubleMutation f f' k hd hε y) s := fun y s =>
    DilogTwist.map_ratio (doubleMutation f f' k hd hε).toAlgHom (qk f k) y s
  -- the exponents of the twists of the mutated feed
  have e1 : x (Sum.inl k) = -expT k x := by rw [expT_apply, neg_neg]
  have e2 : ∑ i, f'.ε i k * x (Sum.inr i) + x (Sum.inl k) = -expX f k x := by
    rw [expX_apply, neg_sub, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hε, matrixMutation_apply_right, neg_mul]
  -- the image of the shifted vector under the two functionals
  set y : I ⊕ I → ℤ := x + expX f k x • Pi.single (Sum.inr k) 1 - expT k x • tildeVec f k
    with hy
  have e3 : expT k y = expT k x := by
    rw [hy, map_sub, map_add, map_zsmul, map_zsmul, expT_single_inr,
      (isDirection_tildeVec f k).1, smul_zero, smul_zero, add_zero, sub_zero]
  have e4 : expX f k y = expX f k x := by
    rw [hy, map_sub, map_add, map_zsmul, map_zsmul, (isDirection_inr f k).1, expX_tildeVec,
      smul_zero, smul_zero, add_zero, sub_zero]
  rw [doubleMutation_gen f' f k hd' hε' x, hq, map_mul, map_mul, map_inv₀, hmap, hmap,
    doubleMutation_gen_tildeVec, doubleMutation_gen_inr_self, doubleMutation_gen_aux,
    latticeMap_latticeMap f f' k hε x, ← hy, e2, e1, e3, e4,
    dilogRatio_inv_cancel (hT.ne_zero _) (dilogFactor_gen_ne_zero f _ (tildeVec_ne_zero f k))
      (hT.ne_zero _) (dilogFactor_gen_ne_zero f _ (single_ne_zero _))
      (commute_gen_tildeVec_gen_inr f k)]
  have hv : expT k x • tildeVec f k + (-expX f k x • Pi.single (Sum.inr k) 1 + y) = x := by
    rw [hy]
    ext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hexp : ((lcmD f / f.d k : ℕ) : ℤ) * (expT k x * expT k x - expX f k x * expX f k x) +
      (doubleFeed f).torusForm (-expX f k x • Pi.single (Sum.inr k) 1) y +
      (doubleFeed f).torusForm (expT k x • tildeVec f k)
        (-expX f k x • Pi.single (Sum.inr k) 1 + y) = 0 := by
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
      form_single_inr_left, form_tildeVec_left, map_add, map_zsmul, expT_single_inr, e3, e4,
      smul_zero, zero_add]
    simp only [smul_eq_mul]
    ring
  rw [hT.zpow hω, hT.zpow hω, hT.mul, mul_smul_comm, hT.mul, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, hv, qk, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add,
    hexp, zpow_zero, Units.val_one, one_smul]

/-- The quantum mutations of the double of a feed and of the mutated feed in the same direction
compose to the identity: the quantum mutation of the double is an involution. -/
theorem doubleMutation_doubleMutation (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (hd' : f.d = f'.d)
    (hε' : f.ε = matrixMutation id f'.ε k) (y : (doubleFeed f).SkewField) :
    doubleMutation f f' k hd hε (doubleMutation f' f k hd' hε' y) = y := by
  have h : (doubleMutation f f' k hd hε).toAlgHom.comp (doubleMutation f' f k hd' hε').toAlgHom =
      AlgHom.id ℚ[T;T⁻¹] (doubleFeed f).SkewField :=
    FractionField.algHom_ext_e fun a => doubleMutation_doubleMutation_gen f f' k hd hε hd' hε' a
  exact DFunLike.congr_fun h y

/-- The inverse of the quantum mutation of the double is the quantum mutation of the double of
the mutated feed in the same direction. -/
theorem doubleMutation_symm (f f' : Feed I) (k : I) (hd : f'.d = f.d)
    (hε : f'.ε = matrixMutation id f.ε k) (hd' : f.d = f'.d)
    (hε' : f.ε = matrixMutation id f'.ε k) :
    (doubleMutation f f' k hd hε).symm = doubleMutation f' f k hd' hε' := by
  ext y
  rw [AlgEquiv.symm_apply_eq, doubleMutation_doubleMutation]

end Involution

end IsQuantumDouble

end Cluster

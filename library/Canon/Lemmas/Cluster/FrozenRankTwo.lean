import Canon.Skein.Cluster.FockGoncharov.Seed

/-!
# A seed of rank two with a frozen index

The seed `frozenB2` has index set `{0, 1}`, exchange matrix `ε = !![0, 2; -1, 0]`, multipliers
`d = (1, 2)`, and the index `1` frozen.  Only the index `0` can be mutated and no seed
isomorphism can exchange the two indices, so the multiplier at the index that is not frozen is
the same for all the seeds that mutations and seed isomorphisms join to it: it is `1` for the
seed and for its chiral dual, and `D / d = 2` for its transpose and for its Langlands dual.
The seed `allFrozenB2` is the same seed with both indices frozen.
-/

namespace ClusterEnsemble

/-- The seed with `ε = !![0, 2; -1, 0]`, multipliers `d = (1, 2)` and the index `1` frozen. -/
def frozenB2 : Seed (Fin 2) where
  frozen := {1}
  ε := !![0, 2; -1, 0]
  ε_int i j _ := ⟨(!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := ![1, 2]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The index `0` of the seed `frozenB2` is not frozen. -/
theorem zero_notMem_frozen_frozenB2 : (0 : Fin 2) ∉ frozenB2.frozen := by
  show (0 : Fin 2) ∉ ({1} : Set (Fin 2))
  simp

/-- A family of integers on the two indices that has the value `m` at the index `0` has the value
`m` at every index that is not frozen in `frozenB2`. -/
theorem forall_d_frozenB2 (m : ℤ) (d : Fin 2 → ℤ) (h0 : d 0 = m) (a : Fin 2)
    (ha : a ∉ ({1} : Set (Fin 2))) : d a = m := by
  fin_cases a
  · exact h0
  · exact absurd rfl ha

/-- The least common multiple of the multipliers of the seed `frozenB2` is `2`. -/
theorem lcm_d_frozenB2 : Finset.univ.lcm frozenB2.d = 2 := by
  show Finset.univ.lcm ![(1 : ℤ), 2] = 2
  decide

/-- The multiplier of `frozenB2` at the index that is not frozen is `1`. -/
theorem d_frozenB2_zero : frozenB2.d 0 = 1 := rfl

/-- The multiplier of the Langlands dual of `frozenB2` at the index that is not frozen is
`D / d_0 = 2`. -/
theorem d_langlandsDual_frozenB2_zero : frozenB2.langlandsDual.d 0 = 2 := by
  show Finset.univ.lcm frozenB2.d / frozenB2.d 0 = 2
  rw [lcm_d_frozenB2, d_frozenB2_zero]
  rfl

/-- The multiplier of the transpose of `frozenB2` at the index that is not frozen is `2`. -/
theorem d_transpose_frozenB2_zero : frozenB2.transpose.d 0 = 2 :=
  d_langlandsDual_frozenB2_zero

/-- The multiplier of the chiral dual of `frozenB2` at the index that is not frozen is `1`. -/
theorem d_chiralDual_frozenB2_zero : frozenB2.chiralDual.d 0 = 1 := rfl

/-! ### The same seed with both indices frozen

The seed `allFrozenB2` has no mutation, and the identity is its only seed isomorphism to itself,
since its multipliers differ.  So the seeds joined to it are its copies under seed isomorphisms,
and the entry of the exchange matrix at the index of multiplier `2` and the index of multiplier
`1` is the same for all of them.  It tells the Langlands dual `ε∨_ij = -ε_ji` from the transpose
`ε_ji`. -/

/-- The seed with `ε = !![0, 2; -1, 0]`, multipliers `d = (1, 2)` and both indices frozen. -/
def allFrozenB2 : Seed (Fin 2) where
  frozen := Set.univ
  ε := !![0, 2; -1, 0]
  ε_int i j h := absurd ⟨Set.mem_univ i, Set.mem_univ j⟩ h
  d := ![1, 2]
  d_pos i := by fin_cases i <;> decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The least common multiple of the multipliers of the seed `allFrozenB2` is `2`. -/
theorem lcm_d_allFrozenB2 : Finset.univ.lcm allFrozenB2.d = 2 := by
  show Finset.univ.lcm ![(1 : ℤ), 2] = 2
  decide

/-- The multipliers of the transpose of `allFrozenB2` are `D / d = (2, 1)`. -/
theorem d_transpose_allFrozenB2 : allFrozenB2.transpose.d = ![2, 1] := by
  funext i
  show Finset.univ.lcm allFrozenB2.d / allFrozenB2.d i = _
  rw [lcm_d_allFrozenB2]
  fin_cases i <;> rfl

/-- The entry of the exchange matrix of a seed, read on its lattice seed. -/
theorem toSeed_toLatticeSeed_ε {I : Type*} [Fintype I] [DecidableEq I] (s : Seed I) (a b : I) :
    s.toLatticeSeed.toSeed.ε a b = s.ε a b := by
  have hb : (s.d b : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos b).ne'
  show s.toLatticeSeed.form (Pi.basisFun ℤ I a) (Pi.basisFun ℤ I b) * (s.d b : ℚ) = s.ε a b
  simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [div_mul_cancel₀ _ hb]

/-- In the transpose of `allFrozenB2` the entry at the index `0` of multiplier `2` and the index
`1` of multiplier `1` is `ε_10 = -1`. -/
theorem ε_transpose_allFrozenB2 : allFrozenB2.transpose.toLatticeSeed.toSeed.ε 0 1 = -1 := by
  rw [toSeed_toLatticeSeed_ε]
  show (!![(0 : ℚ), 2; -1, 0]).transpose 0 1 = -1
  simp

/-- In the Langlands dual of `allFrozenB2` the entry at the index of multiplier `2` and the index
of multiplier `1` is `-ε_10 = 1`. -/
theorem forall_ε_langlandsDual_allFrozenB2 (a b : Fin 2)
    (ha : allFrozenB2.langlandsDual.toLatticeSeed.d a = 2)
    (hb : allFrozenB2.langlandsDual.toLatticeSeed.d b = 1) :
    allFrozenB2.langlandsDual.toLatticeSeed.toSeed.ε a b = 1 := by
  rw [toSeed_toLatticeSeed_ε]
  have hd : allFrozenB2.langlandsDual.toLatticeSeed.d = ![2, 1] := d_transpose_allFrozenB2
  rw [hd] at ha hb
  fin_cases a <;> fin_cases b
  · exact absurd hb (by decide)
  · show -(!![(0 : ℚ), 2; -1, 0]).transpose 0 1 = 1
    simp
  · exact absurd ha (by decide)
  · exact absurd ha (by decide)

end ClusterEnsemble

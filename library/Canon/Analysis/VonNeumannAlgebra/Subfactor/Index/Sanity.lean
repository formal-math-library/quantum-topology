import Canon.Analysis.VonNeumannAlgebra.Subfactor.Index
import Canon.Lemmas.Subfactor.CouplingConstantIndex
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Subfactor.Index.Sanity

/-!
# Tests for the Jones index of an inclusion of factors of type II₁

The isometries under the infimum of `VonNeumannAlgebra.subfactorIndex` all give one number, which
is the index `VonNeumannAlgebra.jonesIndex` of the statements on subfactors. For inclusions of
factors of type II₁: a factor has index `1` in itself and only in itself, the index is at least
`1`, it is multiplicative along towers, its values are the numbers `4 cos² (π / n)` with `n ≥ 3`
and all of `[4, ∞]`, every positive integer and `∞` among them, and it is the scalar
`∑ i, u i * star (u i)` of a Pimsner–Popa basis. The order of the two algebras matters. Three
values on the group von Neumann algebra `L` of the permutations of the natural numbers: `1` for
`L` in itself, `4` for `L` in the `2 × 2` matrices over it, and `∞` for the algebra of a point
stabiliser in `L`. Outside the factors of type II₁: `1` for the `2 × 2` matrices in themselves,
`∞` for the bounded operators on `ℓ²` in themselves and whenever there is no inclusion.
-/

namespace VonNeumannAlgebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The index is the Jones index that the statements on subfactors use, which is computed from
finite bases of `M` as a module over `N`. -/
theorem subfactorIndex_eq_jonesIndex (hN : N.IsFactorB) (hM : M.IsIIOneFactor) (hNM : N ≤ M) :
    subfactorIndex N M = jonesIndex N M := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  exact subfactorIndex_eq_jonesIndex_of_isFactor hN hM.1 hτ hNM

/-- No choice matters: for factors `N ≤ M` every isometry of `L²(M, τ)` into
`ℓ²(ℕ) ⊗ L²(N, τ)` that commutes with `N` gives the index. -/
theorem rangeTrace_eq_subfactorIndex (hτ : M.IsTrace τ) (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hNM : N ≤ M)
    {u : hτ.tracialData.Space →ₗᵢ[ℂ] lp (fun _ : ℕ => (hτ.of_le hNM).tracialData.Space) 2}
    (hu : IsModuleEmbedding hτ hNM u) : rangeTrace hτ hNM u = subfactorIndex N M :=
  (hu.rangeTrace_eq hN hM).trans (subfactorIndex_eq_jonesIndex_of_isFactor hN hM hτ hNM).symm

/-- Example: `L²(N, τ)` itself embeds commuting with `N`, with range projection of trace `1`. -/
theorem exists_isModuleEmbedding_self (hτ : N.IsTrace τ) :
    ∃ u, IsModuleEmbedding hτ (le_refl N) u ∧ rangeTrace hτ (le_refl N) u = 1 := by
  have hb : Subfactor.IsQuasiBasis N (N.traceExpectation τ) (fun _ : Fin 1 => (1 : H →L[ℂ] H)) :=
    ⟨fun _ => one_mem N, fun x hx => by
      simpa using hτ.traceExpectation_eq le_rfl hx hx (fun _ _ => rfl)⟩
  obtain ⟨u, hu, h⟩ :=
    exists_isModuleEmbedding_of_isQuasiBasis hτ le_rfl hb (r := 1) (by simp)
  exact ⟨u, hu, by simpa using h⟩

/-- Normalisation: a factor of type II₁ has index `1` in itself. -/
theorem subfactorIndex_self (hN : N.IsIIOneFactor) : subfactorIndex N N = 1 :=
  (subfactorIndex_eq_jonesIndex hN.1 hN le_rfl).trans (IndexSanity.jonesIndex_self hN.2.2)

/-- Value: the group von Neumann algebra of the permutations of the natural numbers, a factor of
type II₁, has index `1` in itself. -/
theorem subfactorIndex_groupVN_perm_nat_self :
    subfactorIndex (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) = 1 :=
  subfactorIndex_self GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-- Value: a factor of type II₁, sitting diagonally in the `2 × 2` matrices over it, has index
`4`: the four matrix units are a basis. -/
theorem subfactorIndex_diagonalAlgebra_matrixAlgebra_groupVN :
    subfactorIndex
      (MatrixAmplification.diagonalAlgebra (Fin 2)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
      (MatrixAmplification.matrixAlgebra (Fin 2)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) = 4 :=
  let h := IndexSanity.jonesIndex_diagonalAlgebra_matrixAlgebra_groupVN
  (subfactorIndex_eq_jonesIndex h.1.1 h.2.1
    (MatrixAmplification.diagonalAlgebra_le_matrixAlgebra (Fin 2))).trans h.2.2

/-- Value: the group von Neumann algebra of the stabiliser of a point has index `∞` in that of
all permutations of the natural numbers; both are factors of type II₁, and the larger one is
not finitely generated over the smaller one. -/
theorem subfactorIndex_groupVN_stabilizer_perm_nat :
    subfactorIndex (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) = ⊤ :=
  let h := GroupVonNeumann.jonesIndex_groupVN_stabilizer (0 : ℕ)
  (subfactorIndex_eq_jonesIndex h.1.1 h.2.1 h.2.2.1).trans h.2.2.2

/-- The index of an inclusion of factors of type II₁ lies in `[1, ∞]`. -/
theorem one_le_subfactorIndex (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) :
    1 ≤ subfactorIndex N M :=
  (IndexSanity.one_le_jonesIndex hN hM hNM).trans_eq (subfactorIndex_eq_jonesIndex hN.1 hM hNM).symm

/-- The index of an inclusion of factors of type II₁ is `1` only for an equality. -/
theorem subfactorIndex_eq_one_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) : subfactorIndex N M = 1 ↔ N = M :=
  (subfactorIndex_eq_jonesIndex hN.1 hM hNM).symm ▸ IndexSanity.jonesIndex_eq_one_iff hN hM hNM

/-- The order of the two algebras matters, and there is no value without an inclusion: when the
first algebra is not contained in the second the index is `∞`. -/
theorem subfactorIndex_eq_top_of_not_le (h : ¬ N ≤ M) : subfactorIndex N M = ⊤ := by
  simp [subfactorIndex, h]

/-- There is no value without a trace: when `M` has no trace the index is `∞`. -/
theorem subfactorIndex_eq_top_of_forall_not_isTrace (h : ∀ τ, ¬ M.IsTrace τ) :
    subfactorIndex N M = ⊤ := by
  simp [subfactorIndex, h]

/-- For a proper inclusion `N < M` the index of `M` in `N` is `∞`, whatever that of `N` in `M`
is; the index of `N` in `M` is larger than `1` for factors of type II₁. -/
theorem subfactorIndex_swap_eq_top (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hne : N ≠ M) : subfactorIndex M N = ⊤ ∧ 1 < subfactorIndex N M :=
  ⟨subfactorIndex_eq_top_of_not_le fun h => hne (le_antisymm hNM h),
    lt_of_le_of_ne (one_le_subfactorIndex hN hM hNM)
      fun h => hne ((subfactorIndex_eq_one_iff hN hM hNM).mp h.symm)⟩

/-- The index is multiplicative along inclusions `N ≤ M ≤ P` of factors of type II₁:
`[P : N] = [P : M] * [M : N]`. -/
theorem subfactorIndex_mul {P : VonNeumannAlgebra H} (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hP : P.IsIIOneFactor) (hNM : N ≤ M) (hMP : M ≤ P) :
    subfactorIndex N P = subfactorIndex M P * subfactorIndex N M := by
  rw [subfactorIndex_eq_jonesIndex hN.1 hP (hNM.trans hMP),
    subfactorIndex_eq_jonesIndex hM.1 hP hMP, subfactorIndex_eq_jonesIndex hN.1 hM hNM]
  exact IndexSanity.jonesIndex_mul hN hM hP hNM hMP

/-- Every integer `n ≥ 1` is the index of an inclusion of factors of type II₁. -/
theorem exists_subfactorIndex_eq_natCast {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        subfactorIndex N M = n := by
  obtain ⟨K, _, _, _, N, M, hN, hM, hNM, h⟩ :=
    IndexSanity.exists_isIIOneFactor_jonesIndex_eq_natCast hn
  exact ⟨K, _, _, _, N, M, hN, hM, hNM, (subfactorIndex_eq_jonesIndex hN.1 hM hNM).trans h⟩

/-- Some inclusion of factors of type II₁ has index `2`. -/
theorem exists_subfactorIndex_eq_two :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        subfactorIndex N M = 2 := by
  simpa using exists_subfactorIndex_eq_natCast (n := 2) (by norm_num)

/-- The value `∞` occurs: some inclusion of factors of type II₁ has infinite index. -/
theorem exists_subfactorIndex_eq_top :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        subfactorIndex N M = ⊤ := by
  obtain ⟨K, _, _, _, N, M, hN, hM, hNM, h⟩ :=
    IndexSanity.exists_isIIOneFactor_jonesIndex_eq_of_four_le ⊤ le_top
  exact ⟨K, _, _, _, N, M, hN, hM, hNM, (subfactorIndex_eq_jonesIndex hN.1 hM hNM).trans h⟩

/-- Every `r` in `[4, ∞]` is the index of an inclusion of factors of type II₁. -/
theorem exists_subfactorIndex_eq_of_four_le (r : ℝ≥0∞) (hr : 4 ≤ r) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        subfactorIndex N M = r := by
  obtain ⟨K, _, _, _, N, M, hN, hM, hNM, h⟩ :=
    IndexSanity.exists_isIIOneFactor_jonesIndex_eq_of_four_le r hr
  exact ⟨K, _, _, _, N, M, hN, hM, hNM, (subfactorIndex_eq_jonesIndex hN.1 hM hNM).trans h⟩

/-- Jones' restriction: an index below `4` of an inclusion of factors of type II₁ is
`4 cos² (π / n)` for some `n ≥ 3`. -/
theorem exists_subfactorIndex_eq_four_mul_cos_sq (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : subfactorIndex N M < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ subfactorIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) := by
  rw [subfactorIndex_eq_jonesIndex hN.1 hM hNM] at h ⊢
  exact IndexSanity.exists_jonesIndex_eq_four_mul_cos_sq hN hM hNM h

/-- An inclusion of factors of type II₁ of index below `2` is an equality. -/
theorem eq_of_subfactorIndex_lt_two (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : subfactorIndex N M < 2) : N = M :=
  IndexSanity.eq_of_jonesIndex_lt_two hN hM hNM ((subfactorIndex_eq_jonesIndex hN.1 hM hNM) ▸ h)

/-- For a factor `N`, a trace `τ` of `M` and a finite Pimsner–Popa basis `u` of `M` over `N` for
the `τ`-preserving conditional expectation `E`, the index is the scalar `∑ i, u i * star (u i)`:
the basis presents `M` as a sum of `m` pieces of the left `N`-module `N`, and the scalar adds up
their sizes. -/
theorem subfactorIndex_eq_of_isPimsnerPopaBasis (hN : N.IsFactorB)
    {E : (H →L[ℂ] H) → H →L[ℂ] H} {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {m : ℕ}
    {u : Fin m → H →L[ℂ] H} (hu : Subfactor.IsPimsnerPopaBasis N M τ E u) {c : ℝ}
    (hc : ∑ i, u i * star (u i) = (c : ℂ) • (1 : H →L[ℂ] H)) :
    subfactorIndex N M = ENNReal.ofReal c :=
  (subfactorIndex_eq_jonesIndex hN hu.2.1 hu.2.2.1).trans
    (IndexSanity.jonesIndex_eq_of_isPimsnerPopaBasis hN hτ hu hc)

/-! ### Values outside the factors of type II₁ -/

/-- Value: the algebra of `2 × 2` matrices has index `1` in itself. -/
theorem subfactorIndex_allOperators_two_self :
    subfactorIndex (allOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) = 1 :=
  (subfactorIndex_eq_jonesIndex_of_isFactor isFactor_allOperators isFactor_allOperators
    isTrace_allOperators_normalizedTrace le_rfl).trans IndexSanity.jonesIndex_allOperators_two_self

/-- Value: the algebra of all bounded operators on `ℓ²` has no trace, and its index in itself is
`∞`. -/
theorem subfactorIndex_allOperators_l2_self :
    subfactorIndex (allOperators (lp (fun _ : ℕ => ℂ) 2))
      (allOperators (lp (fun _ : ℕ => ℂ) 2)) = ⊤ :=
  subfactorIndex_eq_top_of_forall_not_isTrace
    fun τ hτ => not_isTrace_allOperators not_finiteDimensional_l2 τ hτ

end VonNeumannAlgebra

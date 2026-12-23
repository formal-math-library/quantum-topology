import Canon.Lemmas.ComparisonTheorems.BasicClassical.EvenPart
import Canon.Lemmas.LieSuper.Kac.OrthosymplecticMetrized

/-!
# The matrix families are metrized with reductive even part

For a Lie superalgebra of matrices the supertrace form is a combination of trace forms on the even
part, so brackets of even matrices with the radical of the even part are orthogonal to all even
matrices.  Hence `sl(m|n)` with `m ≠ n`, `psl(n|n)` and `osp(m|2n)` have a metrizing form and a
reductive even part.

## Main results

* `ComparisonTheorems.BasicClassical.supertrace_lie_mul_eq_zero`: the orthogonality.
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- A matrix whose products with all matrices have supertrace zero is zero. -/
theorem eq_zero_of_forall_supertrace_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    {X : Matrix ι ι K} (h : ∀ N : Matrix ι ι K, supertrace ε (X * N) = 0) : X = 0 := by
  ext a b
  have h1 := h (Matrix.single b a 1)
  rw [supertrace_apply, Finset.sum_eq_single a (fun c _ hc ↦ by
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, mul_zero])
    (fun ha ↦ absurd (Finset.mem_univ a) ha), Matrix.mul_single_apply_same, mul_one] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

variable [CharZero K] [IsAlgClosed K]

/-- For a homomorphism `ρ` from a Lie algebra to the even matrices and an element `y` of the
radical, the supertrace of `ρ [x, y] ρ z` is zero for all `x` and `z`. -/
theorem supertrace_lie_mul_eq_zero {L : Type*} [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2) (ρ : L →ₗ⁅K⁆ Matrix ι ι K)
    (hρ : ∀ x, ρ x ∈ parityPart ε 0) {y : L} (hy : y ∈ LieAlgebra.radical K L) (x z : L) :
    supertrace ε (ρ ⁅x, y⁆ * ρ z) = 0 := by
  set J : Matrix ι ι K := Matrix.diagonal fun a ↦ (-1) ^ (ε a).val with hJ
  have hN := isNilpotent_lie_mul ρ hy x z
  have hmem : ρ ⁅x, y⁆ * ρ z ∈ parityPart ε 0 := by
    simpa using mul_mem_parityPart ε 0 0 _ _ (hρ ⁅x, y⁆) (hρ z)
  have hcomm : Commute J (ρ ⁅x, y⁆ * ρ z) := by
    ext a b
    rw [hJ, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : ε a + ε b = 0
    · rw [CharTwo.add_eq_zero.1 h, mul_comm]
    · rw [hmem a b h, mul_zero, zero_mul]
  rw [supertrace_apply]
  have h := (Matrix.isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_left hN)).eq_zero
  simpa [Matrix.trace, hJ, Matrix.diagonal_mul] using h

/-- **The even part of a metrized Lie superalgebra of matrices is reductive.**  If the bracket of
two even matrices of `g` is their commutator and the supertrace form metrizes `g`, then the radical
of the even part of `g` is its centre. -/
theorem hasCentralRadical_of_isMetrized_supertraceFormOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ZMod 2) {S : Submodule K (Matrix ι ι K)} {g : LieSuperalgebraB K S}
    (h : g.IsMetrized (supertraceFormOn ε S)) (hpart : ∀ X ∈ g.part 0, X.1 ∈ parityPart ε 0)
    (hbr : ∀ X ∈ g.part 0, ∀ Y ∈ g.part 0, (g.bracket X Y).1 = X.1 * Y.1 - Y.1 * X.1) :
    LieAlgebra.HasCentralRadical K (g.part 0) := by
  let ρ : g.part 0 →ₗ⁅K⁆ Matrix ι ι K :=
    { S.subtype ∘ₗ (g.part 0).subtype with
      map_lie' := fun {X Y} ↦ hbr X.1 X.2 Y.1 Y.2 }
  exact hasCentralRadical_part_zero_of_isMetrized h fun X Y Z hY ↦
    supertrace_lie_mul_eq_zero ε ρ (fun W ↦ hpart W.1 W.2) hY X Z

/-- If the supertrace form metrizes a Lie superalgebra of matrices under the supercommutator, then
the radical of its even part is its centre. -/
theorem hasCentralRadical_ofSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    (S : Submodule K (Matrix ι ι K))
    (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator (parityPart (R := K) ε) x y ∈ S)
    (hgr : S ≤ (S ⊓ parityPart (R := K) ε 0) ⊔ (S ⊓ parityPart (R := K) ε 1))
    (h : (ofSubmodule (parityPart (R := K) ε) S hcl hgr).IsMetrized (supertraceFormOn ε S)) :
    LieAlgebra.HasCentralRadical K ((ofSubmodule (parityPart (R := K) ε) S hcl hgr).part 0) :=
  hasCentralRadical_of_isMetrized_supertraceFormOn ε h (fun _ hX ↦ hX) fun X hX Y hY ↦ by
    rw [ofSubmodule_bracket, LieSuper.superCommutator_of_mem hX hY]
    simp

variable {L : Type*} [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}

/-- **`sl(m|n)` with `m ≠ n` is metrized and has a reductive even part.** -/
theorem exists_isMetrized_of_isSl {m n : ℕ} (hmn : m ≠ n) (h : g.IsSl m n) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  set ε := blockParity (Fin m) (Fin n)
  have h1 : supertrace (R := K) ε 1 = (m : K) - n := by
    rw [supertrace_apply, Fintype.sum_sum_type]
    simp [ε, blockParity, ZMod.val_one, sub_eq_add_neg]
  have hne : (m : K) - n ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
  have hB : (ofSubmodule (parityPart (R := K) ε) (LinearMap.ker (supertrace (R := K) ε))
      (ker_supertrace_closed ε) (ker_supertrace_graded ε)).IsMetrized (supertraceFormOn ε _) :=
    IsMetrized.of_separatingLeft (fun X hX ↦ Subtype.ext (eq_zero_of_forall_supertrace_mul ε
      fun N ↦ by
        have h2 := hX ⟨N - (supertrace ε N / ((m : K) - n)) • 1, by
          rw [LinearMap.mem_ker, map_sub, map_smul, h1, smul_eq_mul, div_mul_cancel₀ _ hne,
            sub_self]⟩
        rw [supertraceFormOn_apply, mul_sub, map_sub, Matrix.mul_smul, mul_one, map_smul,
          LinearMap.mem_ker.1 X.2, smul_zero, sub_zero] at h2
        exact h2))
      (ofSubmodule_isEvenForm_supertraceFormOn _ _ _ _)
      (ofSubmodule_isSupersymmetricForm_supertraceFormOn _ _ _ _)
      (ofSubmodule_isInvariantForm_supertraceFormOn _ _ _ _)
  exact exists_isMetrized_of_isIsomorphic ((ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic h) hB
    (hasCentralRadical_ofSubmodule ε _ _ _ hB)

/-- **`osp(m|2n)` is metrized and has a reductive even part.** -/
theorem exists_isMetrized_of_isOsp {m n : ℕ} (h : g.IsOsp m n) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  obtain ⟨k, -, h⟩ := h
  have hB := ofSubmodule_ospSubmodule_isMetrized (K := K) m k
  exact exists_isMetrized_of_isIsomorphic ((ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic h) hB
    (hasCentralRadical_ofSubmodule _ _ _ _ hB)

/-- **`psl(n|n)` with `n ≥ 1` is metrized and has a reductive even part.** -/
theorem exists_isMetrized_of_isPsl {n : ℕ} (hn : 0 < n) (h : g.IsPsl n) :
    (∃ B, g.IsMetrized B) ∧ LieAlgebra.HasCentralRadical K (g.part 0) := by
  set ε := blockParity (Fin n) (Fin n)
  set τ := Matrix.traceLinearMap (Fin n ⊕ Fin n) K K
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K, c = (2 * (n : K))⁻¹ • 1 :=
    ⟨_, rfl⟩
  have hn' : (2 * (n : K)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn.ne')
  have hstr : supertrace (R := K) ε 1 = 0 := supertrace_blockParity_one n
  have hcS : c ∈ LinearMap.ker (supertrace (R := K) ε) := by
    rw [LinearMap.mem_ker, hc, map_smul, hstr, smul_zero]
  have hc0 : c ∈ parityPart ε 0 := hc ▸ Submodule.smul_mem _ _ (one_mem_parityPart ε)
  have hcr : ∀ x, LieSuper.superCommutator (parityPart (R := K) ε) x c = 0 := fun x ↦ by
    rw [hc, map_smul, LieSuper.superCommutator_one_right, smul_zero]
  have hcl : ∀ x, LieSuper.superCommutator (parityPart (R := K) ε) c x = 0 := fun x ↦ by
    rw [hc, map_smul, LinearMap.smul_apply, LieSuper.superCommutator_one_left, smul_zero]
  have hτc : τ c = 1 := hc ▸ trace_inv_smul_one n hn
  have hτ1 : ∀ x ∈ parityPart (R := K) ε 1, τ x = 0 := fun x hx ↦ trace_of_mem_parityPart_one _ hx
  set g' := modCentral (parityPart (R := K) ε) (LinearMap.ker (supertrace (R := K) ε)) c τ
    (ker_supertrace_closed ε) (ker_supertrace_graded ε) hcS hc0 hcr hτc hτ1
  have hsub := modCentral_isSubquotientOf (parityPart (R := K) ε)
    (LinearMap.ker (supertrace (R := K) ε)) c τ (ker_supertrace_closed ε) (ker_supertrace_graded ε)
    hcS hc0 hcr hcl hτc hτ1
  have hspan : Submodule.span K {c} = Submodule.span K {1} :=
    hc ▸ Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hn')) _
  rw [hspan] at hsub
  have hbr : ∀ X Y, (g'.bracket X Y).1 = LieSuper.superCommutator (parityPart (R := K) ε) X.1 Y.1 -
      τ (LieSuper.superCommutator (parityPart (R := K) ε) X.1 Y.1) • c := fun X Y ↦ rfl
  have hcX : ∀ X ∈ LinearMap.ker (supertrace (R := K) ε) ⊓ LinearMap.ker τ, ∀ a : K,
      supertrace ε (X * (a • c)) = 0 ∧ supertrace ε ((a • c) * X) = 0 := fun X hX a ↦ by
    simp [hc, LinearMap.mem_ker.1 hX.1]
  -- the matrix `J` with the signs of the parity on the diagonal
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.diagonal fun a ↦ (-1) ^ (ε a).val
  have hJ : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K, supertrace ε (X * J) = τ X :=
    fun X ↦ by
      simp only [supertrace_apply, J, Matrix.mul_diagonal, τ, Matrix.traceLinearMap_apply,
        Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_comm (X a a), ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul]
  have hB : g'.IsMetrized (supertraceFormOn ε _) := by
    refine IsMetrized.of_separatingLeft (fun X hX ↦ Subtype.ext
      (eq_zero_of_forall_supertrace_mul ε fun N ↦ ?_)) (fun X hX Y hY ↦ ⟨?_, ?_⟩)
      (fun _ _ _ _ hX hY ↦ supertrace_mul_comm ε hX hY)
      (isInvariantForm_of_forall_mem_part _ _ fun i j k X Y Z hX hY hZ ↦ ?_)
    · -- every matrix is the sum of one in the space, a multiple of `1` and a multiple of `J`
      have hτ2 : τ 1 = 2 * (n : K) := by
        have h4 := hτc
        rw [hc, map_smul, smul_eq_mul] at h4
        exact ((inv_mul_eq_one₀ hn').1 h4).symm
      have hJ1 : supertrace ε J = 2 * (n : K) := by
        have h4 := hJ 1
        rwa [one_mul, hτ2] at h4
      have hJ2 : τ J = 0 := by
        have h4 : J * J = 1 := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext a
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [← hJ J, h4, hstr]
      have h2 := hX ⟨N - τ N • c - (supertrace ε N / (2 * (n : K))) • J, LinearMap.mem_ker.2 (by
        rw [map_sub, map_sub, map_smul, map_smul, LinearMap.mem_ker.1 hcS, hJ1, smul_zero,
          sub_zero, smul_eq_mul, div_mul_cancel₀ _ hn', sub_self]), LinearMap.mem_ker.2 (by
        rw [map_sub, map_sub, map_smul, map_smul, hτc, hJ2, smul_zero, sub_zero, smul_eq_mul,
          mul_one, sub_self])⟩
      rw [supertraceFormOn_apply, mul_sub, mul_sub, map_sub, map_sub, (hcX _ X.2 _).1, sub_zero,
        Matrix.mul_smul, map_smul, hJ, LinearMap.mem_ker.1 X.2.2, smul_zero, sub_zero] at h2
      exact h2
    · exact supertrace_of_mem_parityPart_one ε
        (by simpa using mul_mem_parityPart ε 0 1 _ _ hX hY)
    · exact supertrace_of_mem_parityPart_one ε
        (by simpa using mul_mem_parityPart ε 1 0 _ _ hY hX)
    · rw [supertraceFormOn_apply, supertraceFormOn_apply, hbr, hbr, sub_mul, mul_sub, map_sub,
        map_sub, (hcX _ Z.2 _).2, (hcX _ X.2 _).1, sub_zero, sub_zero]
      exact supertrace_superCommutator_mul ε hX hY hZ
  refine exists_isMetrized_of_isIsomorphic (hsub.isIsomorphic h) hB
    (hasCentralRadical_of_isMetrized_supertraceFormOn ε hB (fun _ hX ↦ hX) fun X hX Y hY ↦ ?_)
  have h3 : LieSuper.superCommutator (parityPart (R := K) ε) X.1 Y.1 = X.1 * Y.1 - Y.1 * X.1 := by
    rw [LieSuper.superCommutator_of_mem hX hY]
    simp
  rw [hbr, h3, map_sub, Matrix.traceLinearMap_apply, Matrix.traceLinearMap_apply,
    Matrix.trace_mul_comm, sub_self, zero_smul, sub_zero]

end ComparisonTheorems.BasicClassical

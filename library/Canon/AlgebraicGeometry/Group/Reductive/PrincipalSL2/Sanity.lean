import Canon.AlgebraicGeometry.Group.Reductive.PrincipalSL2
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.Lemmas.ComplementaryLemmas.PrincipalTriple.Regular
import Canon.Lemmas.RootSystem.IntegralExamples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

open RootPairing

noncomputable section

namespace PrincipalSL2Sanity

open RootPairingExamples

/-- For `GL₃`, any base whose positive roots include those of the upper-triangular Borel
(`e_i - e_j`, `i < j`) has simple roots exactly `e₁ - e₂, e₂ - e₃`.
Catalogue: nt-con-simple-roots. -/
theorem gl3_simpleRoots (b : gl3.Base) (hpos : ∀ i : Fin 6, i.val < 3 → b.IsPos i) :
    gl3.root '' b.support = {(1, -1, 0), (0, 1, -1)} := by
  have h0 := hpos 0 (by decide)
  have h1 := hpos 1 (by decide)
  rw [Base.isPos_iff] at h0 h1
  have ht2 : b.height 2 = b.height 0 + b.height 1 := b.height_add (by decide)
  have ht3 : b.height 3 = -b.height 0 := height_neg b (by decide)
  have ht4 : b.height 4 = -b.height 1 := height_neg b (by decide)
  have ht5 : b.height 5 = -b.height 2 := height_neg b (by decide)
  have n2 : (2 : Fin 6) ∉ b.support := fun hi => by
    have := Base.height_one_of_mem_support hi; omega
  have n3 : (3 : Fin 6) ∉ b.support := fun hi => by
    have := Base.height_one_of_mem_support hi; omega
  have n4 : (4 : Fin 6) ∉ b.support := fun hi => by
    have := Base.height_one_of_mem_support hi; omega
  have n5 : (5 : Fin 6) ∉ b.support := fun hi => by
    have := Base.height_one_of_mem_support hi; omega
  have hsub : ∀ i ∈ b.support, i = 0 ∨ i = 1 := by
    intro i hi
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hi n2
    · exact absurd hi n3
    · exact absurd hi n4
    · exact absurd hi n5
  have m0 : (0 : Fin 6) ∈ b.support := by
    by_contra hn
    have hsup : gl3.root '' b.support ⊆ {gl3.root 1} := by
      rintro _ ⟨i, hi, rfl⟩
      rcases hsub i hi with rfl | rfl
      · exact absurd hi hn
      · rfl
    have hcl := AddSubmonoid.closure_mono hsup
    rcases b.root_mem_or_neg_mem 0 with h | h
    all_goals
      obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.mp (hcl h)
      simp [gl3, gl3Root, Prod.ext_iff] at hn
      try omega
  have m1 : (1 : Fin 6) ∈ b.support := by
    by_contra hn
    have hsup : gl3.root '' b.support ⊆ {gl3.root 0} := by
      rintro _ ⟨i, hi, rfl⟩
      rcases hsub i hi with rfl | rfl
      · rfl
      · exact absurd hi hn
    have hcl := AddSubmonoid.closure_mono hsup
    rcases b.root_mem_or_neg_mem 1 with h | h
    all_goals
      obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.mp (hcl h)
      simp [gl3, gl3Root, Prod.ext_iff] at hn
      try omega
  have hs : b.support = {0, 1} := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hsub i, by rintro (rfl | rfl) <;> assumption⟩
  rw [hs, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rfl

/-- For `GL₃`, the highest root `e₁ - e₃` has height `3 - 1 = 2`.
Catalogue: nt-def-height-of-a-root. -/
theorem gl3_height_highestRoot : gl3Base.height 2 = 2 := gl3_height 2

/-- Type `A₂` (`GL₃`): the Coxeter number is `h = 3`.
Catalogue: nt-def-coxeter-number. -/
theorem coxeterNumber_gl3 : gl3Base.coxeterNumber = 3 := by
  simp only [Base.coxeterNumber, gl3_height]
  decide

/-- The empty root system (`G` a torus) has Coxeter number `1`.
Catalogue: nt-def-coxeter-number. -/
theorem coxeterNumber_torus2 : torus2Base.coxeterNumber = 1 := by
  simp [Base.coxeterNumber]

/-- The reducible root system `A₁ × A₁` has `h = 1 + max height = 2`, the Coxeter number of each
component, and not `rank + 1 = 3`.
Catalogue: nt-def-coxeter-number. -/
theorem coxeterNumber_a1a1 : a1a1Base.coxeterNumber = 2 := by
  simp only [Base.coxeterNumber, a1a1_height]
  decide

/-- The defining property of the Coxeter number `h` of a non-empty root system: `h - 1` is the
largest height of a root. It is a height, and every height is at most `h - 1`. -/
theorem isGreatest_coxeterNumber_sub_one {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [Fintype ι] [Nonempty ι] (b : P.Base) :
    IsGreatest (Set.range b.height) ((b.coxeterNumber : ℤ) - 1) := by
  have hle : ∀ i, b.height i ≤ (b.coxeterNumber : ℤ) - 1 := fun i => by
    have h1 : (b.height i).toNat ≤ Finset.univ.sup fun i => (b.height i).toNat :=
      Finset.le_sup (f := fun i => (b.height i).toNat) (Finset.mem_univ i)
    have h2 := Int.self_le_toNat (b.height i)
    simp only [Base.coxeterNumber]
    push_cast
    omega
  refine ⟨?_, fun _ ⟨i, hi⟩ => hi ▸ hle i⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => (b.height i).toNat
  by_cases h0 : 0 ≤ b.height i
  · refine ⟨i, ?_⟩
    simp only [Base.coxeterNumber, hi]
    push_cast
    omega
  · exfalso
    have hneg := b.height_reflectionPerm_self i
    have hle' := hle (P.reflectionPerm i i)
    simp only [Base.coxeterNumber, hi] at hle'
    push_cast at hle'
    have : b.height (P.reflectionPerm i i) = -b.height i := hneg
    omega

/-- `5` is prime. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `7` is prime. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Characteristic `0` satisfies the standing hypothesis for every root system.
Catalogue: nt-def-coxeter-number. -/
theorem isCharZeroOrGtTwiceCoxeter_rat {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] {P : RootPairing ι ℤ M N} (b : P.Base) :
    b.IsCharZeroOrGtTwiceCoxeter ℚ :=
  Or.inl ringChar.eq_zero

/-- For `GL₃` (`h = 3`), `p = 7 > 6` satisfies the standing hypothesis, and `p = 5` does not,
although `5 > h`.
Catalogue: nt-def-coxeter-number. -/
theorem gl3_isCharZeroOrGtTwiceCoxeter_zmod :
    gl3Base.IsCharZeroOrGtTwiceCoxeter (ZMod 7) ∧
      ¬ gl3Base.IsCharZeroOrGtTwiceCoxeter (ZMod 5) := by
  simp only [Base.IsCharZeroOrGtTwiceCoxeter, ZMod.ringChar_zmod_n, coxeterNumber_gl3]
  decide

attribute [local instance 100] LieRing.ofAssociativeRing

open ComplementaryLemmas

/-- `𝔤𝔩₂(ℚ)`, a Lie algebra through the commutator. -/
abbrev Gl2 := Matrix (Fin 2) (Fin 2) ℚ

/-- `H = diag(1, -1)`. -/
def matH : Gl2 := !![1, 0; 0, -1]

/-- `E = e₁₂`. -/
def matE : Gl2 := !![0, 1; 0, 0]

/-- `F = e₂₁`. -/
def matF : Gl2 := !![0, 0; 1, 0]

lemma isDiag_fin_two_iff {A : Gl2} : A.IsDiag ↔ A 0 1 = 0 ∧ A 1 0 = 0 := by
  refine ⟨fun h => ⟨h (by decide), h (by decide)⟩, fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- The matrix units just above the diagonal are the simple root vectors of a pinning of `𝔤𝔩ₙ` with
the diagonal Cartan subalgebra: the simple roots are the differences of neighbouring entries.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isLiePinning_gl (K : Type*) [Field K] (m : ℕ) :
    IsLiePinning (diagonalSubalgebra K (Fin (m + 1)))
      fun i : Fin m => Matrix.single i.castSucc i.succ (1 : K) where
  isCartanSubalgebra := isCartanSubalgebra_diagonalSubalgebra
  ne_zero i h := by simpa using congrFun (congrFun h i.castSucc) i.succ
  exists_simple := ⟨neighbourRoot, linearIndependent_neighbourRoot, lie_single_castSucc_succ,
    fun _ _ hy h => mem_or_neg_mem_closure_neighbourRoot hy h⟩

/-- The matrix with entries `(j + 1) (m - j)` just below the diagonal. -/
def belowDiagonal (K : Type*) [Field K] (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j => if (j : ℕ) + 1 = i then ((j : ℕ) + 1 : K) * (m - (j : ℕ)) else 0

/-- For `𝔤𝔩ₙ` with the diagonal Cartan subalgebra, pinned by the matrix units just above the
diagonal, the principal `sl₂`-triple is that of the irreducible representation of `sl₂`: the
diagonal matrix with entries `m, m - 2, …, -m`, where `m = n - 1`, the Jordan block, and the matrix
with entries `(j + 1) (m - j)` just below the diagonal.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_gl (K : Type*) [Field K] (m : ℕ) :
    IsPrincipalSl2Triple (diagonalSubalgebra K (Fin (m + 1)))
      (fun i : Fin m => Matrix.single i.castSucc i.succ (1 : K))
      (Matrix.diagonal fun i => (m : K) - 2 * (i : ℕ)) (jordanBlock K m) (belowDiagonal K m) where
  finiteDimensional := inferInstance
  isLiePinning := isLiePinning_gl K m
  isPrincipalNilpotent := isPrincipalNilpotent_jordanBlock
  sum_eq := sum_single_castSucc_succ
  mem_cartan := Matrix.isDiag_diagonal _
  lie_e_f := by
    ext i j
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    have h₁ : ∑ k, jordanBlock K m i k * belowDiagonal K m k j =
        if i = j then ((i : ℕ) + 1 : K) * (m - (i : ℕ)) else 0 := by
      induction i using Fin.lastCases with
      | last =>
        rw [Finset.sum_eq_zero fun k _ => by
          rw [jordanBlock_apply, if_neg (by rw [Fin.val_last]; omega), zero_mul]]
        simp
      | cast i =>
        rw [Finset.sum_eq_single i.succ (fun k _ hk => by
          rw [jordanBlock_apply, if_neg fun h => hk (Fin.ext h.symm), zero_mul]) (by simp)]
        simp only [jordanBlock_apply, belowDiagonal, Matrix.of_apply, Fin.val_castSucc,
          Fin.val_succ, if_true, one_mul, Fin.ext_iff, add_left_inj, eq_comm (a := (i : ℕ))]
        split_ifs with h
        · rw [h]
        · rfl
    have h₂ : ∑ k, belowDiagonal K m i k * jordanBlock K m k j =
        if i = j then ((i : ℕ) : K) * (m + 1 - (i : ℕ)) else 0 := by
      induction i using Fin.cases with
      | zero =>
        rw [Finset.sum_eq_zero fun k _ => by simp [belowDiagonal]]
        simp
      | succ i =>
        rw [Finset.sum_eq_single i.castSucc (fun k _ hk => by
          have hk' : ¬ (k : ℕ) + 1 = i.succ := fun h => hk (Fin.ext (Nat.succ_injective h))
          rw [belowDiagonal, Matrix.of_apply, if_neg hk', zero_mul]) (by simp)]
        simp [belowDiagonal, jordanBlock_apply, Fin.ext_iff]
    rw [h₁, h₂]
    split_ifs
    · ring
    · ring
  lie_h_e_nsmul := by
    ext i j
    rw [lie_diagonal_apply, Matrix.smul_apply, jordanBlock_apply]
    split_ifs with h
    · rw [← h]; push_cast; simp; ring
    · simp
  lie_h_f_nsmul := by
    ext i j
    rw [lie_diagonal_apply, Matrix.neg_apply, Matrix.smul_apply, belowDiagonal, Matrix.of_apply]
    split_ifs with h
    · rw [← h]; push_cast; simp; ring
    · simp

/-- Without simple root vectors the zero subalgebra of `𝔤𝔩₂` has no pinning, although it has no root
but zero: it is not a Cartan subalgebra.
Catalogue: nt-con-principal-sl2-triple. -/
theorem not_isLiePinning_bot :
    ¬ IsLiePinning (⊥ : LieSubalgebra ℚ Gl2) (Empty.elim : Empty → Gl2) := fun h => by
  have hE : matE ∈ (⊥ : LieSubalgebra ℚ Gl2).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    rintro y hy
    rw [(LieSubalgebra.mem_bot y).1 hy, lie_zero]
    exact zero_mem _
  rw [h.isCartanSubalgebra.self_normalizing, LieSubalgebra.mem_bot] at hE
  simpa [matE] using congrFun (congrFun hE 0) 1

/-- The zero vector is not a pinning of `𝔤𝔩₂`, although it is in the root space of the simple root.
Catalogue: nt-con-principal-sl2-triple. -/
theorem not_isLiePinning_gl2_zero :
    ¬ IsLiePinning (diagonalSubalgebra ℚ (Fin 2)) fun _ : Fin 1 => (0 : Gl2) :=
  fun h => h.ne_zero 0 rfl

/-- For `𝔤𝔩₂` (`𝔰𝔩₂` plus centre) with the diagonal Cartan subalgebra and the pinning `x = E`, the
standard basis `(H, E, F)` is the principal `sl₂`-triple.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_gl2 :
    IsPrincipalSl2Triple (diagonalSubalgebra ℚ (Fin 2)) ![matE] matH matE matF where
  finiteDimensional := inferInstance
  isLiePinning := by
    convert isLiePinning_gl ℚ 1 using 1
    ext i a b
    fin_cases i
    fin_cases a <;> fin_cases b <;> simp [matE]
  isPrincipalNilpotent := by
    convert isPrincipalNilpotent_jordanBlock (K := ℚ) (m := 1) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matE, jordanBlock_apply]
  sum_eq := by simp
  mem_cartan := isDiag_fin_two_iff.2 ⟨by simp [matH], by simp [matH]⟩
  lie_e_f := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, matE, matF, matH, Matrix.mul_apply, Fin.sum_univ_two]
  lie_h_e_nsmul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, matE, matH, Matrix.mul_apply, Fin.sum_univ_two]
  lie_h_f_nsmul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, matF, matH, Matrix.mul_apply, Fin.sum_univ_two]

/-- A principal triple does not depend on the names of the simple roots.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_comp_equiv {k 𝔤 Δ Δ' : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [Fintype Δ] [Fintype Δ'] {𝔱 : LieSubalgebra k 𝔤} {x : Δ → 𝔤} {h e f : 𝔤}
    (hp : IsPrincipalSl2Triple 𝔱 x h e f) (σ : Δ' ≃ Δ) :
    IsPrincipalSl2Triple 𝔱 (x ∘ σ) h e f := by
  obtain ⟨α, hli, hα, hβ⟩ := hp.isLiePinning.exists_simple
  exact { hp with
    isLiePinning := ⟨hp.isLiePinning.isCartanSubalgebra, fun i => hp.isLiePinning.ne_zero (σ i),
      ⟨α ∘ σ, hli.comp σ σ.injective, fun t i => hα t (σ i), by rwa [σ.surjective.range_comp]⟩⟩
    sum_eq := (Equiv.sum_comp σ x).trans hp.sum_eq }

/-- Uniqueness in `𝔤𝔩₂`: the only principal `sl₂`-triple for the diagonal Cartan subalgebra and the
pinning `x = E` is `(H, E, F)`.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_gl2_unique {h e f : Gl2}
    (hp : IsPrincipalSl2Triple (diagonalSubalgebra ℚ (Fin 2)) ![matE] h e f) :
    h = matH ∧ e = matE ∧ f = matF := by
  have he : e = matE := by rw [← hp.sum_eq]; simp
  subst he
  obtain ⟨h01, h10⟩ := isDiag_fin_two_iff.1 hp.mem_cartan
  have a1 := congrFun (congrFun hp.lie_e_f 0) 0
  have a2 := congrFun (congrFun hp.lie_e_f 1) 1
  have a3 := congrFun (congrFun hp.lie_h_e_nsmul 0) 1
  have b1 := congrFun (congrFun hp.lie_h_f_nsmul 0) 0
  have b2 := congrFun (congrFun hp.lie_h_f_nsmul 0) 1
  have b3 := congrFun (congrFun hp.lie_h_f_nsmul 1) 1
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.neg_apply] at a1 a2 a3 b1 b2 b3
  simp [matE, h01, h10] at a1 a2 a3 b1 b2 b3
  have hh00 : h 0 0 = 1 := by linarith
  have hh11 : h 1 1 = -1 := by linarith
  have hf10 : f 1 0 = 1 := by linarith
  simp only [hh00, hh11] at b1 b2 b3
  have hf00 : f 0 0 = 0 := by linarith
  have hf01 : f 0 1 = 0 := by linarith
  have hf11 : f 1 1 = 0 := by linarith
  refine ⟨?_, rfl, ?_⟩
  · rw [Matrix.eta_fin_two h, hh00, h01, h10, hh11, matH]
  · rw [Matrix.eta_fin_two f, hf00, hf01, hf10, hf11, matF]

/-- `(H + 2E, E, F - H - E)` is an `sl₂`-triple of `𝔤𝔩₂` with `e = x₊ = E`, but not a principal
one: `H + 2E` is not in the Cartan subalgebra.
Catalogue: nt-con-principal-sl2-triple. -/
theorem not_isPrincipalSl2Triple_gl2_offCartan :
    IsSl2Triple (!![1, 2; 0, -1] : Gl2) matE !![-1, -1; 1, 1] ∧
      ¬ IsPrincipalSl2Triple (diagonalSubalgebra ℚ (Fin 2)) ![matE] !![1, 2; 0, -1] matE
        !![-1, -1; 1, 1] := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hp => ?_⟩
  · intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, matE, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Ring.lie_def, matE, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]
  · have := (isDiag_fin_two_iff.1 hp.mem_cartan).1
    simp at this

/-- A Lie algebra that is not commutative has no principal triple with `e = 0`, whatever the family
`x` and the subalgebra `𝔱`: the centraliser of a principal nilpotent has the least dimension. In
particular the zero triple of `𝔤𝔩₂` is not principal.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isLieAbelian_of_isPrincipalSl2Triple_zero {k 𝔤 Δ : Type*} [Field k] [LieRing 𝔤]
    [LieAlgebra k 𝔤] [Fintype Δ] {𝔱 : LieSubalgebra k 𝔤} {x : Δ → 𝔤} {h f : 𝔤}
    (hp : IsPrincipalSl2Triple 𝔱 x h 0 f) : IsLieAbelian 𝔤 := by
  have := hp.finiteDimensional
  refine ⟨fun y z => ?_⟩
  have hle := hp.isPrincipalNilpotent.2.2 y
  rw [map_zero, LinearMap.ker_zero, finrank_top] at hle
  have hker := Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm hle)
  exact LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top : z ∈ (LieAlgebra.ad k 𝔤 y).ker)

/-- `𝔤𝔩₃(ℚ)`, a Lie algebra through the commutator. -/
abbrev Gl3 := Matrix (Fin 3) (Fin 3) ℚ

/-- The centraliser of `E₁₃` in `𝔤𝔩₃` contains `1, E₁₃, E₁₂, E₂₃`. -/
lemma four_le_finrank_ker_ad_E13 : 4 ≤ Module.finrank ℚ
    (LinearMap.ker (LieAlgebra.ad ℚ Gl3 !![0, 0, 1; 0, 0, 0; 0, 0, 0])) := by
  let v : Fin 4 → Gl3 := ![1, !![0, 0, 1; 0, 0, 0; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0]]
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have a00 := congrFun (congrFun hg 0) 0
    have a02 := congrFun (congrFun hg 0) 2
    have a01 := congrFun (congrFun hg 0) 1
    have a12 := congrFun (congrFun hg 1) 2
    simp [v, Fin.sum_univ_four] at a00 a02 a01 a12
    intro i
    fin_cases i <;> assumption
  have hle : Submodule.span ℚ (Set.range v) ≤
      LinearMap.ker (LieAlgebra.ad ℚ Gl3 !![0, 0, 1; 0, 0, 0; 0, 0, 0]) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply, Ring.lie_def, sub_eq_zero]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [v, Matrix.mul_apply, Fin.sum_univ_three]
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at this
  simpa using this

/-- In `𝔤𝔩₃` the triple `(diag(1, 0, -1), E₁₃, E₃₁)` of the highest root satisfies the relations of
`sl₂` and its first element is diagonal, but it is not principal: the centraliser of `E₁₃` has
dimension at least `4`, that of a regular nilpotent has dimension `3`.
Catalogue: nt-con-principal-sl2-triple. -/
theorem not_isPrincipalSl2Triple_gl3_highestRoot :
    ¬ IsPrincipalSl2Triple (diagonalSubalgebra ℚ (Fin 3))
      (fun _ : Unit => (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Gl3)) !![1, 0, 0; 0, 0, 0; 0, 0, -1]
        !![0, 0, 1; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 0, 0, 0; 1, 0, 0] := fun hp => by
  have := four_le_finrank_ker_ad_E13.trans <| (hp.isPrincipalNilpotent.2.2 (jordanBlock ℚ 2)).trans
    finrank_ker_ad_jordanBlock_le
  omega

/-- In `𝔤𝔩₃` the triple of `e = E₁₂ + E₂₃` is not principal for the one vector `x = e`: the sum is
a principal nilpotent, but `x` is no pinning, since `e` is not a root vector.
Catalogue: nt-con-principal-sl2-triple. -/
theorem not_isPrincipalSl2Triple_gl3_oneVector :
    ¬ IsPrincipalSl2Triple (diagonalSubalgebra ℚ (Fin 3))
      (fun _ : Unit => (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Gl3)) !![2, 0, 0; 0, 0, 0; 0, 0, -2]
        !![0, 1, 0; 0, 0, 1; 0, 0, 0] !![0, 0, 0; 2, 0, 0; 0, 2, 0] := by
  intro hp
  obtain ⟨α, -, hα, -⟩ := hp.isLiePinning.exists_simple
  have h := hα (diagonalElement ![1, 0, 0]) ()
  have h01 := congrFun (congrFun h 0) 1
  have h12 := congrFun (congrFun h 1) 2
  rw [lie_apply] at h01 h12
  simp [diagonalElement] at h01 h12
  rw [← h01] at h12
  exact zero_ne_one h12

/-- For a torus (`𝔤` commutative, no simple roots) the zero triple is the principal one.
Catalogue: nt-con-principal-sl2-triple. -/
theorem isPrincipalSl2Triple_torus :
    IsPrincipalSl2Triple (⊤ : LieSubalgebra ℚ ℚ) (Empty.elim : Empty → ℚ) 0 0 0 where
  finiteDimensional := inferInstance
  isLiePinning :=
    { isCartanSubalgebra := by
        have : IsLieAbelian ℚ := ⟨fun a b => by rw [Ring.lie_def, mul_comm, sub_self]⟩
        infer_instance
      ne_zero := fun i => i.elim
      exists_simple := ⟨Empty.elim, linearIndependent_empty_type, fun _ i => i.elim,
        fun β y hy h => Or.inl <| by
          have : β = 0 := LinearMap.ext fun t => by
            have := h t
            rw [Ring.lie_def, mul_comm, sub_self, smul_eq_mul, eq_comm, mul_eq_zero] at this
            exact this.resolve_right hy
          rw [this]
          exact zero_mem _⟩ }
  isPrincipalNilpotent := by
    have hker : ∀ y : ℚ, LinearMap.ker (LieAlgebra.ad ℚ ℚ y) = ⊤ := fun y =>
      eq_top_iff.2 fun z _ => by
        rw [LinearMap.mem_ker, LieAlgebra.ad_apply, Ring.lie_def, mul_comm, sub_self]
    refine ⟨by rw [map_zero]; exact IsNilpotent.zero, zero_mem _, fun y => ?_⟩
    rw [hker, hker]
  sum_eq := by simp
  mem_cartan := LieSubalgebra.mem_top 0
  lie_e_f := by simp
  lie_h_e_nsmul := by simp
  lie_h_f_nsmul := by simp

/-- The Lie algebra map `sl₂ → 𝔤` of a triple with the relations of `sl₂`. -/
def ofTriple {k 𝔤 : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] {h e f : 𝔤} (h₁ : ⁅e, f⁆ = h)
    (h₂ : ⁅h, e⁆ = 2 • e) (h₃ : ⁅h, f⁆ = -(2 • f)) :
    LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ 𝔤 where
  toFun z := z.val 0 0 • h + z.val 0 1 • e + z.val 1 0 • f
  map_add' z w := by
    have h : ∀ i j, (z + w).val i j = z.val i j + w.val i j := fun i j => rfl
    rw [h, h, h]
    module
  map_smul' c z := by
    have h : ∀ i j, (c • z).val i j = c * z.val i j := fun i j => rfl
    rw [h, h, h, RingHom.id_apply]
    module
  map_lie' {z w} := by
    have ht : ∀ v : LieAlgebra.SpecialLinear.sl (Fin 2) k, v.val 1 1 = -v.val 0 0 := fun v => by
      have := LinearMap.mem_ker.1 v.2
      rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at this
      exact eq_neg_of_add_eq_zero_right this
    have hv : ∀ i j, (⁅z, w⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) k).val i j =
        (z.val * w.val - w.val * z.val) i j := fun i j => rfl
    have h₂' : ⁅e, h⁆ = -(2 • e) := by rw [← lie_skew, h₂]
    have h₃' : ⁅f, h⁆ = 2 • f := by rw [← lie_skew, h₃, neg_neg]
    have h₁' : ⁅f, e⁆ = -h := by rw [← lie_skew, h₁]
    simp only [hv, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ht, lie_add, add_lie,
      smul_lie, lie_smul, lie_self, h₁, h₂, h₃, h₁', h₂', h₃']
    module

/-- A principal `sl₂`-triple of a pinning is a principal `sl₂`-triple in the sense of Kostant: the
Lie algebra map `sl₂ → 𝔤` with the same nilpotent and neutral elements.
Catalogue: nt-con-principal-sl2-triple. -/
theorem exists_principalSl2Triple {k 𝔤 Δ : Type*} [Field k] [LieRing 𝔤]
    [LieAlgebra k 𝔤] [Fintype Δ] {𝔱 : LieSubalgebra k 𝔤} {x : Δ → 𝔤} {h e f : 𝔤}
    (hp : IsPrincipalSl2Triple 𝔱 x h e f) :
    ∃ j : LieAlgebra.PrincipalSl2Triple k 𝔤, j.nilpotent = e ∧ j.neutral = h := by
  have he : ofTriple (k := k) hp.lie_e_f hp.lie_h_e_nsmul hp.lie_h_f_nsmul
      (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1) = e := by
    change Matrix.single 0 1 (1 : k) 0 0 • h + Matrix.single 0 1 (1 : k) 0 1 • e +
      Matrix.single 0 1 (1 : k) 1 0 • f = e
    simp
  refine ⟨⟨ofTriple hp.lie_e_f hp.lie_h_e_nsmul hp.lie_h_f_nsmul, ?_⟩, he, ?_⟩
  · rw [he]
    exact hp.isPrincipalNilpotent
  · let H : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 0 1 - Matrix.single 1 1 1
    change H 0 0 • h + H 0 1 • e + H 1 0 • f = h
    simp [H]

/-- In `GL₃`, `e₂ - e₃ = (e₁ - e₃) - (e₁ - e₂)`, so `e₁ - e₂` and `e₁ - e₃` generate the roots
over `ℤ`; yet no base of `GL₃` has these two as its simple roots: `e₂ - e₃` would then be a
combination of simple roots with coefficients of both signs. A reading of ⸤simple roots⸥ that asked
only that every root be an integral combination of them accepts this pair.
Catalogue: nt-con-simple-roots. -/
theorem gl3_not_support_eq_pair_highestRoot :
    gl3.root 1 = gl3.root 2 - gl3.root 0 ∧ ∀ b : gl3.Base, b.support ≠ {0, 2} := by
  refine ⟨by decide, fun b hb => ?_⟩
  have h0 : b.height 0 = 1 := Base.height_one_of_mem_support (by simp [hb])
  have h2 : b.height 2 = 1 := Base.height_one_of_mem_support (by simp [hb])
  have h012 : b.height 2 = b.height 0 + b.height 1 := b.height_add (by decide)
  exact b.height_ne_zero 1 (by omega)

/-- Heights are signed sums of coefficients: in `GL₃` the negative root
`e₃ - e₁ = -(e₁ - e₂) - (e₂ - e₃)` has height `-2`, where the number of simple roots in its support
is `2`; in `A₁ × A₁` the simple root `(2, 0)` has height `1`, where the sum of its coordinates in
`X = ℤ²` is `2`.
Catalogue: nt-def-height-of-a-root. -/
theorem gl3_height_neg_highestRoot_a1a1_height_simple :
    gl3Base.height 5 = -2 ∧ a1a1Base.height 0 = 1 :=
  ⟨gl3_height 5, a1a1_height 0⟩

end PrincipalSL2Sanity

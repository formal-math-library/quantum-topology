/-
The rank of the Lie algebra of `SL_n` and its triple through the Jordan block.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Mathlib.Algebra.Lie.Rank
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The Jordan block of `SL_n`

The Engel subalgebra of a traceless matrix contains the centraliser of its semisimple part, hence
a copy of the traceless diagonal matrices, and that of a diagonal matrix with distinct entries is
no larger, so the rank of `𝔰𝔩_{m+1}` is `m`.  The Jordan block completes to an `𝔰𝔩₂`-triple whose
nilpotent members both have centralisers of dimension `m`.

## Main results

* `ComplexAlgebraicGroup.SpecialLinearLie.rank_eq`: the rank of `𝔰𝔩_{m+1}`.
* `ComplexAlgebraicGroup.SpecialLinearLie.exists_jordanTriple`: the triple of the Jordan block.
-/

noncomputable section

open HopfAlgebra Matrix Module

namespace ComplexAlgebraicGroup.SpecialLinearLie

variable {n m : ℕ}

/-- The Lie algebra of `SL_n`. -/
abbrev Lie (n : ℕ) : Type := (specialLinear n).LieAlg

/-- The matrix of a tangent vector of `SL_n`. -/
def mat : Lie n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  SpecialLinearFunctions.tangentMatrix

/-- A tangent vector is determined by its matrix. -/
theorem mat_injective : Function.Injective (mat (n := n)) :=
  SpecialLinearFunctions.tangentMatrix_injective

/-- The bracket is the commutator. -/
theorem mat_lie (ξ η : Lie n) : mat ⁅ξ, η⁆ = mat ξ * mat η - mat η * mat ξ :=
  SpecialLinearFunctions.tangentMatrix_lie ξ η

/-- The matrix of a tangent vector is traceless. -/
theorem trace_mat (ξ : Lie n) : (mat ξ).trace = 0 :=
  SpecialLinearFunctions.trace_tangentMatrix ξ

/-- A traceless matrix is the matrix of a tangent vector. -/
theorem exists_mat_eq {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.trace = 0) : ∃ ξ, mat ξ = M :=
  SpecialLinearFunctions.exists_tangent hM

/-- The Lie algebra of `SL_n` is the space of traceless matrices. -/
def matEquiv : Lie n ≃ₗ[ℂ] LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ) :=
  LinearEquiv.ofBijective (mat.codRestrict _ fun ξ ↦ LinearMap.mem_ker.2 (trace_mat ξ))
    ⟨fun _ _ h ↦ mat_injective (congrArg Subtype.val h), fun M ↦
      let ⟨ξ, hξ⟩ := exists_mat_eq (LinearMap.mem_ker.1 M.2)
      ⟨ξ, Subtype.ext hξ⟩⟩

/-- The matrix behind the equivalence with traceless matrices. -/
theorem mat_matEquiv_symm (M : LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)) :
    mat (matEquiv.symm M) = M :=
  congrArg Subtype.val (matEquiv.apply_symm_apply M)

/-- A tangent vector commutes with another when their matrices do. -/
theorem mem_ker_ad {ξ η : Lie n} :
    η ∈ LinearMap.ker (LieAlgebra.ad ℂ (Lie n) ξ) ↔ mat ξ * mat η = mat η * mat ξ := by
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply, ← mat_injective.eq_iff, mat_lie, map_zero,
    sub_eq_zero]

/-- Engel subalgebras of `𝔰𝔩_n` have dimension at least `n - 1`. -/
theorem le_finrank_engel (x : Lie n) : n - 1 ≤ finrank ℂ (LieSubalgebra.engel ℂ x) := by
  classical
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (mat x)
  obtain ⟨ν, hν, s, hs, hnil, hss, hf⟩ := f.exists_isNilpotent_isSemisimple
  have hcomm : Commute ν s := Algebra.commute_of_mem_adjoin_singleton_of_commute hs
    (Algebra.commute_of_mem_adjoin_self hν).symm
  -- the centraliser of the semisimple part lies in the Engel subalgebra
  let D : Module.End ℂ (Module.End ℂ (Fin n → ℂ)) :=
    LinearMap.mulLeft ℂ ν - LinearMap.mulRight ℂ ν
  obtain ⟨k, hk⟩ : IsNilpotent D := by
    obtain ⟨a, ha⟩ := hnil
    let A : Module.End ℂ (Module.End ℂ (Fin n → ℂ)) := LinearMap.mulLeft ℂ ν
    let B : Module.End ℂ (Module.End ℂ (Fin n → ℂ)) := LinearMap.mulRight ℂ ν
    have hAB : Commute A B := LinearMap.commute_mulLeft_right (R := ℂ) ν ν
    have hA : A ^ a = 0 := (LinearMap.pow_mulLeft ℂ _ ν a).trans
      (by rw [ha]; exact LinearMap.mulLeft_zero_eq_zero ℂ _)
    have hB : B ^ a = 0 := (LinearMap.pow_mulRight ℂ _ ν a).trans
      (by rw [ha]; exact LinearMap.mulRight_zero_eq_zero ℂ _)
    exact Commute.isNilpotent_sub (R := Module.End ℂ (Module.End ℂ (Fin n → ℂ))) hAB
      ⟨a, hA⟩ ⟨a, hB⟩
  let Φ : Lie n →ₗ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLin'.toLinearMap.comp mat
  let W : Submodule ℂ (Lie n) :=
    LinearMap.ker ((LinearMap.mulLeft ℂ s - LinearMap.mulRight ℂ s).comp Φ)
  have hW : ∀ w, w ∈ W ↔ Commute s (Φ w) := fun w ↦ by
    simp [W, sub_eq_zero, Commute, SemiconjBy]
  have hΦ : ∀ v w : Lie n, Φ ⁅v, w⁆ = Φ v * Φ w - Φ w * Φ v := fun v w ↦ by
    simp [Φ, mat_lie, Matrix.toLin'_mul, Module.End.mul_eq_comp]
  have hle : W ≤ (LieSubalgebra.engel ℂ x).toSubmodule := fun w hw ↦ by
    refine (LieSubalgebra.mem_engel_iff ℂ x w).2 ⟨k, mat_injective ?_⟩
    have key : ∀ j : ℕ, Φ ((LieAlgebra.ad ℂ (Lie n) x ^ j) w) = (D ^ j) (Φ w) ∧
        Commute s ((D ^ j) (Φ w)) := fun j ↦ by
      induction j with
      | zero => exact ⟨rfl, (hW w).1 hw⟩
      | succ j ih =>
        obtain ⟨h₁, h₂⟩ := ih
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
          hΦ, h₁]
        have hfx : Φ x = ν + s := hf
        have hD : D ((D ^ j) (Φ w)) = ν * (D ^ j) (Φ w) - (D ^ j) (Φ w) * ν := by simp [D]
        refine ⟨?_, ?_⟩
        · rw [hfx, hD, add_mul, mul_add, h₂.eq]
          abel
        · rw [hD]
          exact (hcomm.symm.mul_right h₂).sub_right (h₂.mul_right hcomm.symm)
    have h := (key k).1
    rw [hk, LinearMap.zero_apply] at h
    rw [map_zero]
    exact Matrix.toLin'.injective (h.trans (map_zero _).symm)
  refine le_trans ?_ (Submodule.finrank_mono hle)
  -- the operators diagonal in an eigenbasis of the semisimple part
  have hint : DirectSum.IsInternal fun μ : ℂ ↦ Module.End.eigenspace s μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep s) hss.iSup_eigenspace_eq_top
  let b := hint.collectedBasis fun μ ↦ Module.finBasis ℂ (Module.End.eigenspace s μ)
  let inst : Fintype (Σ μ : ℂ, Fin (finrank ℂ (Module.End.eigenspace s μ))) :=
    FiniteDimensional.fintypeBasisIndex b
  let L : ((Σ μ : ℂ, Fin (finrank ℂ (Module.End.eigenspace s μ))) → ℂ) →ₗ[ℂ]
      Module.End ℂ (Fin n → ℂ) :=
    (b.constr ℂ).toLinearMap.comp
      (LinearMap.pi fun i ↦ (LinearMap.proj i).smulRight (b i))
  have hL : ∀ c i, L c (b i) = c i • b i := fun c i ↦ by simp [L]
  have hLs : ∀ c, Commute s (L c) := fun c ↦ b.ext fun i ↦ by
    have hμ : s (b i) = i.1 • b i :=
      Module.End.mem_eigenspace_iff.1 (hint.collectedBasis_mem _ i)
    simp only [Module.End.mul_apply, hL, map_smul, hμ]
    exact smul_comm _ _ _
  let T : ((Σ μ : ℂ, Fin (finrank ℂ (Module.End.eigenspace s μ))) → ℂ) →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap (Fin n) ℂ ℂ).comp (LinearMap.toMatrix'.toLinearMap.comp L)
  let ψ₀ : LinearMap.ker T →ₗ[ℂ] Lie n :=
    (matEquiv (n := n)).symm.toLinearMap.comp
      (((LinearMap.toMatrix'.toLinearMap.comp L).comp (LinearMap.ker T).subtype).codRestrict _
        fun c ↦ c.2)
  have hψ₀ : ∀ c, Φ (ψ₀ c) = L c.1 := fun c ↦ by
    change Matrix.toLin' (mat (matEquiv.symm _)) = _
    rw [mat_matEquiv_symm]
    exact Matrix.toLin'_toMatrix' _
  let ψ : LinearMap.ker T →ₗ[ℂ] W :=
    ψ₀.codRestrict W fun c ↦ (hW _).2 ((hψ₀ c).symm ▸ hLs c.1)
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun c hc ↦ by
    have h0 : L c.1 = 0 := (hψ₀ c).symm.trans
      ((congrArg (fun w : W ↦ Φ (w : Lie n)) hc).trans (map_zero Φ))
    refine Subtype.ext (funext fun i ↦ ?_)
    have h1 := congrArg (fun g : Module.End ℂ (Fin n → ℂ) ↦ g (b i)) h0
    simp only [hL, LinearMap.zero_apply] at h1
    exact (smul_eq_zero.1 h1).resolve_right (b.ne_zero i)
  refine le_trans ?_ (LinearMap.finrank_le_finrank_of_injective hψ)
  have h := T.finrank_range_add_finrank_ker
  have hr : finrank ℂ (LinearMap.range T) ≤ 1 :=
    (Submodule.finrank_le _).trans (le_of_eq (finrank_self ℂ))
  have hn : Fintype.card (Σ μ : ℂ, Fin (finrank ℂ (Module.End.eigenspace s μ))) = n :=
    (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_fin_fun ℂ)
  rw [Module.finrank_fintype_fun_eq_card, hn] at h
  omega

/-- The adjoint action of a diagonal tangent vector scales the entries. -/
theorem mat_ad_pow {d : Lie n} {v : Fin n → ℂ} (hd : mat d = Matrix.diagonal v) (k : ℕ)
    (w : Lie n) (i j : Fin n) :
    mat ((LieAlgebra.ad ℂ (Lie n) d ^ k) w) i j = (v i - v j) ^ k * mat w i j := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LieAlgebra.ad_apply, mat_lie, hd, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring

/-- The rank of `𝔰𝔩_{m+1}` is `m`. -/
theorem rank_eq (m : ℕ) : LieAlgebra.rank ℂ (Lie (m + 1)) = m := by
  refine le_antisymm ?_ ?_
  · let v : Fin (m + 1) → ℂ := fun i ↦ (m + 1 : ℂ) * i - ∑ j : Fin (m + 1), (j : ℂ)
    obtain ⟨d, hd⟩ := exists_mat_eq (M := Matrix.diagonal v) (by
      simp [Matrix.trace_diagonal, v, Finset.sum_sub_distrib, ← Finset.mul_sum])
    refine (LieAlgebra.rank_le_finrank_engel ℂ d).trans ?_
    let f : (LieSubalgebra.engel ℂ d).toSubmodule →ₗ[ℂ] Fin m → ℂ :=
      (LinearMap.pi fun k ↦
        (Matrix.entryLinearMap ℂ ℂ k.castSucc k.castSucc).comp mat).comp (Submodule.subtype _)
    refine (LinearMap.finrank_le_finrank_of_injective (f := f) ?_).trans (by simp)
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext (mat_injective ?_)
    obtain ⟨k, hk⟩ := (LieSubalgebra.mem_engel_iff ℂ d w.1).1 w.2
    have hdiag : ∀ i, mat w.1 i i = 0 := fun i ↦ by
      have h0 : ∀ k : Fin m, mat w.1 k.castSucc k.castSucc = 0 := fun k ↦ congrFun hw k
      induction i using Fin.lastCases with
      | cast k => exact h0 k
      | last => simpa [Matrix.trace, Fin.sum_univ_castSucc, h0] using trace_mat w.1
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simpa using hdiag i
    · have key := mat_ad_pow hd k w.1 i j
      rw [hk, map_zero, Matrix.zero_apply] at key
      have hv : v i - v j ≠ 0 := by
        simp only [v, sub_sub_sub_cancel_right, ← mul_sub]
        refine mul_ne_zero (Nat.cast_add_one_ne_zero m) (sub_ne_zero.2 fun h ↦ hij ?_)
        exact Fin.ext (Nat.cast_injective h)
      simpa using (mul_eq_zero.1 key.symm).resolve_left (pow_ne_zero _ hv)
  · obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℂ (Lie (m + 1))
    rw [← (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).1 hx]
    simpa using le_finrank_engel x

/-- The Jordan block with eigenvalue zero. -/
def jordan (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = j then 1 else 0

/-- The lower nilpotent of the triple of the Jordan block. -/
def lower (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if (j : ℕ) + 1 = i then (i : ℂ) * ((n : ℂ) - i) else 0

/-- The semisimple member of the triple of the Jordan block. -/
def neutral (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (n : ℂ) - 1 - 2 * i

/-- Multiplying by the Jordan block on the left moves the rows up. -/
theorem jordan_mul (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (jordan n * M) i j = if h : (i : ℕ) + 1 < n then M ⟨i + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i + 1, h⟩ : Fin n)]
    · simp [jordan]
    · intro k _ hk
      simp [jordan, show ¬(i : ℕ) + 1 = k from fun e ↦ hk (Fin.ext e.symm)]
    · simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [jordan, show ¬(i : ℕ) + 1 = k from fun e ↦ h (e ▸ k.isLt)]

/-- Multiplying by the Jordan block on the right moves the columns to the right. -/
theorem mul_jordan (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (M * jordan n) i j = if 0 < (j : ℕ) then M i ⟨j - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n)]
    · simp [jordan, show (j : ℕ) - 1 + 1 = j by omega]
    · intro k _ hk
      simp [jordan, show ¬(k : ℕ) + 1 = j from fun e ↦ hk (Fin.ext (by simp; omega))]
    · simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [jordan, show ¬(k : ℕ) + 1 = j by omega]

/-- The centraliser of the Jordan block in `𝔰𝔩_{m+1}` has dimension `m`. -/
theorem finrank_ker_ad_jordan {e : Lie (m + 1)} (he : mat e = jordan (m + 1)) :
    finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) e)) = m := by
  let K := LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) e)
  let row : K →ₗ[ℂ] Fin m → ℂ :=
    (LinearMap.pi fun k ↦ (Matrix.entryLinearMap ℂ ℂ 0 k.succ).comp mat).comp K.subtype
  suffices h : Function.Bijective row by simpa using (LinearEquiv.ofBijective row h).finrank_eq
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (mat_injective ?_), fun c ↦ ?_⟩
  · have hc : ∀ i j, (jordan (m + 1) * mat v.1) i j = (mat v.1 * jordan (m + 1)) i j :=
      fun i j ↦ congrFun₂ (he ▸ mem_ker_ad.1 v.2) i j
    -- every entry is the one where its diagonal meets an edge
    have key : ∀ (i : ℕ) (hi : i < m + 1) (j : Fin (m + 1)), mat v.1 ⟨i, hi⟩ j =
        if h : i ≤ (j : ℕ) then mat v.1 0 ⟨j - i, by omega⟩ else 0 := fun i ↦ by
      induction i with
      | zero => intro hi j; simp
      | succ i ih =>
        intro hi j
        have h := hc ⟨i, by omega⟩ j
        rw [jordan_mul, mul_jordan, dif_pos (show i + 1 < m + 1 from hi)] at h
        refine h.trans ?_
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
        · simp [hj]
        · rw [if_pos hj]
          refine (ih _ _).trans ?_
          by_cases hij : i + 1 ≤ (j : ℕ)
          · rw [dif_pos (by simp; omega), dif_pos hij]
            exact congrArg _ (Fin.ext (by simp; omega))
          · rw [dif_neg (by simp; omega), dif_neg hij]
    have h00 : mat v.1 0 0 = 0 := by
      have ht := trace_mat v.1
      rw [Matrix.trace, Finset.sum_congr rfl (fun i _ ↦ by
        rw [Matrix.diag_apply, key i i.isLt i, dif_pos le_rfl])] at ht
      simpa [Nat.cast_add_one_ne_zero m] using ht
    ext i j
    refine (key i i.isLt j).trans ?_
    split_ifs with h
    · by_cases h0 : (j : ℕ) - i = 0
      · simp only [h0]
        simpa using h00
      · have := congrFun hv ⟨(j : ℕ) - i - 1, by omega⟩
        simpa [row, show (j : ℕ) - i - 1 + 1 = j - i by omega] using this
    · simp
  · let t : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
      if h : (i : ℕ) < j then c ⟨(j : ℕ) - i - 1, by omega⟩ else 0
    obtain ⟨ξ, hξ⟩ := exists_mat_eq (M := t) (by simp [Matrix.trace, t])
    refine ⟨⟨ξ, mem_ker_ad.2 ?_⟩, funext fun k ↦ ?_⟩
    · rw [he, hξ]
      ext i j
      rw [jordan_mul, mul_jordan]
      split_ifs with h₁ h₂ <;> simp only [t, Matrix.of_apply] <;> split_ifs <;>
        first | rfl | omega | (congr 2; omega)
    · simp [row, hξ, t]

/-- The scaling that carries the transpose of the Jordan block to `lower n`. -/
def weight (n : ℕ) (i : Fin n) : ℂ :=
  ∏ k ∈ Finset.range i, ((k : ℂ) + 1) * ((n : ℂ) - (k + 1))

/-- The weights do not vanish. -/
theorem weight_ne_zero (i : Fin n) : weight n i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun k hk ↦ mul_ne_zero (Nat.cast_add_one_ne_zero k) ?_
  rw [sub_ne_zero, ← Nat.cast_add_one]
  exact fun h ↦ absurd (Nat.cast_injective h) (by have := Finset.mem_range.1 hk; omega)

/-- The lower nilpotent is the transpose of the Jordan block, rescaled. -/
theorem lower_eq :
    lower n =
      Matrix.diagonal (weight n) * (jordan n)ᵀ * Matrix.diagonal (fun i ↦ (weight n i)⁻¹) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  simp only [lower, jordan, Matrix.of_apply]
  split_ifs with h
  · have hw : weight n i = weight n j * ((i : ℂ) * ((n : ℂ) - i)) := by
      rw [weight, ← h, Finset.prod_range_succ, weight]
      push_cast
      ring
    rw [hw, mul_one]
    field_simp [weight_ne_zero j]
  · simp

/-- The centraliser of the lower nilpotent in `𝔰𝔩_{m+1}` has dimension `m`. -/
theorem finrank_ker_ad_lower {e f : Lie (m + 1)} (he : mat e = jordan (m + 1))
    (hf : mat f = lower (m + 1)) :
    finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) f)) = m := by
  let d := weight (m + 1)
  let D := Matrix.diagonal d
  let D' := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hD'D : D' * D = 1 := by
    simp [D, D', Matrix.diagonal_mul_diagonal, d, weight_ne_zero]
  let σ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ →ₗ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    { toFun := fun a ↦ D * aᵀ * D'
      map_add' := fun a b ↦ by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a ↦ by simp [Matrix.transpose_smul] }
  have hσmul : ∀ a b, σ (a * b) = σ b * σ a := fun a b ↦ by
    change D * (a * b)ᵀ * D' = D * bᵀ * D' * (D * aᵀ * D')
    calc _ = D * bᵀ * (D' * D) * aᵀ * D' := by
          rw [hD'D, Matrix.transpose_mul]
          simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hσtr : ∀ a, (σ a).trace = a.trace := fun a ↦ by
    change (D * aᵀ * D').trace = _
    rw [Matrix.trace_mul_cycle, hD'D, one_mul, Matrix.trace_transpose]
  let φ : Lie (m + 1) →ₗ[ℂ] Lie (m + 1) :=
    (matEquiv.symm.toLinearMap).comp ((σ.comp mat).codRestrict _ fun ξ ↦
      LinearMap.mem_ker.2 ((hσtr _).trans (trace_mat ξ)))
  have hφ : ∀ ξ, mat (φ ξ) = σ (mat ξ) := fun ξ ↦ mat_matEquiv_symm _
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ by
    refine mat_injective (Matrix.ext fun i j ↦ ?_)
    have h := congrFun₂ ((hφ ξ).symm.trans (congrArg mat hξ)) j i
    simpa [σ, D, D', Matrix.mul_diagonal, Matrix.diagonal_mul, d, weight_ne_zero] using h
  have hσJ : σ (jordan (m + 1)) = lower (m + 1) := lower_eq.symm
  have hsurj : Function.Surjective φ := LinearMap.injective_iff_surjective.1 hinj
  have hker : (LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) e)).map φ =
      LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) f) := by
    have hiff : ∀ ξ, φ ξ ∈ LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) f) ↔
        ξ ∈ LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) e) := fun ξ ↦ by
      have hl : φ ⁅ξ, e⁆ = ⁅f, φ ξ⁆ := mat_injective (by
        rw [hφ, mat_lie, mat_lie, map_sub, hσmul, hσmul, he, hσJ, hφ, hf])
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← hl,
        map_eq_zero_iff φ hinj, ← lie_skew, neg_eq_zero]
    refine le_antisymm ?_ fun η hη ↦ ?_
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact (hiff ξ).2 hξ
    · obtain ⟨ξ, rfl⟩ := hsurj η
      exact ⟨ξ, (hiff ξ).1 hη, rfl⟩
  rw [← hker, ← (Submodule.equivMapOfInjective φ hinj _).finrank_eq, finrank_ker_ad_jordan he]

/-- The Jordan block of `𝔰𝔩_{m+1}`, `m ≥ 1`, is in an `𝔰𝔩₂`-triple and is regular, and the lower
member of the triple has centraliser of dimension `m`. -/
theorem exists_jordanTriple (hm : 0 < m) :
    ∃ e h f : Lie (m + 1), mat e = jordan (m + 1) ∧ mat h = neutral (m + 1) ∧
      mat f = lower (m + 1) ∧ IsSl2Triple h e f ∧
      finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) e)) =
        LieAlgebra.rank ℂ (Lie (m + 1)) ∧
      finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (Lie (m + 1)) f)) = m := by
  obtain ⟨e, he⟩ := exists_mat_eq (M := jordan (m + 1)) (by simp [Matrix.trace, jordan])
  obtain ⟨f, hf⟩ := exists_mat_eq (M := lower (m + 1)) (by simp [Matrix.trace, lower])
  have hcomm : jordan (m + 1) * lower (m + 1) - lower (m + 1) * jordan (m + 1) =
      neutral (m + 1) := by
    ext i j
    rw [Matrix.sub_apply, jordan_mul, mul_jordan]
    rcases eq_or_ne i j with rfl | hij
    · have h₁ : (if h : (i : ℕ) + 1 < m + 1 then lower (m + 1) ⟨i + 1, h⟩ i else 0) =
          ((i : ℂ) + 1) * (m - i) := by
        split_ifs with h
        · simp [lower]
        · simp [show (i : ℕ) = m by omega]
      have h₂ : (if 0 < (i : ℕ) then lower (m + 1) i ⟨i - 1, by omega⟩ else 0) =
          (i : ℂ) * ((m + 1 : ℕ) - i) := by
        split_ifs with h
        · simp [lower, show (i : ℕ) - 1 + 1 = i by omega]
        · simp [show (i : ℕ) = 0 by omega]
      rw [h₁, h₂, neutral, Matrix.diagonal_apply_eq]
      push_cast
      ring
    · rw [neutral, Matrix.diagonal_apply_ne _ hij]
      have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp only [lower, Matrix.of_apply]
      split_ifs <;> first | omega | simp
  have hh : mat ⁅e, f⁆ = neutral (m + 1) := by rw [mat_lie, he, hf, hcomm]
  refine ⟨e, ⁅e, f⁆, f, he, hh, hf, ⟨fun h0 ↦ ?_, rfl, mat_injective ?_, mat_injective ?_⟩,
    (finrank_ker_ad_jordan he).trans (rank_eq m).symm, finrank_ker_ad_lower he hf⟩
  · have h := congrFun₂ ((hh.symm.trans (congrArg mat h0)).trans (map_zero _)) 0 0
    simp [neutral, hm.ne'] at h
  · rw [mat_lie, map_nsmul, hh, he, neutral]
    ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [jordan, Matrix.of_apply, Matrix.smul_apply]
    split_ifs with h
    · rw [← h]
      push_cast
      ring
    · simp
  · rw [mat_lie, map_neg, map_nsmul, hh, hf, neutral]
    ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [lower, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply]
    split_ifs with h
    · rw [← h]
      push_cast
      ring
    · simp

end ComplexAlgebraicGroup.SpecialLinearLie

end

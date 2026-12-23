/-
Nondegenerate integer symmetric matrices are stably congruent to diagonal ones.
-/
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Congruence
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Diagonal
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.LinearCombination

/-!
# Stable diagonalisation of nondegenerate symmetric integer matrices

A symmetric integer matrix with nonzero determinant becomes congruent over `ℤ` to a diagonal
matrix once a diagonal block with nonzero entries is added.

An element of order `p ^ k` of the discriminant group whose self-pairing has a numerator prime
to `p` becomes, after copies of some `⟨j⟩` and three units are added, an element whose
self-pairing is `±1` over its order; the line that it defines splits off. This lowers the
exponent of `p` and multiplies the determinant only by powers of `j`. The prime `2` is removed
first; for an odd prime `p` the number `j` can be an odd number less than `p`, so the primes are
removed from the largest down, and unimodular matrices are stably diagonal.

## Main results

* `StableDiagonal.exists_split`
* `StableDiagonal.exists_stable_diagonal_of_det_ne_zero`
-/

namespace StableDiagonal

open Matrix Canon

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix is congruent to a diagonal one after a diagonal block with nonzero entries is
added. -/
def IsStablyDiagonal (A : Matrix ι ι ℤ) : Prop :=
  ∃ (n : ℕ) (e : Fin n → ℤ) (k : ℕ) (g : Fin k → ℤ), (∀ i, e i ≠ 0) ∧
    MatrixCongruent (Matrix.fromBlocks A 0 0 (diagonal e)) (diagonal g)

/-- A diagonal matrix may be indexed by an initial segment of `ℕ`. -/
theorem matrixCongruent_diagonal_fin (d : ι → ℤ) :
    MatrixCongruent (diagonal d) (diagonal (d ∘ (Fintype.equivFin ι).symm)) := by
  simpa [submatrix_diagonal_equiv] using
    MatrixCongruent.of_equiv (diagonal d) (Fintype.equivFin ι).symm

/-- Congruent matrices are stably diagonal together. -/
theorem IsStablyDiagonal.congr {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (h : MatrixCongruent A B)
    (hB : IsStablyDiagonal B) : IsStablyDiagonal A := by
  obtain ⟨n, e, k, g, he, hg⟩ := hB
  exact ⟨n, e, k, g, he, (h.fromBlocks (.refl _)).trans hg⟩

/-- An added diagonal block may be forgotten. -/
theorem IsStablyDiagonal.of_fromBlocks {A : Matrix ι ι ℤ} {d : κ → ℤ} (hd : ∀ i, d i ≠ 0)
    (h : IsStablyDiagonal (Matrix.fromBlocks A 0 0 (diagonal d))) : IsStablyDiagonal A := by
  obtain ⟨n, e, k, g, he, hg⟩ := h
  let q := Fintype.equivFin (κ ⊕ Fin n)
  refine ⟨_, Sum.elim d e ∘ q.symm, k, g, fun i => ?_, MatrixCongruent.trans ?_ hg⟩
  · rcases hi : q.symm i with a | a <;> simp [Function.comp, hi, hd, he]
  · let ρ : (ι ⊕ κ) ⊕ Fin n ≃ ι ⊕ Fin (Fintype.card (κ ⊕ Fin n)) :=
      (Equiv.sumAssoc _ _ _).trans ((Equiv.refl ι).sumCongr q)
    have hρ : (Matrix.fromBlocks A 0 0 (diagonal (Sum.elim d e ∘ q.symm))).submatrix ρ ρ =
        Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (diagonal d)) 0 0 (diagonal e) := by
      ext ((a | a) | a) ((b | b) | b) <;>
        simp [ρ, diagonal_apply, q.injective.eq_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
    exact hρ ▸ MatrixCongruent.of_equiv _ ρ

/-- A diagonal entry may be added. -/
theorem IsStablyDiagonal.add_diagonal {A : Matrix ι ι ℤ} (h : IsStablyDiagonal A)
    (c : κ → ℤ) : IsStablyDiagonal (Matrix.fromBlocks A 0 0 (diagonal c)) := by
  obtain ⟨n, e, k, g, he, hg⟩ := h
  refine ⟨n, e, _, _, he, MatrixCongruent.trans ?_
    ((hg.fromBlocks (MatrixCongruent.refl (diagonal c))).trans
      (Matrix.fromBlocks_diagonal g c ▸ matrixCongruent_diagonal_fin (Sum.elim g c)))⟩
  let ρ : (ι ⊕ Fin n) ⊕ κ ≃ (ι ⊕ κ) ⊕ Fin n := (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl ι).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  have hρ : (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (diagonal c)) 0 0
      (diagonal e)).submatrix ρ ρ =
        Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (diagonal e)) 0 0 (diagonal c) := by
    ext ((a | a) | a) ((b | b) | b) <;> simp [ρ]
  exact hρ ▸ MatrixCongruent.of_equiv _ ρ

/-- A unimodular matrix is stably diagonal. -/
theorem isStablyDiagonal_of_isUnit {A : Matrix ι ι ℤ} (hA : A.IsSymm) (hu : IsUnit A.det) :
    IsStablyDiagonal A := by
  obtain ⟨n, e, g, P, he, -, hP, hPg⟩ := exists_stable_diagonal_of_unimodular hA hu
  exact ⟨n, e, _, _, fun i => (he i).ne_zero,
    (hPg ▸ MatrixCongruent.of_isUnit_det _ hP).trans (matrixCongruent_diagonal_fin g)⟩

/-- The index types of congruent integer matrices have the same size. -/
theorem card_eq_of_matrixCongruent {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (h : MatrixCongruent A B) : Fintype.card ι = Fintype.card κ := by
  obtain ⟨P, Q, hPQ, hQP, -⟩ := h
  have := trace_mul_comm P Q
  rw [hPQ, hQP, trace_one, trace_one] at this
  exact_mod_cast this

/-- Congruent integer matrices have determinants of equal absolute value. -/
theorem natAbs_det_eq {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (h : MatrixCongruent A B) :
    A.det.natAbs = B.det.natAbs := by
  have e := Fintype.equivOfCardEq (card_eq_of_matrixCongruent h)
  obtain ⟨P, Q, hPQ, hQP, hB⟩ := h.trans (MatrixCongruent.of_equiv B e)
  have hdet : IsUnit P.det := isUnit_det_of_right_inverse hPQ
  rw [← det_submatrix_equiv_self e B, ← hB, det_mul, det_mul, det_transpose, Int.natAbs_mul,
    Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hdet, one_mul, mul_one]

/-- A vector `V` with `M V = c W` and `W ⬝ V = 1` splits off the entry `c`; vectors orthogonal to
it move to the remaining block. -/
theorem exists_split {M : Matrix ι ι ℤ} (hM : M.IsSymm) {V W : ι → ℤ} {c : ℤ} (hc : c ≠ 0)
    (hV : M *ᵥ V = c • W) (hWV : W ⬝ᵥ V = 1) :
    ∃ (q : ℕ) (A : Matrix (Fin q) (Fin q) ℤ), A.IsSymm ∧
      MatrixCongruent M (Matrix.fromBlocks A 0 0 (diagonal fun _ : Unit => c)) ∧
      ∀ (m : ℤ) (v w : ι → ℤ), M *ᵥ v = m • w → v ⬝ᵥ (M *ᵥ V) = 0 →
        ∃ v' w' : Fin q → ℤ, A *ᵥ v' = m • w' ∧ w' ⬝ᵥ v' = w ⬝ᵥ v := by
  let f : (ι → ℤ) →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ W
  have hf : ∀ u, f u = W ⬝ᵥ u := fun u => rfl
  let N := LinearMap.ker f
  let b := Module.finBasis ℤ N
  let Φ : (N × ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
    { toFun := fun x => x.1 + x.2 • V
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
                                abel
      map_smul' := fun t x => by simp [smul_add, smul_smul, -zsmul_eq_mul]
      invFun := fun u => (⟨u - f u • V, by
        simp [N, hf, hWV, dotProduct_sub, dotProduct_smul, -zsmul_eq_mul]⟩, f u)
      left_inv := fun x => by
        have h0 : f (x.1 + x.2 • V) = x.2 := by
          have : f x.1 = 0 := x.1.2
          simp only [map_add, map_smul, this, hf V, hWV, smul_eq_mul, mul_one, zero_add]
        refine Prod.ext (Subtype.ext ?_) h0
        show (x.1 : ι → ℤ) + x.2 • V - f (x.1 + x.2 • V) • V = x.1
        rw [h0, add_sub_cancel_right]
      right_inv := fun u => by simp }
  let B := (b.prod (Module.Basis.singleton Unit ℤ)).map Φ
  have hinl : ∀ i, B (Sum.inl i) = (b i : ι → ℤ) := fun i => by simp [B, Φ]
  have hinr : ∀ i, B (Sum.inr i) = V := fun i => by simp [B, Φ]
  let P := (Pi.basisFun ℤ ι).toMatrix B
  have hP : ∀ x i, P x i = B i x := fun x i => by simp [P, Module.Basis.toMatrix_apply]
  have hent : ∀ i j, (Pᵀ * M * P) i j = B i ⬝ᵥ M *ᵥ B j := fun i j => by
    simp only [Matrix.mul_apply, transpose_apply, hP, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hsym : ∀ u u', u ⬝ᵥ M *ᵥ u' = u' ⬝ᵥ M *ᵥ u := fun u u' => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  have hcross : ∀ i, (b i : ι → ℤ) ⬝ᵥ M *ᵥ V = 0 := fun i => by
    rw [hV, dotProduct_smul, dotProduct_comm, ← hf, (b i).2, smul_zero]
  let A : Matrix (Fin _) (Fin _) ℤ := Matrix.of fun i j => (b i : ι → ℤ) ⬝ᵥ M *ᵥ (b j)
  refine ⟨_, A, Matrix.ext fun i j => hsym _ _, ?_, fun m v w hvw horth => ?_⟩
  · refine ⟨P, B.toMatrix (Pi.basisFun ℤ ι), Module.Basis.toMatrix_mul_toMatrix_flip _ _,
      Module.Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
    ext (i | i) (j | j)
    · simp [hent, hinl, A]
    · simp [hent, hinl, hinr, hcross]
    · simp [hent, hinl, hinr, hsym V, hcross]
    · simp only [hent, hinr, fromBlocks_apply₂₂, diagonal_apply, Subsingleton.elim i j, if_true]
      rw [hV, dotProduct_smul, dotProduct_comm, hWV, smul_eq_mul, mul_one]
  · have hfv : f v = 0 := by
      rw [hV, dotProduct_smul, dotProduct_comm, smul_eq_mul] at horth
      exact (mul_eq_zero.1 horth).resolve_left hc
    let v₀ : N := ⟨v, hfv⟩
    have hsum : ∑ i, b.repr v₀ i • (b i : ι → ℤ) = v := by
      have := congrArg (Subtype.val : N → ι → ℤ) (b.sum_repr v₀)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this
    refine ⟨fun i => b.repr v₀ i, fun i => (b i : ι → ℤ) ⬝ᵥ w, funext fun i => ?_, ?_⟩
    · calc (A *ᵥ fun i => b.repr v₀ i) i
          = (b i : ι → ℤ) ⬝ᵥ M *ᵥ ∑ j, b.repr v₀ j • (b j : ι → ℤ) := by
            simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
            simp only [mulVec, dotProduct, A, Matrix.of_apply]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = m * ((b i : ι → ℤ) ⬝ᵥ w) := by rw [hsum, hvw, dotProduct_smul, smul_eq_mul]
    · conv_rhs => rw [← hsum]
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, dotProduct_comm w]

/-- An element with self-pairing `a / m` with `u² a j ≡ ± 1` modulo `m` splits off, at the cost of
a power of `j` in the determinant. -/
theorem exists_step {M : Matrix ι ι ℤ} (hM : M.IsSymm) {m j : ℕ} (hm : m ≠ 0) (hj : j ≠ 0)
    {v w : ι → ℤ} (hv : M *ᵥ v = (m : ℤ) • w) (u ε : ℤ) (hε : IsUnit ε)
    (hdvd : (m : ℤ) ∣ u ^ 2 * (w ⬝ᵥ v) * j - ε) :
    ∃ (q r : ℕ) (A : Matrix (Fin q) (Fin q) ℤ), A.IsSymm ∧
      A.det.natAbs * (m * j) = M.det.natAbs * j ^ r ∧
      (IsStablyDiagonal A → IsStablyDiagonal M) ∧
      ∀ v' w' : ι → ℤ, M *ᵥ v' = (m : ℤ) • w' → v' ⬝ᵥ (M *ᵥ v) = 0 →
        ∃ v'' w'' : Fin q → ℤ, A *ᵥ v'' = (m : ℤ) • w'' ∧ w'' ⬝ᵥ v'' = w' ⬝ᵥ v' := by
  obtain ⟨s, hs⟩ := hdvd
  let r := ((-s) % (j : ℤ)).toNat
  obtain ⟨t, ht⟩ : (j : ℤ) ∣ r + s := by
    have h := Int.toNat_of_nonneg (Int.emod_nonneg (-s) (by exact_mod_cast hj : (j : ℤ) ≠ 0))
    refine ⟨-((-s) / j), ?_⟩
    linear_combination h + (Int.emod_add_mul_ediv (-s) j)
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℤ, z 0 ^ 2 - z 1 ^ 2 + z 2 ^ 2 = -t := by
    rcases Int.even_or_odd (-t) with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact ⟨![l, l - 1, 1], by simp; linear_combination -hl⟩
    · exact ⟨![l + 1, l, 0], by simp; linear_combination -hl⟩
  let σ : Fin 3 → ℤ := ![1, -1, 1]
  let d : Fin r ⊕ Fin 3 → ℤ := Sum.elim (fun _ => j) σ
  let M' := Matrix.fromBlocks M 0 0 (diagonal d)
  let c : ℤ := m * j
  let V : ι ⊕ (Fin r ⊕ Fin 3) → ℤ :=
    Sum.elim ((j * u) • v) (Sum.elim (fun _ => (m : ℤ)) (fun i => c * z i))
  let W : ι ⊕ (Fin r ⊕ Fin 3) → ℤ :=
    Sum.elim (u • w) (Sum.elim (fun _ => 1) fun i => σ i * z i)
  have hMV : M' *ᵥ V = c • W := by
    rw [fromBlocks_mulVec]
    funext a
    rcases a with a | a | a
    · have := congrFun hv a
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp [V, W, c, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_smul, this, -zsmul_eq_mul]
      ring
    · simp [V, W, c, d, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_diagonal]
      ring
    · simp [V, W, c, d, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_diagonal]
      ring
  have hWV : W ⬝ᵥ V = ε := by
    simp only [V, W, sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_three, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, one_mul, nsmul_eq_mul, σ, c]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [dotProduct] at hs
    linear_combination hs + (m : ℤ) * ht + (m : ℤ) * j * hz
  have hεε : ε * ε = 1 := Int.isUnit_mul_self hε
  have hd : ∀ i, d i ≠ 0 := by
    rintro (i | i)
    · simp [d, hj]
    · fin_cases i <;> simp [d, σ]
  have hM' : M'.IsSymm := hM.fromBlocks transpose_zero (isSymm_diagonal _)
  have hc : ε * c ≠ 0 := mul_ne_zero hε.ne_zero (by positivity)
  obtain ⟨q, A, hA, hcong, htrans⟩ := exists_split hM' (V := V) (W := ε • W) hc
    (by rw [hMV, smul_smul, mul_right_comm, hεε, one_mul])
    (by rw [smul_dotProduct, hWV, smul_eq_mul, hεε])
  refine ⟨q, r, A, hA, ?_, fun h => .of_fromBlocks hd (.congr hcong (h.add_diagonal _)),
    fun v' w' hv' horth => ?_⟩
  · have h := natAbs_det_eq hcong
    simp [M', d, σ, c, det_fromBlocks_zero₂₁, det_diagonal, Fintype.prod_sum_type,
      Fin.prod_univ_three, Int.natAbs_mul, Int.natAbs_pow,
      Int.isUnit_iff_natAbs_eq.1 hε] at h
    linarith
  · obtain ⟨v'', w'', h₁, h₂⟩ := htrans m (Sum.elim v' 0) (Sum.elim w' 0) (by
        rw [fromBlocks_mulVec]
        funext a
        rcases a with a | a <;> simp [hv']) (by
        rw [fromBlocks_mulVec]
        simp [V, Sum.elim_comp_inl, sumElim_dotProduct_sumElim, mulVec_smul,
          dotProduct_smul, horth, -zsmul_eq_mul])
    exact ⟨v'', w'', h₁, by simpa [sumElim_dotProduct_sumElim] using h₂⟩

/-- Two elements of the same order `p ^ k` with mutual pairing prime to `p`. -/
theorem exists_pair {p : ℕ} (hp : p.Prime) {M : Matrix ι ι ℤ} (hM : M.IsSymm) (h0 : M.det ≠ 0)
    (hpd : (p : ℤ) ∣ M.det) :
    ∃ (k : ℕ) (v w v' w' : ι → ℤ), 1 ≤ k ∧ M *ᵥ v = ((p ^ k : ℕ) : ℤ) • w ∧
      M *ᵥ v' = ((p ^ k : ℕ) : ℤ) • w' ∧ w ⬝ᵥ v' = w' ⬝ᵥ v ∧ ¬ (p : ℤ) ∣ w' ⬝ᵥ v := by
  classical
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  let S : ℕ → Prop := fun k => ∃ v : ι → ℤ, (∃ i, ¬ (p : ℤ) ∣ v i) ∧
    ∀ i, (p : ℤ) ^ k ∣ (M *ᵥ v) i
  have hbound : ∀ k, S k → (p : ℤ) ^ k ∣ M.det := by
    rintro k ⟨v, ⟨i, hi⟩, hk⟩
    have h : (p : ℤ) ^ k ∣ (M.adjugate *ᵥ (M *ᵥ v)) i :=
      Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hk j) _
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
    exact hpz.pow_dvd_of_dvd_mul_right k hi h
  have hle : ∀ k, S k → k ≤ M.det.natAbs := fun k hk => by
    have h : p ^ k ≤ M.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (by
      simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 (hbound k hk))
    exact (Nat.lt_pow_self hp.one_lt).le.trans h
  have h1 : S 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hdet : (M.map (Int.castRingHom (ZMod p))).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hpd
    obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 hdet
    refine ⟨fun i => (x i).val, ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
      exact ⟨i, fun h => hi (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
        simpa using this)⟩
    · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [mulVec, dotProduct] using congrFun hx i
  let k := Nat.findGreatest S M.det.natAbs
  have hk1 : 1 ≤ k := Nat.le_findGreatest (hle 1 h1) h1
  obtain ⟨v, ⟨i, hi⟩, hvk⟩ : S k := Nat.findGreatest_spec (hle 1 h1) h1
  have hmax : ∀ l, S l → l ≤ k := fun l hl => Nat.le_findGreatest (hle l hl) hl
  choose w hw using hvk
  obtain ⟨e, s, hs, hdet⟩ :=
    WfDvdMonoid.max_power_factor h0 hpz.irreducible
  have hke : k ≤ e := by
    have h := hbound k ⟨v, ⟨i, hi⟩, fun j => ⟨w j, hw j⟩⟩
    rw [hdet] at h
    exact (pow_dvd_pow_iff hpz.ne_zero hpz.not_isUnit).1 (hpz.pow_dvd_of_dvd_mul_right k hs h)
  let u : ι → ℤ := fun j => M.adjugate j i
  have hu : ∀ j, (M *ᵥ u) j = (p : ℤ) ^ e * (s * Pi.single (M := fun _ => ℤ) i 1 j) := fun j => by
    have h := congrFun (congrFun (mul_adjugate M) j) i
    rw [Matrix.smul_apply, Matrix.one_apply, hdet] at h
    rw [Pi.single_apply, ← mul_assoc]
    exact h
  have hdiv : ∀ f, f + k ≤ e → ∀ j, (p : ℤ) ^ f ∣ u j := by
    intro f
    induction f with
    | zero => simp
    | succ f ih =>
      intro hf
      choose u' hu' using ih (by omega)
      have hS : ∀ j, (p : ℤ) ^ (e - f) ∣ (M *ᵥ u') j := fun j => by
        refine ⟨s * Pi.single (M := fun _ => ℤ) i 1 j,
          mul_left_cancel₀ (pow_ne_zero f hpz.ne_zero) ?_⟩
        rw [← mul_assoc, ← pow_add, show f + (e - f) = e by omega, ← hu]
        simp [mulVec, dotProduct, Finset.mul_sum, hu', mul_left_comm]
      by_contra! hcon
      obtain ⟨j, hj⟩ := hcon
      have hj' : ¬ (p : ℤ) ∣ u' j := fun h => hj (by
        rw [hu', pow_succ]; exact mul_dvd_mul_left _ h)
      have := hmax _ ⟨u', ⟨j, hj'⟩, hS⟩
      omega
  choose v' hv' using hdiv (e - k) (by omega)
  have hv'w : M *ᵥ v' = ((p ^ k : ℕ) : ℤ) • (s • Pi.single i 1) := by
    funext j
    refine mul_left_cancel₀ (pow_ne_zero (e - k) hpz.ne_zero) ?_
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
    rw [← mul_assoc, ← pow_add, show e - k + k = e by omega, ← hu]
    simp [mulVec, dotProduct, Finset.mul_sum, hv', mul_left_comm]
  have hvw : M *ᵥ v = ((p ^ k : ℕ) : ℤ) • w := funext fun j => by simpa using hw j
  refine ⟨k, v, w, v', s • Pi.single i 1, hk1, hvw, hv'w, ?_, ?_⟩
  · refine mul_left_cancel₀ (pow_ne_zero k hpz.ne_zero) ?_
    have h : v' ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ v' := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
    rw [hvw, hv'w, dotProduct_smul, dotProduct_smul, dotProduct_comm, smul_eq_mul, smul_eq_mul,
      dotProduct_comm v] at h
    simpa using h
  · rw [smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    exact fun h => (hpz.dvd_or_dvd h).elim hs hi

/-- For an odd prime power some `± j`, `j` odd and less than the prime, turns a unit into a
square. -/
theorem exists_sign_multiplier {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    ∃ (j : ℕ) (u ε : ℤ), j < p ∧ Odd j ∧ IsUnit ε ∧
      ((p ^ k : ℕ) : ℤ) ∣ u ^ 2 * a * j - ε := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hunit : ∀ {b : ℤ}, ¬ (p : ℤ) ∣ b → IsUnit (b : ZMod (p ^ k)) := fun {b} hb =>
    (ZMod.coe_int_isUnit_iff_isCoprime b _).2 (by
      push_cast
      exact (((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hb).pow_left (m := k))
  obtain ⟨j, ε, hjp, hjo, hε, hn⟩ : ∃ (j : ℕ) (ε : ℤ), j < p ∧ Odd j ∧ IsUnit ε ∧
      ¬ IsSquare ((ε * j : ℤ) : ZMod p) := by
    by_cases hneg : IsSquare (-1 : ZMod p)
    · obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
        rw [ZMod.ringChar_zmod_n]; exact h2)
      rcases Nat.even_or_odd n.val with he | ho
      · refine ⟨p - n.val, 1, ?_, Nat.Odd.sub_even (ZMod.val_le n) (hp.odd_of_ne_two h2) he,
          isUnit_one, fun h => hn ?_⟩
        · refine Nat.sub_lt hp.pos (Nat.pos_of_ne_zero fun h => hn ?_)
          rw [(ZMod.val_eq_zero n).1 h]; exact IsSquare.zero
        · have := hneg.mul h
          simpa [Nat.cast_sub (ZMod.val_le n)] using this
      · exact ⟨n.val, 1, ZMod.val_lt n, ho, isUnit_one, by simpa using hn⟩
    · exact ⟨1, -1, hp.one_lt, odd_one, isUnit_one.neg, by simpa using hneg⟩
  have hεj : ¬ (p : ℤ) ∣ ε * j := fun h => hn (by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h]; exact IsSquare.zero)
  let A := (hunit ha).unit
  let N := (hunit hεj).unit
  by_cases hsq : IsSquare A
  · obtain ⟨B, hB⟩ := hsq
    refine ⟨1, ((B⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val, 1, hp.one_lt, odd_one, isUnit_one,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
    have : (B⁻¹ * B⁻¹ * A : (ZMod (p ^ k))ˣ) = 1 := by rw [hB]; group
    have := congrArg Units.val this
    simp [A, sq] at this ⊢
    linear_combination this
  · have hN : ¬ IsSquare N := fun h => hn (by
      have := (h.map (Units.coeHom _)).map
        (ZMod.castHom (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hk)) (ZMod p))
      simpa [N, ZMod.cast_mul (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hk)),
        ZMod.cast_intCast (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hk)),
        ZMod.cast_natCast (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 hk))] using this)
    have := ZMod.isCyclic_units_of_prime_pow p hp h2 k
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ k))ˣ)
    obtain ⟨x, hx⟩ := Subgroup.mem_zpowers_iff.1 (hg A)
    obtain ⟨y, hy⟩ := Subgroup.mem_zpowers_iff.1 (hg N)
    have hodd : ∀ {z : ℤ} {C}, g ^ z = C → ¬ IsSquare C → Odd z := fun {z C} hz hC =>
      Int.not_even_iff_odd.1 fun he => hC (hz ▸ he.isSquare_zpow g)
    have hAN : IsSquare (A * N) := by
      rw [← hx, ← hy, ← _root_.zpow_add]
      exact ((hodd hx hsq).add_odd (hodd hy hN)).isSquare_zpow g
    obtain ⟨B, hB⟩ := hAN
    refine ⟨j, ((B⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val, ε, hjp, hjo, hε,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
    have : (B⁻¹ * B⁻¹ * (A * N) : (ZMod (p ^ k))ˣ) = 1 := by rw [hB]; group
    have := congrArg Units.val this
    have hεε : (ε : ZMod (p ^ k)) * ε = 1 := by
      rw [← Int.cast_mul, Int.isUnit_mul_self hε, Int.cast_one]
    simp [A, N, sq] at this ⊢
    linear_combination (ε : ZMod (p ^ k)) * this -
      ((B⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 * (a : ZMod (p ^ k)) * (j : ZMod (p ^ k)) * hεε

/-- An element of order `p ^ k` lowers the exponent of `p` by `k`. -/
theorem exists_step_prime {p : ℕ} (hp : p.Prime) {M : Matrix ι ι ℤ} (hM : M.IsSymm)
    (h0 : M.det ≠ 0) {k j : ℕ} (hj : ¬ p ∣ j) {v w : ι → ℤ}
    (hv : M *ᵥ v = ((p ^ k : ℕ) : ℤ) • w) (u ε : ℤ) (hε : IsUnit ε)
    (hdvd : ((p ^ k : ℕ) : ℤ) ∣ u ^ 2 * (w ⬝ᵥ v) * j - ε) :
    ∃ (q : ℕ) (A : Matrix (Fin q) (Fin q) ℤ), A.IsSymm ∧ A.det ≠ 0 ∧
      A.det.natAbs.factorization p + k = M.det.natAbs.factorization p ∧
      (∀ l, l.Prime → l ∣ A.det.natAbs → l ∣ M.det.natAbs ∨ l ∣ j) ∧
      (IsStablyDiagonal A → IsStablyDiagonal M) ∧
      ∀ v' w' : ι → ℤ, M *ᵥ v' = ((p ^ k : ℕ) : ℤ) • w' → v' ⬝ᵥ (M *ᵥ v) = 0 →
        ∃ v'' w'' : Fin q → ℤ, A *ᵥ v'' = ((p ^ k : ℕ) : ℤ) • w'' ∧ w'' ⬝ᵥ v'' = w' ⬝ᵥ v' := by
  have hj0 : j ≠ 0 := fun h => hj (h ▸ dvd_zero p)
  have hm : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨q, r, A, hA, hdet, hgood, htrans⟩ := exists_step hM hm hj0 hv u ε hε hdvd
  have hD : M.det.natAbs ≠ 0 := Int.natAbs_ne_zero.2 h0
  have hA0 : A.det.natAbs ≠ 0 := fun h => by
    rw [h, zero_mul] at hdet
    exact mul_ne_zero hD (pow_ne_zero r hj0) hdet.symm
  refine ⟨q, A, hA, Int.natAbs_ne_zero.1 hA0, ?_, fun l hl hlA => ?_, hgood, htrans⟩
  · have h := congrArg (fun n => n.factorization p) hdet
    simp only [Nat.factorization_mul hA0 (mul_ne_zero hm hj0), Nat.factorization_mul hm hj0,
      Nat.factorization_mul hD (pow_ne_zero r hj0), Nat.factorization_pow] at h
    simpa [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hj] using h
  · exact (hl.dvd_mul.1 (hdet ▸ dvd_mul_of_dvd_left hlA _)).imp_right hl.dvd_of_dvd_pow

/-- Matrices of odd determinant are stably diagonal. -/
theorem isStablyDiagonal_of_odd : ∀ (n q : ℕ) (M : Matrix (Fin q) (Fin q) ℤ), M.IsSymm →
    M.det ≠ 0 → Odd M.det.natAbs → (∀ l, l.Prime → l ∣ M.det.natAbs → l < n) →
    IsStablyDiagonal M := by
  intro n
  induction n with
  | zero =>
    intro q M hM _ _ hl
    refine isStablyDiagonal_of_isUnit hM (Int.isUnit_iff_natAbs_eq.2 ?_)
    by_contra h1
    obtain ⟨l, hl1, hl2⟩ := Nat.exists_prime_and_dvd h1
    exact absurd (hl l hl1 hl2) (Nat.not_lt_zero l)
  | succ p ih =>
    intro q M
    induction hN : M.det.natAbs.factorization p using Nat.strong_induction_on
      generalizing q M with
    | _ N ihN =>
      intro hM h0 hodd hl
      by_cases hp : p.Prime ∧ p ∣ M.det.natAbs
      swap
      · refine ih q M hM h0 hodd fun l hl' hd => lt_of_le_of_ne (Nat.lt_succ_iff.1 (hl l hl' hd))
          fun e => hp (e ▸ ⟨hl', hd⟩)
      obtain ⟨hp, hpd⟩ := hp
      have h2 : p ≠ 2 := fun h => Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 (h ▸ hpd))
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      obtain ⟨k, v, w, v', w', hk, hv, hv', hsymm, hb⟩ :=
        exists_pair hp hM h0 (Int.natCast_dvd.2 hpd)
      obtain ⟨v₁, w₁, hv₁, ha⟩ : ∃ v₁ w₁, M *ᵥ v₁ = ((p ^ k : ℕ) : ℤ) • w₁ ∧
          ¬ (p : ℤ) ∣ w₁ ⬝ᵥ v₁ := by
        by_contra! hcon
        have h1 := hcon v w hv
        have h2' := hcon v' w' hv'
        have h3 := hcon (v + v') (w + w') (by rw [mulVec_add, hv, hv', smul_add])
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hsymm] at h3
        have h4 : (p : ℤ) ∣ 2 * (w' ⬝ᵥ v) := by
          have := dvd_sub h3 (dvd_add h1 h2')
          rw [add_sub_assoc] at this
          have e : 2 * (w' ⬝ᵥ v) = w ⬝ᵥ v + w' ⬝ᵥ v +
              (w' ⬝ᵥ v + w' ⬝ᵥ v' - (w ⬝ᵥ v + w' ⬝ᵥ v')) := by ring
          rw [e]
          exact this
        refine (hpz.dvd_or_dvd h4).elim (fun h => h2 ?_) hb
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)
      obtain ⟨j, u, ε, hjp, hjo, hε, hdvd⟩ := exists_sign_multiplier hp h2 hk ha
      obtain ⟨q', A, hA, hA0, hfac, hpr, hgood, -⟩ := exists_step_prime hp hM h0
        (fun h => absurd (Nat.le_of_dvd hjo.pos h) (not_le.2 hjp)) hv₁ u ε hε hdvd
      refine hgood (ihN _ (by omega) q' A rfl hA hA0 ?_ fun l hl' hd => ?_)
      · refine Nat.not_even_iff_odd.1 fun he => ?_
        rcases hpr 2 Nat.prime_two (even_iff_two_dvd.1 he) with h | h
        · exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 h)
        · exact Nat.not_even_iff_odd.2 hjo (even_iff_two_dvd.2 h)
      · rcases hpr l hl' hd with h | h
        · exact hl l hl' h
        · exact (Nat.le_of_dvd hjo.pos h).trans_lt (hjp.trans (Nat.lt_succ_self p))

/-- A unit modulo a power of two has an odd inverse. -/
theorem exists_odd_multiplier {k : ℕ} (hk : 1 ≤ k) {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) :
    ∃ j : ℕ, ¬ 2 ∣ j ∧ ((2 ^ k : ℕ) : ℤ) ∣ (1 : ℤ) ^ 2 * a * j - 1 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hu : IsUnit (a : ZMod (2 ^ k)) := (ZMod.coe_int_isUnit_iff_isCoprime a _).2 (by
    push_cast
    exact (Int.prime_two.coprime_iff_not_dvd.2 ha).pow_left (m := k))
  let J := ((hu.unit⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k))
  have h : ((2 ^ k : ℕ) : ℤ) ∣ (1 : ℤ) ^ 2 * a * J.val - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [J]
  refine ⟨J.val, fun h2 => ?_, h⟩
  have h1 : (2 : ℤ) ∣ (1 : ℤ) ^ 2 * a * J.val - 1 :=
    (by exact_mod_cast dvd_pow_self 2 (Nat.one_le_iff_ne_zero.1 hk) :
      (2 : ℤ) ∣ ((2 ^ k : ℕ) : ℤ)).trans h
  have := dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 h2) ((1 : ℤ) ^ 2 * a)) h1
  norm_num at this

/-- Every nondegenerate symmetric integer matrix is stably diagonal. -/
theorem isStablyDiagonal_of_det_ne_zero : ∀ (q : ℕ) (M : Matrix (Fin q) (Fin q) ℤ), M.IsSymm →
    M.det ≠ 0 → IsStablyDiagonal M := by
  intro q M
  induction hN : M.det.natAbs.factorization 2 using Nat.strong_induction_on generalizing q M with
  | _ N ih =>
    intro hM h0
    by_cases h2 : 2 ∣ M.det.natAbs
    swap
    · refine isStablyDiagonal_of_odd (M.det.natAbs + 1) q M hM h0
        (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h2)) fun l _ hl =>
          Nat.lt_succ_of_le (Nat.le_of_dvd (Int.natAbs_pos.2 h0) hl)
    obtain ⟨k, v, w, v', w', hk, hv, hv', hsymm, hb⟩ :=
      exists_pair Nat.prime_two hM h0 (Int.natCast_dvd.2 h2)
    by_cases hodd : ∃ v₁ w₁, M *ᵥ v₁ = ((2 ^ k : ℕ) : ℤ) • w₁ ∧ ¬ (2 : ℤ) ∣ w₁ ⬝ᵥ v₁
    · obtain ⟨v₁, w₁, hv₁, ha⟩ := hodd
      obtain ⟨j, hj, hdvd⟩ := exists_odd_multiplier hk ha
      obtain ⟨q', A, hA, hA0, hfac, -, hgood, -⟩ :=
        exists_step_prime Nat.prime_two hM h0 hj hv₁ 1 1 isUnit_one hdvd
      exact hgood (ih _ (by omega) q' A rfl hA hA0)
    push Not at hodd
    have ha : (2 : ℤ) ∣ w ⬝ᵥ v := hodd v w hv
    have ha' : (2 : ℤ) ∣ w' ⬝ᵥ v' := hodd v' w' hv'
    set m : ℕ := 2 ^ k with hm
    let M' := Matrix.fromBlocks M 0 0 (diagonal fun _ : Unit => (m : ℤ))
    have hM' : M'.IsSymm := hM.fromBlocks transpose_zero (isSymm_diagonal _)
    have hdet' : M'.det = M.det * m := by simp [M', det_fromBlocks_zero₂₁]
    have hm0 : m ≠ 0 := by positivity
    have h0' : M'.det ≠ 0 := by
      rw [hdet']; exact mul_ne_zero h0 (by exact_mod_cast hm0)
    have hfac' : M'.det.natAbs.factorization 2 = M.det.natAbs.factorization 2 + k := by
      rw [hdet', Int.natAbs_mul, Int.natAbs_natCast,
        Nat.factorization_mul (Int.natAbs_ne_zero.2 h0) hm0, hm, Nat.factorization_pow]
      simp [Nat.prime_two.factorization_self]
    let a := w ⬝ᵥ v
    let b := w' ⬝ᵥ v
    let v₁ : Fin q ⊕ Unit → ℤ := Sum.elim v 1
    let w₁ : Fin q ⊕ Unit → ℤ := Sum.elim w 1
    let v₂ : Fin q ⊕ Unit → ℤ := Sum.elim ((a + 1) • v' - b • v) fun _ => -b
    let w₂ : Fin q ⊕ Unit → ℤ := Sum.elim ((a + 1) • w' - b • w) fun _ => -b
    have hv₁ : M' *ᵥ v₁ = (m : ℤ) • w₁ := by
      rw [fromBlocks_mulVec]
      funext x
      rcases x with x | x <;> simp [v₁, w₁, hv]
    have hv₂ : M' *ᵥ v₂ = (m : ℤ) • w₂ := by
      rw [fromBlocks_mulVec]
      funext x
      rcases x with x | x
      · simp [v₂, w₂, mulVec_sub, mulVec_smul, hv, hv', -zsmul_eq_mul]
        ring
      · simp [v₂, w₂]
    have h11 : w₁ ⬝ᵥ v₁ = a + 1 := by simp [v₁, w₁, sumElim_dotProduct_sumElim, a]
    have h12 : v₂ ⬝ᵥ (M' *ᵥ v₁) = 0 := by
      rw [hv₁, dotProduct_smul, dotProduct_comm]
      simp [v₂, w₁, sumElim_dotProduct_sumElim, dotProduct_sub, dotProduct_smul, hsymm, a, b,
        -zsmul_eq_mul]
      right; ring
    have h22 : ¬ (2 : ℤ) ∣ w₂ ⬝ᵥ v₂ := fun h => by
      have e : w₂ ⬝ᵥ v₂ = (a + 1) ^ 2 * (w' ⬝ᵥ v') - (a + 1) * b ^ 2 := by
        simp [v₂, w₂, sumElim_dotProduct_sumElim, dotProduct_sub, sub_dotProduct,
          dotProduct_smul, smul_dotProduct, hsymm, a, b, -zsmul_eq_mul]
        ring
      rw [e] at h
      have h' := dvd_sub (dvd_mul_of_dvd_right ha' ((a + 1) ^ 2)) h
      rw [sub_sub_cancel] at h'
      rcases Int.prime_two.dvd_or_dvd h' with h' | h'
      · exact absurd (dvd_sub h' ha) (by norm_num [a])
      · exact hb (Int.prime_two.dvd_of_dvd_pow h')
    have ha1 : ¬ (2 : ℤ) ∣ w₁ ⬝ᵥ v₁ := fun h => by
      rw [h11] at h
      exact absurd (dvd_sub h ha) (by norm_num [a])
    obtain ⟨j, hj, hdvd⟩ := exists_odd_multiplier hk ha1
    obtain ⟨q', A, hA, hA0, hfac, -, hgood, htrans⟩ :=
      exists_step_prime Nat.prime_two hM' h0' hj hv₁ 1 1 isUnit_one hdvd
    obtain ⟨v₃, w₃, hv₃, h33⟩ := htrans v₂ w₂ hv₂ h12
    obtain ⟨j', hj', hdvd'⟩ := exists_odd_multiplier hk (h33.symm ▸ h22)
    obtain ⟨q'', A', hA', hA0', hfac'', -, hgood', -⟩ :=
      exists_step_prime Nat.prime_two hA hA0 hj' hv₃ 1 1 isUnit_one hdvd'
    exact .of_fromBlocks (fun _ => by exact_mod_cast hm0)
      (hgood (hgood' (ih _ (by omega) q'' A' rfl hA' hA0')))

/-- A symmetric integer matrix with nonzero determinant is, after nonzero entries are added on
the diagonal, congruent over `ℤ` to a diagonal matrix with nonzero entries. -/
theorem exists_stable_diagonal_of_det_ne_zero {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (h0 : A.det ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → ℤ) (g : ι ⊕ Fin n → ℤ) (P : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℤ),
      (∀ i, e i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ IsUnit P.det ∧
        Pᵀ * Matrix.fromBlocks A 0 0 (diagonal e) * P = diagonal g := by
  let q := (Fintype.equivFin ι).symm
  obtain ⟨n, e, k, g, he, hg⟩ := (isStablyDiagonal_of_det_ne_zero _ (A.submatrix q q)
    (hA.submatrix q) (by rwa [det_submatrix_equiv_self])).congr (MatrixCongruent.of_equiv A q)
  let φ := Fintype.equivOfCardEq (card_eq_of_matrixCongruent hg)
  have h := hg.trans (MatrixCongruent.of_equiv (diagonal g) φ)
  rw [submatrix_diagonal_equiv] at h
  obtain ⟨P, Q, hPQ, -, hP⟩ := h
  have hdet : IsUnit P.det := isUnit_det_of_right_inverse hPQ
  refine ⟨n, e, g ∘ φ, P, he, fun i hi => ?_, hdet, hP⟩
  have := congrArg det hP
  rw [det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_diagonal, det_diagonal,
    Finset.prod_eq_zero (f := g ∘ φ) (Finset.mem_univ i) hi] at this
  exact mul_ne_zero (mul_ne_zero hdet.ne_zero (mul_ne_zero h0
    (Finset.prod_ne_zero_iff.2 fun i _ => he i))) hdet.ne_zero this

end StableDiagonal

/-
Pairs of invertible matrices whose commutator is a scalar plus a matrix of rank one.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The pairs of matrices of the Ruijsenaars–Schneider system

The phase space of the trigonometric Ruijsenaars–Schneider system with coupling constant `t`
consists of pairs of invertible matrices whose commutator differs from `t` times the identity by a
matrix of rank one. Where the first matrix is diagonal with entries `x i`, the second is the Lax
matrix of the system, with entries `b j / (x i - t * x j)`: a Cauchy matrix.

## Main results

* `ComplementaryLemmas.RuijsenaarsSchneider.cauchy_det_ne_zero`: a Cauchy matrix is invertible.
* `ComplementaryLemmas.RuijsenaarsSchneider.exists_rank_commutator_sub_eq_one`: over an infinite field such
  pairs exist for every coupling constant other than `0` and `1`.
* `ComplementaryLemmas.RuijsenaarsSchneider.eq_of_rank_sub_le_one`: a matrix of size at least three is
  within rank one of one scalar matrix at most.
-/

open Matrix

namespace ComplementaryLemmas.RuijsenaarsSchneider

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k]

/-- The Cauchy matrix with entries `1 / (x i - y j)` has a non-zero determinant if the `x i` are
pairwise different, the `y j` are too, and no `x i` is a `y j`. -/
theorem cauchy_det_ne_zero {x y : n → k} (hx : x.Injective) (hy : y.Injective)
    (h : ∀ i j, x i ≠ y j) : (Matrix.of fun i j => (x i - y j)⁻¹).det ≠ 0 := by
  classical
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
  set P : Polynomial k := ∑ j, Polynomial.C (c j) * Lagrange.nodal (Finset.univ.erase j) y
  have hev : ∀ z, P.eval z = ∑ j, c j * ∏ l ∈ Finset.univ.erase j, (z - y l) := fun z => by
    simp [P, Polynomial.eval_finsetSum, Lagrange.eval_nodal]
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (Finset.univ.image x) ?_ ?_
    · rw [Finset.card_image_of_injective _ hx, ← Polynomial.mem_degreeLT]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← Polynomial.smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2 ?_)
      rw [Lagrange.degree_nodal]
      exact_mod_cast Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ j))
    · intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      have hi : ∑ j, (x i - y j)⁻¹ * c j = 0 := congrFun hc i
      rw [hev, ← mul_zero (∏ l, (x i - y l)), ← hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      field_simp [sub_ne_zero.2 (h i j)]
  funext j
  have hj := hev (y j)
  rw [hP, Polynomial.eval_zero, Finset.sum_eq_single j
    (fun l _ hl => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ j⟩) (sub_self _),
        mul_zero])
    (fun hj => absurd (Finset.mem_univ j) hj)] at hj
  refine (mul_eq_zero.1 hj.symm).resolve_right (Finset.prod_ne_zero_iff.2 fun l hl => ?_)
  exact sub_ne_zero.2 (hy.ne (Finset.ne_of_mem_erase hl).symm)

/-- In an infinite field there are as many non-zero numbers as wanted, pairwise different and such
that none is `t` times another or itself, for every `t` other than `1`. -/
theorem exists_generic [Infinite k] {t : k} (ht : t ≠ 1) :
    ∃ x : n → k, (∀ i, x i ≠ 0) ∧ x.Injective ∧ ∀ i j, x i ≠ t * x j := by
  classical
  set p : MvPolynomial n k := (∏ i, MvPolynomial.X i) *
    (∏ q ∈ Finset.univ.offDiag, (MvPolynomial.X q.1 - MvPolynomial.X q.2)) *
      ∏ q : n × n, (MvPolynomial.X q.1 - MvPolynomial.C t * MvPolynomial.X q.2)
  have hne : ∀ (i j : n) (s : k), i ≠ j ∨ s ≠ 1 →
      (MvPolynomial.X i - MvPolynomial.C s * MvPolynomial.X j : MvPolynomial n k) ≠ 0 := by
    intro i j s hs h0
    have h1 := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
    rcases eq_or_ne i j with rfl | hij
    · exact hs.elim (fun h => h rfl) fun h => h (sub_eq_zero.1 (by simpa using h1)).symm
    · simp [hij.symm] at h1
  have hp : p ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine Finset.prod_ne_zero_iff.2 fun q hq => ?_
    · exact MvPolynomial.X_ne_zero q
    · simpa using hne q.1 q.2 1 (Or.inl (Finset.mem_offDiag.1 hq).2.2)
    · exact hne q.1 q.2 t (Or.inr ht)
  obtain ⟨x, hx⟩ : ∃ x : n → k, MvPolynomial.eval x p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h x, map_zero])
  simp only [p, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, ne_eq,
    mul_eq_zero, not_or, Finset.prod_eq_zero_iff, not_exists, not_and] at hx
  refine ⟨x, fun i => hx.1.1 i (Finset.mem_univ i), fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hne
    exact hx.1.2 (i, j) (by simpa using hne) (sub_eq_zero.2 hij)
  · exact hx.2 (i, j) (Finset.mem_univ _) (sub_eq_zero.2 hij)

/-- **The Ruijsenaars–Schneider pairs.** Over an infinite field, for every size `n ≥ 1` and every
coupling constant `t` other than `0` and `1`, there are invertible matrices whose commutator differs
from `t` times the identity by a matrix of rank exactly one. -/
theorem exists_rank_commutator_sub_eq_one [Infinite k] [Nonempty n] {t : k} (h0 : t ≠ 0)
    (h1 : t ≠ 1) : ∃ X Y : GL n k,
      (((X * Y * X⁻¹ * Y⁻¹ : GL n k) : Matrix n n k) - t • (1 : Matrix n n k)).rank = 1 := by
  obtain ⟨x, hx0, hx, hxt⟩ := exists_generic (n := n) h1
  have hX : IsUnit (Matrix.diagonal x).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hx0 i).isUnit
  have hY : IsUnit (Matrix.of fun i j => (x i - t * x j)⁻¹).det :=
    (cauchy_det_ne_zero hx ((mul_right_injective₀ h0).comp hx) hxt).isUnit
  let X : GL n k := Matrix.GeneralLinearGroup.mk'' _ hX
  let Y : GL n k := Matrix.GeneralLinearGroup.mk'' _ hY
  have hXY : (X : Matrix n n k) * (Y : Matrix n n k) -
      t • ((Y : Matrix n n k) * (X : Matrix n n k)) =
        Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j
    have hij := sub_ne_zero.2 (hxt i j)
    simp only [X, Y, Matrix.GeneralLinearGroup.mk'', Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    change (Matrix.diagonal x * Matrix.of fun i j => (x i - t * x j)⁻¹) i j -
      t * ((Matrix.of fun i j => (x i - t * x j)⁻¹) * Matrix.diagonal x) i j = _
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.vecMulVec_apply]
    field_simp
  refine ⟨X, Y, ?_⟩
  have hfac : ((X * Y * X⁻¹ * Y⁻¹ : GL n k) : Matrix n n k) - t • (1 : Matrix n n k) =
      Matrix.vecMulVec (fun _ => 1) (fun _ => 1) * ((X⁻¹ * Y⁻¹ : GL n k) : Matrix n n k) := by
    rw [← hXY, sub_mul, Matrix.smul_mul]
    congr 1
    · simp [mul_assoc]
    · rw [← Units.val_mul, ← Units.val_mul]
      simp [mul_assoc]
  rw [hfac, Matrix.rank_mul_eq_left_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _))]
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  obtain ⟨i⟩ := ‹Nonempty n›
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have hi := congrFun (LinearMap.congr_fun h (Pi.single i 1)) i
  simp [Matrix.vecMulVec_apply] at hi

/-- A matrix of size at least three differs from one scalar matrix at most by a matrix of rank at
most one: the coupling constant can be read off. -/
theorem eq_of_rank_sub_le_one {g : Matrix n n k} {s t : k} (hn : 3 ≤ Fintype.card n)
    (hs : (g - s • (1 : Matrix n n k)).rank ≤ 1) (ht : (g - t • (1 : Matrix n n k)).rank ≤ 1) :
    s = t := by
  by_contra hst
  have h : LinearMap.range (LinearMap.id : (n → k) →ₗ[k] n → k) ≤
      LinearMap.range (g - s • (1 : Matrix n n k)).mulVecLin ⊔
        LinearMap.range (g - t • (1 : Matrix n n k)).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨(t - s)⁻¹ • v, rfl⟩, _, ⟨-((t - s)⁻¹ • v), rfl⟩, ?_⟩
    have hts := sub_ne_zero.2 (Ne.symm hst)
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg, LinearMap.id_apply]
    rw [← sub_eq_zero]
    have : (t - s) • (t - s)⁻¹ • v = v := smul_inv_smul₀ hts v
    rw [sub_smul] at this
    nth_rewrite 5 [← this]
    module
  have h' := (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [LinearMap.range_id, finrank_top, Module.finrank_fintype_fun_eq_card] at h'
  exact absurd (hn.trans (h'.trans (add_le_add hs ht))) (by norm_num)

end ComplementaryLemmas.RuijsenaarsSchneider

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Maps

/-!
# Generalized inverses of matrices of constant rank

A matrix over a commutative ring whose minors of size `n` generate the unit ideal and whose minors
of size `n + 1` vanish has a generalized inverse: a matrix `K` with `G * K * G = G`. So `G * K` is
an idempotent with the image of `G`, and the image of `G` is a direct summand.

## Main results

* `Matrix.exists_mul_mul_eq_self_of_minors`: the generalized inverse.
-/

namespace Matrix

variable {B : Type*} [CommRing B] {m m' n : Type*} [DecidableEq n] [Fintype n]

/-- A singular matrix bordering `N` by a column `u`, a row `v` and a corner: `det N` annihilates
the difference of `det N` times the corner and the product of row, adjugate and column. -/
theorem det_mul_eq_of_det_eq_zero (M : Matrix (n ⊕ Unit) (n ⊕ Unit) B) (hM : M.det = 0) :
    let N := M.submatrix Sum.inl Sum.inl
    N.det * (N.det * M (Sum.inr ()) (Sum.inr ())) = N.det *
      ((fun t ↦ M (Sum.inr ()) (Sum.inl t)) ⬝ᵥ
        N.adjugate.mulVec fun s ↦ M (Sum.inl s) (Sum.inr ())) := by
  intro N
  let v : n → B := fun t ↦ M (Sum.inr ()) (Sum.inl t)
  let u : n → B := fun s ↦ M (Sum.inl s) (Sum.inr ())
  let w : n ⊕ Unit → B := Sum.elim (-(N.adjugate.mulVec u)) fun _ ↦ N.det
  let e : B := N.det * M (Sum.inr ()) (Sum.inr ()) - v ⬝ᵥ N.adjugate.mulVec u
  have hw : M.mulVec w = Pi.single (Sum.inr ()) e := by
    funext x
    rcases x with s | ⟨⟩
    · have h := congrFun (mulVec_mulVec u N N.adjugate) s
      simp only [mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
      rw [Pi.single_eq_of_ne (by simp)]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
        Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit]
      change -(N.mulVec (N.adjugate.mulVec u) s) + M (Sum.inl s) (Sum.inr ()) * N.det = 0
      rw [h]
      ring
    · rw [Pi.single_eq_same]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
        Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit, e, v]
      ring
  have hc : M.adjugate (Sum.inr ()) (Sum.inr ()) = N.det := by
    rw [adjugate_apply]
    have hblocks : M.updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
        fromBlocks N (Matrix.of fun s (_ : Unit) ↦ u s) 0 1 := by
      ext x y
      rcases x with s | ⟨⟩ <;> rcases y with t | ⟨⟩ <;>
        simp [N, u, Matrix.fromBlocks, updateRow_apply]
    rw [hblocks, det_fromBlocks_zero₂₁]
    simp
  have h := congrFun (congrArg M.adjugate.mulVec hw) (Sum.inr ())
  rw [mulVec_mulVec, adjugate_mul, hM, zero_smul, zero_mulVec, Pi.zero_apply,
    mulVec_single, Pi.smul_apply, Matrix.col_apply, hc] at h
  simp only [op_smul_eq_mul] at h
  have := h.symm
  simp only [e, mul_sub, sub_eq_zero] at this
  exact this

variable [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']

/-- **A matrix of constant rank has a generalized inverse.** -/
theorem exists_mul_mul_eq_self_of_minors (G : Matrix m m' B) (n : ℕ)
    (hunit : Ideal.span
      (Set.range fun p : (Fin n → m) × (Fin n → m') ↦ (G.submatrix p.1 p.2).det) = ⊤)
    (hzero : ∀ (f : Fin (n + 1) → m) (g : Fin (n + 1) → m'), (G.submatrix f g).det = 0) :
    ∃ K : Matrix m' m B, G * K * G = G := by
  let d (p : (Fin n → m) × (Fin n → m')) : B := (G.submatrix p.1 p.2).det
  let L (p : (Fin n → m) × (Fin n → m')) : Matrix m' m B :=
    ∑ t, ∑ s, Matrix.single (p.2 t) (p.1 s) (((G.submatrix p.1 p.2).adjugate) t s)
  have key (p : (Fin n → m) × (Fin n → m')) : G * (d p • L p) * G = (d p ^ 2) • G := by
    ext i j
    let M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) B :=
      G.submatrix (Sum.elim p.1 fun _ ↦ i) (Sum.elim p.2 fun _ ↦ j)
    have hM : M.det = 0 := by
      let e : Fin (n + 1) ≃ Fin n ⊕ Unit := finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) finOneEquiv)
      rw [← det_submatrix_equiv_self e]
      exact hzero (Sum.elim p.1 (fun _ ↦ i) ∘ e) (Sum.elim p.2 (fun _ ↦ j) ∘ e)
    have h := det_mul_eq_of_det_eq_zero M hM
    change d p * (d p * G i j) = d p * ((fun t ↦ G i (p.2 t)) ⬝ᵥ
      (G.submatrix p.1 p.2).adjugate.mulVec fun s ↦ G (p.1 s) j) at h
    rw [smul_apply, smul_eq_mul, sq, mul_assoc, h]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_apply, smul_eq_mul]
    congr 1
    simp only [L, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, dotProduct, mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (p.1 s)]
    · rw [Matrix.mul_single_apply_same]
      ring
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne (hbj := hb), zero_mul]
    · simp
  have hsq : Ideal.span ((fun x : B ↦ x ^ 2) '' Set.range d) = ⊤ :=
    Ideal.span_pow_eq_top _ hunit 2
  rw [← Set.range_comp, Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hsq
  obtain ⟨c, hc⟩ := hsq
  refine ⟨∑ p, c p • d p • L p, ?_⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul] at key
  simp only [key, smul_smul, ← Finset.sum_smul]
  simp only [Function.comp] at hc
  rw [hc, one_smul]

end Matrix

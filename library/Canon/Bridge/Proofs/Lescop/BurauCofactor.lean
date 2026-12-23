/-
The last cofactor of the coloured Burau matrix and that of the Artin relators.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Lemmas.Burau.MultiFoxColoured
import Canon.Other.Proofs.Lemmas.Braid.Burau.Form
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.Closure

/-!
# The cofactor of the Burau matrix and that of the Fox matrix of a braid

When the colours of a braid word come back, the last cofactor of the coloured Burau matrix less
one is a monomial times the last cofactor of the free differentials of the Artin relators, with an
explicit sign.

## Main results

* `Lescop.exists_adjugate_sub_one_eq`
-/

noncomputable section

open AddMonoidAlgebra

namespace Lescop

open Canon Canon.BraidWord Matrix

variable {n : ℕ} {R : Type*} [CommRing R]

/-- At one crossing the block of the Fox matrix at the inverted colours and the Burau letter
carry the inverted colours below to those above. -/
theorem colBlock_mul_diagonal_mul_burauLetter (T : Fin n → Rˣ) (l : Fin (n - 1) × Bool) :
    Burau.blockMat (Burau.colBlock l.2 (T (Burau.lo l.1))⁻¹ (T (Burau.hi l.1))⁻¹) l.1 *
        diagonal (fun p => (((labelBelow l T p)⁻¹ : Rˣ) : R)) * burauLetter T l =
      diagonal fun p => (((T p)⁻¹ : Rˣ) : R) := by
  obtain ⟨i, b⟩ := l
  have hne := Burau.lo_ne_hi i
  have hl : BraidGroup.left i = Burau.lo i := rfl
  have hr : BraidGroup.right i = Burau.hi i := rfl
  have hml := Units.mul_inv (T (Burau.lo i))
  have hmr := Units.mul_inv (T (Burau.hi i))
  refine Burau.ext_mulVec fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Burau.blockMat_mulVec]
  funext p
  simp only [Burau.blockFun, mulVec_diagonal, labelBelow, Function.comp_apply, hl, hr]
  rcases em (p = Burau.lo i) with rfl | h1
  · cases b <;>
      simp [Burau.colBlock, Matrix.mulVec, dotProduct, burauLetter, hl, hr, hne.symm,
        Pi.single_apply, add_mul, Finset.sum_add_distrib]
    linear_combination ((T (Burau.lo i))⁻¹ : Rˣ) * v (Burau.lo i) * hmr -
      ((T (Burau.hi i))⁻¹ : Rˣ) * v (Burau.hi i) * hml
  rcases em (p = Burau.hi i) with rfl | h2
  · cases b <;>
      simp [Burau.colBlock, Matrix.mulVec, dotProduct, burauLetter, hl, hr, hne.symm,
        Pi.single_apply, add_mul, Finset.sum_add_distrib]
    linear_combination ((T (Burau.hi i))⁻¹ : Rˣ) * v (Burau.hi i) * hml +
      (T (Burau.lo i) : R) * ((T (Burau.lo i))⁻¹ : Rˣ) * v (Burau.lo i) * hmr
  · simp [Matrix.mulVec, dotProduct, burauLetter, hl, hr, h1, h2, Pi.single_apply,
      Equiv.swap_apply_of_ne_of_ne]

/-- The coloured Burau matrix of the Fox calculus at the inverted colours is the inverse of the
coloured Burau matrix of the passage of colours, conjugated by the colours. -/
theorem colBurau_mul_diagonal_mul_burauMatrix : ∀ (w : BraidWord n) (T : Fin n → Rˣ),
    Burau.colBurau w (fun p => (T p)⁻¹) *
        diagonal (fun p => (((labelThrough w T p)⁻¹ : Rˣ) : R)) * burauMatrix w T =
      diagonal fun p => (((T p)⁻¹ : Rˣ) : R)
  | [], T => by simp [burauMatrix, labelThrough]
  | l :: w, T => by
    have ih := colBurau_mul_diagonal_mul_burauMatrix w (labelBelow l T)
    have hc : (fun p => (T p)⁻¹) ∘ _root_.Braid.BraidGroup.adjSwap n l.1 =
        fun p => (labelBelow l T p)⁻¹ := rfl
    rw [Burau.colBurau_cons, labelThrough, burauMatrix, hc,
      ← colBlock_mul_diagonal_mul_burauLetter T l, ← ih]
    simp only [Matrix.mul_assoc]

variable {m : ℕ}

/-- When the colours come back, the last cofactor of one less the Fox matrix times the
determinant of the Burau matrix is the last cofactor of the Burau matrix less one. -/
theorem det_burauMatrix_mul_adjugate (w : BraidWord (m + 1)) {T : Fin (m + 1) → Rˣ}
    (hT : labelThrough w T = T) :
    (burauMatrix w T).det *
        (1 - Burau.colBurau w fun p => (T p)⁻¹).adjugate (Fin.last m) (Fin.last m) =
      (burauMatrix w T - 1).adjugate (Fin.last m) (Fin.last m) := by
  set B := burauMatrix w T
  set C := Burau.colBurau w fun p => (T p)⁻¹
  set D : Matrix (Fin (m + 1)) (Fin (m + 1)) R := diagonal fun p => (((T p)⁻¹ : Rˣ) : R) with hD
  have h : C * D * B = D := by
    have := colBurau_mul_diagonal_mul_burauMatrix w T
    rwa [hT] at this
  have h1 : (1 - C) * (D * B) = D * (B - 1) := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc C, h, Matrix.mul_sub, Matrix.mul_one]
  have h2 := congrArg adjugate h1
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_mul_distrib] at h2
  have hker : (fun q => (tailProduct T q : R)) ᵥ* (B - 1) = 0 := by
    have h := tailProduct_vecMul_burauMatrix w T
    rw [hT] at h
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, h, sub_self]
  have hdet : (B - 1).det = 0 := by
    have h := congrArg (fun x => x ᵥ* adjugate (B - 1)) hker
    simp only [Matrix.vecMul_vecMul, mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h
    simpa [tailProduct_last] using congrFun h (Fin.last m)
  have h3 : B * adjugate (B - 1) = adjugate (B - 1) := by
    have h := mul_adjugate (B - 1)
    rwa [hdet, zero_smul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  have h4 : B.det • (adjugate D * adjugate (1 - C)) = adjugate (B - 1) * adjugate D := by
    have h := congrArg (B * ·) h2
    simp only [← Matrix.mul_assoc, h3, mul_adjugate, smul_mul, Matrix.one_mul] at h
    simpa only [smul_mul] using h
  have h5 := congrFun (congrFun h4 (Fin.last m)) (Fin.last m)
  rw [hD, adjugate_diagonal, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at h5
  have hu : IsUnit (∏ p ∈ Finset.univ.erase (Fin.last m), (((T p)⁻¹ : Rˣ) : R)) :=
    ⟨∏ p ∈ Finset.univ.erase (Fin.last m), (T p)⁻¹, Units.coe_prod _ _⟩
  exact hu.mul_left_injective (by linear_combination h5)

/-- The cofactor of a matrix at its last position. -/
theorem det_castSucc_eq_adjugate (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (A.submatrix Fin.castSucc Fin.castSucc).det = A.adjugate (Fin.last m) (Fin.last m) := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
  simp [← two_mul]

variable {A : Type*} [AddCommGroup A]

/-- **The two minors.** With colours `z` that come back, the last cofactor of the Burau matrix
less one at the monomials of `z` is a monomial times the last cofactor of the matrix of the Artin
relators, the generators having the inverse colours, with the sign of the number of crossings and
of strands but one. -/
theorem exists_adjugate_sub_one_eq (w : BraidWord (m + 1)) {z : Fin (m + 1) → A}
    (hz : labelThrough w z = z) :
    ∃ κ : A,
      (burauMatrix w (fun p => Burau.monomialUnit (Multiplicative.ofAdd (z p))) - 1).adjugate
          (Fin.last m) (Fin.last m) =
        (-1 : ℤ) ^ (w.length + m) • (single κ 1 *
          (Alexander.multiMatrix (_root_.Braid.artinRelator w)
          (FreeGroup.lift fun q => Multiplicative.ofAdd (-z q))).adjugate
            (Fin.last m) (Fin.last m)) := by
  let ν : Multiplicative A →* (AddMonoidAlgebra ℤ A)ˣ :=
    (Units.map (AddMonoidAlgebra.of ℤ A)).comp
      (toUnits : Multiplicative A ≃* (Multiplicative A)ˣ).toMonoidHom
  have hν : ∀ g, ν g = Burau.monomialUnit g := fun g => rfl
  set χ : FreeGroup (Fin (m + 1)) →* Multiplicative A :=
    FreeGroup.lift fun q => Multiplicative.ofAdd (-z q)
  set T := fun p => Burau.monomialUnit (Multiplicative.ofAdd (z p))
  have hT : labelThrough w T = T := by
    have h := map_labelThrough (fun x => Burau.monomialUnit (Multiplicative.ofAdd x)) w z
    rw [hz] at h
    exact h.symm
  have hg : ∀ k, χ (_root_.Braid.artinWordEquiv w (FreeGroup.of k)) =
      Multiplicative.ofAdd (-z k) := fun k => by
    rw [_root_.Braid.map_artinWordEquiv_of, FreeGroup.lift_apply_of,
      ← _root_.Braid.track_perm_eq_strandPerm]
    have h := congrFun hz ((track w).perm k)
    rw [labelThrough_eq_comp_toPerm] at h
    simp [track] at h ⊢
    exact h.symm
  have hfox : Burau.foxMatrix w χ = Burau.colBurau w fun p => (T p)⁻¹ := by
    rw [Burau.foxMatrix_eq_colBurau]
    congr 1
    funext k
    rw [hg k]
    simp only [T, ← hν, ← map_inv]
    rfl
  obtain ⟨g, hg'⟩ : ∃ g, (crossingProduct w T) = ν g :=
    ⟨_, (map_crossingProduct ν w fun p => Multiplicative.ofAdd (z p)).symm⟩
  have hd : ∏ k ∈ Finset.univ.erase (Fin.last m),
      (-single (-(χ (FreeGroup.of k)).toAdd) 1 : AddMonoidAlgebra ℤ A) =
        (-1) ^ m * single (∑ k ∈ Finset.univ.erase (Fin.last m), z k) 1 := by
    rw [Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      AddMonoidAlgebra.prod_single]
    simp [χ]
  refine ⟨g.toAdd - ∑ k ∈ Finset.univ.erase (Fin.last m), z k, ?_⟩
  rw [Burau.multiMatrix_artinRelator, adjugate_mul_distrib, adjugate_diagonal, mul_diagonal, hd,
    hfox, ← det_burauMatrix_mul_adjugate w hT, det_burauMatrix, hg', hν, Burau.monomialUnit_val,
    zsmul_eq_mul]
  have h1 : (single (g.toAdd - ∑ k ∈ Finset.univ.erase (Fin.last m), z k) 1 :
      AddMonoidAlgebra ℤ A) * single (∑ k ∈ Finset.univ.erase (Fin.last m), z k) 1 =
        single g.toAdd 1 := by simp [single_mul_single]
  have h2 : ((-1 : AddMonoidAlgebra ℤ A) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  linear_combination
    -((-1) ^ w.length * (1 - Burau.colBurau w fun p => (T p)⁻¹).adjugate (Fin.last m) (Fin.last m) *
      ((-1) ^ m * (-1) ^ m)) * h1 -
    ((-1) ^ w.length * (1 - Burau.colBurau w fun p => (T p)⁻¹).adjugate (Fin.last m) (Fin.last m) *
      single g.toAdd 1) * h2

end Lescop

import Canon.Bridge.Proofs.Braid.Closure
import Canon.Lemmas.Lescop.ArcSum
import Canon.Lemmas.Lescop.ClosurePotential
import Canon.Other.Proofs.Lemmas.Braid.Burau.Minor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialNumerator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.Closure

/-!
# The state sum of a closed braid is the numerator of the Alexander–Conway function

A triangular matrix of products of colours carries the coloured Burau matrices at the squares of
the colours to the transposes of the inverses of the gap matrices.  So the determinant of the
state sum at the last strand is the minor of the Burau matrix, and its monomial is the crossing
sum.

## Main results

* `Lescop.topSum_last_eq_potentialNumerator`
* `Lescop.exists_closurePotential_value`
-/

noncomputable section

namespace Lescop

open Matrix Finset Canon Canon.BraidWord

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The squares of the colours. -/
def squareColours (T : Fin (n + 1) → Rˣ) : Fin (n + 1) → Rˣ := fun q => T q ^ 2

/-- At a gap and a strand to its right the product of the colours left of the gap and of the
squares of those right of the strand. -/
def gapStrandMatrix (T : Fin (n + 1) → Rˣ) : Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  of fun g q => if g.val ≤ q.val then leftProd T g * (tailProduct (squareColours T) q : R) else 0

/-- The colours below a word in the two notations. -/
theorem coloursAfter_eq_labelThrough : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 1) → Rˣ), coloursAfter w T = labelThrough w T
  | [], _ => rfl
  | a :: w, T => coloursAfter_eq_labelThrough w (coloursBelow a T)

/-- The Burau letter carries the matrix below it to the matrix above it, off the gap of the
letter, and its value at that gap. -/
theorem gapStrandMatrix_mul_burauLetter (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ)
    (g : Fin (n + 2)) (q : Fin (n + 1)) :
    (gapStrandMatrix (coloursBelow a T) * burauLetter (squareColours T) a) g q =
      if g = midGap a.1 then
        leftProd T (cornerGap a.1 3) * (T (Burau.hi a.1) : R) *
          (if q = Burau.lo a.1 then
            (bif a.2 then (T (Burau.hi a.1) : R) ^ 2 else 1) *
              (tailProduct (squareColours T) (Burau.hi a.1) : R)
          else if q = Burau.hi a.1 then
            (bif a.2 then 1 - (T (Burau.lo a.1) : R) ^ 2 else 0) *
              (tailProduct (squareColours T) (Burau.hi a.1) : R)
          else if g.val ≤ q.val then (tailProduct (squareColours T) q : R) else 0)
      else gapStrandMatrix T g q := by
  obtain ⟨i, b⟩ := a
  obtain ⟨hfix, hl, hT⟩ := tailProduct_labelBelow (squareColours T) (i, b)
  have hne := Burau.lo_ne_hi i
  have hsq : squareColours (coloursBelow (i, b) T) = labelBelow (i, b) (squareColours T) := rfl
  have hmid : leftProd (coloursBelow (i, b) T) (midGap i) =
      leftProd T (cornerGap i 3) * (T (Burau.hi i) : R) := by
    rw [show midGap i = (Burau.lo i).succ from Fin.ext rfl, leftProd_succ,
      show (Burau.lo i).castSucc = cornerGap i 3 from Fin.ext rfl,
      leftProd_coloursBelow (i, b) T fun e => by simpa [midGap, cornerGap] using congrArg Fin.val e]
    simp [coloursBelow]
  have hP : ∀ p : Fin (n + 1), gapStrandMatrix (coloursBelow (i, b) T) g p =
      (if g.val ≤ p.val then 1 else 0) *
        ((if g = midGap i then leftProd T (cornerGap i 3) * (T (Burau.hi i) : R)
          else leftProd T g) *
        (if p = Burau.lo i then
          (T (Burau.lo i) : R) ^ 2 * (tailProduct (squareColours T) (Burau.hi i) : R)
        else (tailProduct (squareColours T) p : R))) := by
    intro p
    have hc : leftProd (coloursBelow (i, b) T) g = if g = midGap i then
        leftProd T (cornerGap i 3) * (T (Burau.hi i) : R) else leftProd T g := by
      split_ifs with h
      · rw [h, hmid]
      · exact leftProd_coloursBelow (i, b) T h
    have ht : (tailProduct (squareColours (coloursBelow (i, b) T)) p : R) =
        if p = Burau.lo i then
          (T (Burau.lo i) : R) ^ 2 * (tailProduct (squareColours T) (Burau.hi i) : R)
        else (tailProduct (squareColours T) p : R) := by
      rw [hsq]
      split_ifs with h
      · subst h
        exact (congrArg Units.val hl).trans (by simp [squareColours, BraidGroup.left,
          BraidGroup.right, Burau.lo, Burau.hi])
      · exact congrArg Units.val (hfix p h)
    simp only [gapStrandMatrix, of_apply, hc, ht]
    split_ifs <;> simp
  have hsum : (gapStrandMatrix (coloursBelow (i, b) T) * burauLetter (squareColours T) (i, b)) g q =
      if q = Burau.lo i then
        (bif b then gapStrandMatrix (coloursBelow (i, b) T) g (Burau.hi i) *
            (T (Burau.hi i) : R) ^ 2
          else gapStrandMatrix (coloursBelow (i, b) T) g (Burau.lo i) *
              (((T (Burau.lo i) ^ 2)⁻¹ : Rˣ) * ((T (Burau.hi i) : R) ^ 2 - 1)) +
            gapStrandMatrix (coloursBelow (i, b) T) g (Burau.hi i))
      else if q = Burau.hi i then
        (bif b then gapStrandMatrix (coloursBelow (i, b) T) g (Burau.lo i) +
            gapStrandMatrix (coloursBelow (i, b) T) g (Burau.hi i) *
              (1 - (T (Burau.lo i) : R) ^ 2)
          else gapStrandMatrix (coloursBelow (i, b) T) g (Burau.lo i) *
            ((T (Burau.lo i) ^ 2)⁻¹ : Rˣ))
      else gapStrandMatrix (coloursBelow (i, b) T) g q := by
    rw [mul_apply, ← Finset.add_sum_erase _ _ (mem_univ (Burau.lo i)),
      ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩),
      Finset.sum_congr rfl fun p hp => show _ * burauLetter (squareColours T) (i, b) p q =
          gapStrandMatrix (coloursBelow (i, b) T) g p * (Pi.single p 1 : Fin (n + 1) → R) q by
        simp only [mem_erase] at hp
        simp [burauLetter, show p ≠ BraidGroup.left i from hp.2.1,
          show p ≠ BraidGroup.right i from hp.1]]
    simp only [burauLetter, of_apply, squareColours, show BraidGroup.left i = Burau.lo i from rfl,
      show BraidGroup.right i = Burau.hi i from rfl, hne.symm, if_true, if_false,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_erase, mem_univ,
      and_true]
    by_cases h1 : q = Burau.lo i
    · subst h1
      cases b <;> simp [hne]
    by_cases h2 : q = Burau.hi i
    · subst h2
      cases b <;> simp [hne.symm]
    cases b <;> simp [h1, h2]
  rw [hsum]
  have hlo : (Burau.lo i).val = i.val := rfl
  have hhi : (Burau.hi i).val = i.val + 1 := rfl
  have hI : ((T (Burau.lo i) ^ 2)⁻¹ : Rˣ) * (T (Burau.lo i) : R) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact Units.inv_mul _
  simp only [hP, if_neg hne.symm, if_true]
  by_cases hg : g = midGap i
  · subst hg
    have hgv : (midGap i).val = i.val + 1 := rfl
    simp only [if_true]
    split_ifs with h1 h2 h3 <;> first
      | omega
      | (cases b <;> simp <;> ring)
  · have hgv : g.val ≠ i.val + 1 := fun h => hg (Fin.ext h)
    have hiff : g.val ≤ i.val + 1 ↔ g.val ≤ i.val := by omega
    have htl : (tailProduct (squareColours T) (Burau.lo i) : R) =
        (T (Burau.hi i) : R) ^ 2 * (tailProduct (squareColours T) (Burau.hi i) : R) :=
      (congrArg Units.val hT).trans (by simp [squareColours, BraidGroup.right, Burau.hi])
    simp only [hg, if_false, gapStrandMatrix, of_apply, hlo, hhi, hiff]
    by_cases h1 : q = Burau.lo i
    · subst h1
      by_cases hgi : g.val ≤ i.val
      · simp only [hlo, hgi, if_true, htl]
        cases b
        · simp only [cond_false]
          linear_combination (leftProd T g * (tailProduct (squareColours T) (Burau.hi i) : R) *
            ((T (Burau.hi i) : R) ^ 2 - 1)) * hI
        · simp only [cond_true]
          ring
      · cases b <;> simp [hlo, hgi]
    · by_cases h2 : q = Burau.hi i
      · subst h2
        by_cases hgi : g.val ≤ i.val
        · simp only [h1, if_false, if_true, hhi, hiff, hgi]
          cases b
          · simp only [cond_false]
            linear_combination
              (leftProd T g * (tailProduct (squareColours T) (Burau.hi i) : R)) * hI
          · simp only [cond_true]
            ring
        · cases b <;> simp [hne.symm, hhi, hiff, hgi]
      · simp [h1, h2]

/-- The gap matrix of a letter, transposed, and the Burau letter carry the matrix below to the
matrix above. -/
theorem transpose_gapLetter_mul (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) :
    (gapLetter a T)ᵀ * (gapStrandMatrix (coloursBelow a T) * burauLetter (squareColours T) a) =
      gapStrandMatrix T := by
  ext g q
  have hsel : ∀ h : Fin (n + 2) → R, ∑ r, gapLetter a T r g * h r =
      if g = midGap a.1 then
        ((aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)))⁻¹ : Rˣ) *
          (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 * h (midGap a.1) +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 * h (cornerGap a.1 3) +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 * h (cornerGap a.1 1))
      else h g := by
    intro h
    split_ifs with hg
    · subst hg
      simp only [gapLetter, updateCol_self, gapColumn, mul_assoc, add_mul, ← mul_sum,
        sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        mem_univ, if_true]
    · simp [gapLetter, updateCol_ne hg, one_apply]
  rw [mul_apply]
  simp only [transpose_apply]
  rw [hsel]
  by_cases hg : g = midGap a.1
  swap
  · rw [if_neg hg, gapStrandMatrix_mul_burauLetter, if_neg hg]
  subst hg
  obtain ⟨i, b⟩ := a
  obtain ⟨-, v3, v1⟩ := cornerGap_val i
  have hne3 : cornerGap i 3 ≠ midGap i := fun e => by
    simpa [midGap, v3] using congrArg Fin.val e
  have hne1 : cornerGap i 1 ≠ midGap i := fun e => by
    simpa [midGap, v1] using congrArg Fin.val e
  rw [if_pos rfl, gapStrandMatrix_mul_burauLetter, gapStrandMatrix_mul_burauLetter,
    gapStrandMatrix_mul_burauLetter, if_pos rfl, if_neg hne3, if_neg hne1]
  have hlo : (Burau.lo i).val = i.val := rfl
  have hhi : (Burau.hi i).val = i.val + 1 := rfl
  obtain ⟨-, -, hT⟩ := tailProduct_labelBelow (squareColours T) (i, b)
  have htl : (tailProduct (squareColours T) (Burau.lo i) : R) =
      (T (Burau.hi i) : R) ^ 2 * (tailProduct (squareColours T) (Burau.hi i) : R) :=
    (congrArg Units.val hT).trans (by simp [squareColours, BraidGroup.right, Burau.hi])
  have hmid : leftProd T (midGap i) = leftProd T (cornerGap i 3) * (T (Burau.lo i) : R) := by
    rw [show midGap i = (Burau.lo i).succ from Fin.ext rfl, leftProd_succ]
    rfl
  have htop : leftProd T (cornerGap i 1) =
      leftProd T (cornerGap i 3) * (T (Burau.lo i) : R) * (T (Burau.hi i) : R) := by
    rw [← hmid, show cornerGap i 1 = (Burau.hi i).succ from Fin.ext rfl, leftProd_succ]
    rfl
  have hl := Units.mul_inv (T (Burau.lo i))
  have hr := Units.mul_inv (T (Burau.hi i))
  simp only [gapStrandMatrix, of_apply, v3, v1,
    show (midGap i).val = i.val + 1 from rfl, hmid, htop]
  by_cases h1 : q = Burau.lo i
  · subst h1
    simp only [if_true, hlo, le_refl, Nat.not_succ_le_self, if_false,
      show ¬ i.val + 2 ≤ i.val by omega, htl]
    cases b <;>
      simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
        show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide] <;>
      ring
  by_cases h2 : q = Burau.hi i
  · subst h2
    simp only [h1, if_true, if_false, hhi, le_refl, Nat.le_succ,
      show ¬ i.val + 2 ≤ i.val + 1 by omega, mul_zero, add_zero]
    cases b
    · simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
        show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide]
      ring
    · simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
        show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide]
      linear_combination
        (leftProd T (cornerGap i 3) * (tailProduct (squareColours T) (Burau.hi i) : R) *
          (T (Burau.lo i) : R)) * hr +
        (leftProd T (cornerGap i 3) * (tailProduct (squareColours T) (Burau.hi i) : R) *
          (T (Burau.lo i) : R) * (T (Burau.hi i) : R) * ((T (Burau.hi i))⁻¹ : Rˣ)) * hl
  · have hq1 : q.val ≠ i.val := fun h => h1 (Fin.ext h)
    have hq2 : q.val ≠ i.val + 1 := fun h => h2 (Fin.ext h)
    simp only [h1, h2, if_false]
    by_cases hq : i.val + 1 ≤ q.val
    · simp only [hq, if_true, show i.val ≤ q.val by omega, show i.val + 2 ≤ q.val by omega]
      cases b
      · simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
          show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide,
          show (1 : ZMod 4) ≠ 0 from by decide]
        linear_combination
          (leftProd T (cornerGap i 3) * (tailProduct (squareColours T) q : R) *
            (T (Burau.lo i) : R) * (T (Burau.hi i) : R) ^ 2) * hl
      · simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
          show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide,
          show (1 : ZMod 4) ≠ 0 from by decide]
        linear_combination
          (leftProd T (cornerGap i 3) * (tailProduct (squareColours T) q : R) *
            (T (Burau.lo i) : R)) * hr
    · simp [hq, show ¬ i.val ≤ q.val by omega, show ¬ i.val + 2 ≤ q.val by omega]

/-- The gap matrix of a word, transposed, and the Burau matrix carry the matrix below to the
matrix above. -/
theorem transpose_gapMatrix_mul : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 1) → Rˣ), (gapMatrix w T)ᵀ *
      (gapStrandMatrix (coloursAfter w T) * burauMatrix w (squareColours T)) = gapStrandMatrix T
  | [], T => by simp [gapMatrix, burauMatrix, coloursAfter]
  | a :: w, T => by
    have ih := transpose_gapMatrix_mul w (coloursBelow a T)
    rw [gapMatrix, burauMatrix, coloursAfter, transpose_mul,
      show labelBelow a (squareColours T) = squareColours (coloursBelow a T) from rfl]
    conv_rhs => rw [← transpose_gapLetter_mul a T, ← ih]
    simp only [Matrix.mul_assoc]

/-- A determinant with last column the last unit vector. -/
theorem det_eq_det_castSucc {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (h : ∀ g, M g (Fin.last k) = if g = Fin.last k then 1 else 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_column M (Fin.last k), Finset.sum_eq_single (Fin.last k)]
  · rw [h, if_pos rfl, Fin.succAbove_last]
    simp [← two_mul]
  · intro g _ hg
    rw [h, if_neg hg]
    simp
  · simp

/-- The sum at the last strand as an entry of an adjugate. -/
theorem topSum_last_eq_adjugate (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ) :
    topSum w T (Fin.last n) = (aboveProd w T : R) * (-1) ^ n *
      ((gapMatrix w T).submatrix Fin.castSucc Fin.castSucc - 1).adjugate 0 (Fin.last n) := by
  rw [topSum_eq_det, det_eq_det_castSucc _ fun g => by
    rw [withColumns_last, Fin.succ_last, Pi.single_apply]]
  congr 1
  have hcol : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) R, adjugate A 0 (Fin.last n) =
      (adjugate A *ᵥ Pi.single (Fin.last n) 1) 0 := fun A => by simp [Matrix.mulVec_single]
  rw [hcol, ← cramer_eq_adjugate_mulVec, cramer_apply]
  congr 1
  ext g c
  by_cases hc : c = 0
  · subst hc
    simp [withColumns_zero, Pi.single_apply]
  · rw [submatrix_apply, withColumns_of_ne _ _ _ (by simpa using hc) (Fin.castSucc_ne_last c),
      updateCol_ne hc]
    simp [Matrix.sub_apply, one_apply]

/-- The kernels give the adjugate of the restricted gap matrix less one as the Burau minor. -/
theorem adjugate_gapMatrix_eq {K : Type*} [Field K] (w : List (Fin (n + 1 - 1) × Bool))
    {T : Fin (n + 1) → Kˣ} (hT : coloursAfter w T = T) :
    ((gapMatrix w T).submatrix Fin.castSucc Fin.castSucc - 1).adjugate 0 (Fin.last n) =
      (gapMatrix w T).det * leftProd T (Fin.last n).castSucc *
        burauMinor w (squareColours T) := by
  set X := (gapMatrix w T).submatrix Fin.castSucc Fin.castSucc with hX
  set P := (gapStrandMatrix T).submatrix Fin.castSucc id with hP
  set B := burauMatrix w (squareColours T) with hB
  have hrel : Xᵀ * (P * B) = P := by
    have h := transpose_gapMatrix_mul w T
    rw [hT, ← hB] at h
    ext g q
    have h' := congrFun (congrFun h g.castSucc) q
    rw [mul_apply, Fin.sum_univ_castSucc] at h'
    refine Eq.trans ?_ h'
    have hlast : (gapStrandMatrix T * B) (Fin.last (n + 1)) q = 0 := by
      rw [mul_apply]
      refine sum_eq_zero fun p _ => ?_
      simp [gapStrandMatrix, show ¬ n + 1 ≤ p.val from by omega]
    rw [hlast, mul_zero, add_zero, mul_apply]
    exact sum_congr rfl fun k _ => by simp [hX, hP, mul_apply]
  have hdetX : X.det = (gapMatrix w T).det :=
    (det_eq_det_castSucc _ fun g => gapMatrix_outer w T g _ (Or.inr rfl)).symm
  have hPdet : P.det ≠ 0 := by
    rw [det_of_isUpperTriangular fun g q hgq => by
      simp only [id_eq] at hgq
      simp [hP, gapStrandMatrix, not_le.2 (Fin.lt_def.1 hgq)]]
    refine prod_ne_zero_iff.2 fun g _ => ?_
    simp only [hP, submatrix_apply, id_eq, gapStrandMatrix, of_apply, Fin.val_castSucc, le_refl,
      if_true]
    exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hdet : X.det * B.det = 1 := by
    have := congrArg Matrix.det hrel
    rw [det_mul, det_mul, det_transpose] at this
    exact mul_right_cancel₀ hPdet (by linear_combination this)
  have hfix : labelThrough w (squareColours T) = squareColours T := by
    have h := map_labelThrough (fun x : Kˣ => x ^ 2) w T
    rw [← coloursAfter_eq_labelThrough, hT] at h
    exact h.symm
  have hker : (fun q => (tailProduct (squareColours T) q : K)) ᵥ* (1 - B) = 0 := by
    have h := tailProduct_vecMul_burauMatrix w (squareColours T)
    rw [hfix] at h
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, hB, h, sub_self]
  have hY : (1 - B).det = 0 := exists_vecMul_eq_zero_iff.1
    ⟨_, fun e => (tailProduct (squareColours T) (Fin.last n)).ne_zero (congrFun e _), hker⟩
  have hA : (X - 1)ᵀ * (P * B) = P * (1 - B) := by
    rw [transpose_sub, transpose_one, Matrix.sub_mul, hrel, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one]
  have hadj := congrArg (fun M => P * (B * adjugate M)) hA
  simp only [adjugate_mul_distrib] at hadj
  have hBY : B * adjugate (1 - B) = adjugate (1 - B) := by
    have h := mul_adjugate (1 - B)
    rw [hY, zero_smul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hkey : (B.det * P.det) • adjugate (X - 1)ᵀ = P * (adjugate (1 - B) * adjugate P) := by
    rw [← Matrix.mul_assoc B (adjugate (1 - B)), hBY] at hadj
    rw [← hadj, Matrix.mul_assoc (adjugate B), ← Matrix.mul_assoc B, mul_adjugate, smul_mul,
      Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, smul_mul,
      Matrix.one_mul, smul_smul]
  have hent := congrFun (congrFun hkey (Fin.last n)) 0
  have hrow : ∀ j, adjugate (1 - B) (Fin.last n) j =
      burauMinor w (squareColours T) * (tailProduct (squareColours T) j : K) := fun j => by
    have h := adjugate_mul_eq_of_vecMul_eq_zero (1 - B) hker (Fin.last n) j (Fin.last n)
    rw [tailProduct_last, Units.val_one, mul_one] at h
    rw [h, burauMinor_eq_adjugate, hB]
  have h0 : ∀ j, P 0 j = (tailProduct (squareColours T) j : K) := fun j => by
    simp [hP, gapStrandMatrix, leftProd]
  have hn : ∀ j, P (Fin.last n) j =
      if j = Fin.last n then leftProd T (Fin.last n).castSucc else 0 := fun j => by
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp [hP, gapStrandMatrix, tailProduct_last]
    · simp [hP, gapStrandMatrix, hj, show ¬ n ≤ j.val from fun h =>
        hj (Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega))]
  rw [Matrix.smul_apply, smul_eq_mul, ← adjugate_transpose, transpose_apply, mul_apply,
    Finset.sum_eq_single (Fin.last n) (fun j _ hj => by rw [hn, if_neg hj, zero_mul]) (by simp),
    hn, if_pos rfl, mul_apply] at hent
  simp only [hrow, mul_assoc, ← mul_sum] at hent
  have hPP : ∑ j, (tailProduct (squareColours T) j : K) * adjugate P j 0 = P.det := by
    have h := congrFun (congrFun (mul_adjugate P) 0) 0
    simpa [mul_apply, h0] using h
  rw [hPP] at hent
  rw [← hdetX]
  refine mul_right_cancel₀ hPdet ?_
  linear_combination X.det * hent - (adjugate (X - 1) 0 (Fin.last n) * P.det) * hdet

open Complex

/-- The weights below the crossings are the crossing sum, up to the change of the weighted sum of
the colours. -/
theorem aboveProd_mul_det_gapMatrix : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (u : Fin (n + 1) → ℂ),
    (aboveProd w (fun p => Units.mk0 (exp (u p)) (exp_ne_zero _)) : ℂ) *
        (gapMatrix w fun p => Units.mk0 (exp (u p)) (exp_ne_zero _)).det =
      (-1) ^ w.length * exp (-crossingSum w u -
        (∑ p : Fin (n + 1), (p.val : ℂ) * labelThrough w u p -
          ∑ p : Fin (n + 1), (p.val : ℂ) * u p) / 2)
  | [], u => by simp [aboveProd, gapMatrix, crossingSum, labelThrough]
  | (i, b) :: w, u => by
    have hne := Burau.lo_ne_hi i
    have hstep : ∑ p : Fin (n + 1), (p.val : ℂ) * labelBelow (i, b) u p =
        ∑ p : Fin (n + 1), (p.val : ℂ) * u p + (u (Burau.lo i) - u (Burau.hi i)) := by
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, ← Finset.add_sum_erase _ _
        (mem_univ (Burau.lo i)), ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩),
        Finset.sum_eq_zero fun p hp => ?_]
      · simp [labelBelow, BraidGroup.left, BraidGroup.right, Burau.lo, Burau.hi]
        ring
      · simp only [mem_erase] at hp
        simp [labelBelow, Equiv.swap_apply_of_ne_of_ne (show p ≠ BraidGroup.left i from hp.2.1)
          (show p ≠ BraidGroup.right i from hp.1)]
    have hT : coloursBelow (i, b) (fun p => Units.mk0 (exp (u p)) (exp_ne_zero _)) =
        fun p => Units.mk0 (exp (labelBelow (i, b) u p)) (exp_ne_zero _) := rfl
    have ih := aboveProd_mul_det_gapMatrix w (labelBelow (i, b) u)
    have hA := Units.mul_inv (aboveUnit b (Units.mk0 (exp (u (Burau.lo i))) (exp_ne_zero _))
      (Units.mk0 (exp (u (Burau.hi i))) (exp_ne_zero _)))
    rw [aboveProd, gapMatrix, det_mul, det_gapLetter, Units.val_mul, hT]
    calc _ = ((-1) ^ w.length * exp (-crossingSum w (labelBelow (i, b) u) -
          (∑ p : Fin (n + 1), (p.val : ℂ) * labelThrough w (labelBelow (i, b) u) p -
            ∑ p : Fin (n + 1), (p.val : ℂ) * labelBelow (i, b) u p) / 2)) *
          cornerWeight b (Units.mk0 (exp (u (Burau.lo i))) (exp_ne_zero _))
            (Units.mk0 (exp (u (Burau.hi i))) (exp_ne_zero _)) 0 := by
          rw [← ih]
          linear_combination (cornerWeight b (Units.mk0 (exp (u (Burau.lo i))) (exp_ne_zero _))
            (Units.mk0 (exp (u (Burau.hi i))) (exp_ne_zero _)) 0 *
            (aboveProd w (fun p => Units.mk0 (exp (labelBelow (i, b) u p)) (exp_ne_zero _)) : ℂ) *
            (gapMatrix w fun p =>
              Units.mk0 (exp (labelBelow (i, b) u p)) (exp_ne_zero _)).det) * hA
      _ = _ := by
          rw [crossingSum, labelThrough, hstep, List.length_cons, pow_succ]
          cases b <;>
            simp only [cornerWeight, cond_true, cond_false, if_true, Units.val_mk0,
              Units.val_inv_eq_inv_val, ← exp_neg, mul_neg, mul_one, neg_mul,
              mul_assoc, ← exp_add] <;>
            congr 3 <;>
            simp [BraidGroup.left, BraidGroup.right, Burau.lo, Burau.hi] <;> ring

/-- **The sum at the last strand of a closed braid is the numerator of the Alexander–Conway
function.** -/
theorem topSum_last_eq_potentialNumerator (w : List (Fin (n + 1 - 1) × Bool))
    (v : Fin (n + 1) → ℂ) (hv : ∀ p, v (_root_.Braid.strandPerm w p) = v p) :
    topSum w (fun p => Units.mk0 (exp (v p)) (exp_ne_zero _)) (Fin.last n) =
      potentialNumerator w v := by
  set T : Fin (n + 1) → ℂˣ := fun p => Units.mk0 (exp (v p)) (exp_ne_zero _) with hTdef
  have hfix : labelThrough w v = v := by
    rw [labelThrough_eq_comp_toPerm]
    funext p
    have h := hv (BraidGroup.toPerm (BraidGroup.ofWord w) p)
    rw [← _root_.Braid.track_perm_eq_strandPerm, track] at h
    simpa using h.symm
  have hT : coloursAfter w T = T := by
    rw [coloursAfter_eq_labelThrough, hTdef, ← Function.comp_def
      (fun z => Units.mk0 (exp z) (exp_ne_zero z)) v, ← map_labelThrough, hfix]
  have hleft : leftProd T (Fin.last n).castSucc = exp (∑ p : Fin n, v p.castSucc) := by
    rw [leftProd, Units.coe_prod, exp_sum, prod_filter, Fin.prod_univ_castSucc]
    simp [hTdef]
  have hsq : squareColours T = fun p => Units.mk0 (exp (2 * v p)) (exp_ne_zero _) :=
    funext fun p => Units.ext (by simp [squareColours, hTdef, ← exp_nat_mul])
  have hprod := aboveProd_mul_det_gapMatrix w v
  rw [hfix, sub_self, zero_div, sub_zero] at hprod
  have hminor : burauMinor w (squareColours T) = (-1) ^ n *
      ((burauMatrix w (squareColours T) - 1).submatrix Fin.castSucc Fin.castSucc).det := by
    rw [burauMinor, ← neg_sub, Matrix.submatrix_neg]
    simp only [Pi.neg_apply, det_neg, Fintype.card_fin]
  rw [topSum_last_eq_adjugate, adjugate_gapMatrix_eq w hT, hminor, hleft, potentialNumerator,
    sub_eq_add_neg _ (crossingSum w v), exp_add, hsq]
  have hsgn : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination
    (exp (∑ p : Fin n, v p.castSucc) * ((burauMatrix w (fun p =>
      Units.mk0 (exp (2 * v p)) (exp_ne_zero _)) - 1).submatrix Fin.castSucc Fin.castSucc).det *
        (-1) ^ n * (-1) ^ n) * hprod +
    (exp (∑ p : Fin n, v p.castSucc) * ((burauMatrix w (fun p =>
      Units.mk0 (exp (2 * v p)) (exp_ne_zero _)) - 1).submatrix Fin.castSucc Fin.castSucc).det *
        ((-1) ^ w.length * exp (-crossingSum w v))) * hsgn

/-- The Laurent polynomials at `x = exp u`. -/
def valueHom {ι : Type*} [Fintype ι] (u : ι → ℂ) : AddMonoidAlgebra ℤ (ι → ℤ) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (ι → ℤ)
    { toFun := fun v => exp (∑ a, (v.toAdd a : ℂ) * u a)
      map_one' := by simp
      map_mul' := fun v v' => by simp [← exp_add, add_mul, sum_add_distrib] }

/-- **The potential polynomial of a closed braid at exponentials.** -/
theorem exists_closurePotential_value {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    (h2 : 2 ≤ Fintype.card (_root_.Braid.closureDiagram w).Component) :
    ∃ P, ∃ lab : Fin (n + 1) → (_root_.Braid.closureDiagram w).Component,
      IsPotentialPolynomial (_root_.Braid.closureDiagram w)
        (_root_.Braid.closureOrientation w) P ∧ Function.Surjective lab ∧
        (∀ p q, lab p = lab q ↔ (_root_.Braid.strandPerm w).SameCycle p q) ∧
        ∀ u : (_root_.Braid.closureDiagram w).Component → ℂ, (∀ a, exp (u a) ≠ exp (-u a)) →
          (P.coeff.sum fun v z => (z : ℂ) * exp (∑ a, (v a : ℂ) * u a)) *
              (exp (u (lab (Fin.last n))) - exp (-u (lab (Fin.last n)))) =
            BraidWord.potentialNumerator w (u ∘ lab) := by
  classical
  obtain ⟨P, lab, hP, hsurj, hiff, hval⟩ := exists_closurePotential w h2
  refine ⟨P, lab, hP, hsurj, hiff, fun u _ => ?_⟩
  have h := congrArg (valueHom u).toRingHom hval
  rw [map_topSum, map_mul, map_sub] at h
  have happly : ∀ Q, (valueHom u).toRingHom Q =
      Q.coeff.sum fun v z => (z : ℂ) * exp (∑ a, (v a : ℂ) * u a) := fun Q => by
    simp [valueHom, AddMonoidAlgebra.lift_apply, zsmul_eq_mul]
  have hvar : ∀ a, (valueHom u).toRingHom
      (componentVariable (_root_.Braid.closureDiagram w) a) = exp (u a) := fun a => by
    simp [componentVariable, valueHom, Pi.single_apply]
  have hinv : ∀ a, (valueHom u).toRingHom
      ((componentVariable (_root_.Braid.closureDiagram w) a)⁻¹ : (AddMonoidAlgebra ℤ
        ((_root_.Braid.closureDiagram w).Component → ℤ))ˣ) = exp (-u a) := fun a => by
    simp [componentVariable, valueHom, Pi.single_apply]
  rw [happly, hvar, hinv] at h
  rw [h, ← topSum_last_eq_potentialNumerator w (u ∘ lab) fun p => congrArg u ((hiff _ _).2 ?_)]
  · exact congrArg (fun T => topSum w T (Fin.last n)) (funext fun q => Units.ext (hvar (lab q)))
  · exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)

end Lescop

end

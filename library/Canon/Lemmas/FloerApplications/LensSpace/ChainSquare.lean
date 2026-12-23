/-
The dual form of a linear lattice by its first vertex.
-/
import Canon.Lemmas.Greene.StringLattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
# The dual form of a linear lattice

The row of tail numerators of a string is carried by the chain matrix to the numerator times the
first unit vector.  So the pairing of a covector with this row reads its class in the discriminant
group, and the square of a covector is that of the covector without its first entry plus a square
of this pairing.

## Main results

* `FarFloer.LensSpace.tailNums_vecMul_chainMatrix`.
* `FarFloer.LensSpace.covectorSquare_cons`: the square by the first entry.
* `FarFloer.LensSpace.even_firstPairing_add`: the parity of the pairing of a characteristic
  covector.
-/

open Matrix Finset Greene

noncomputable section

namespace FarFloer.LensSpace

/-- The numerators of the tails of a string, which are the numerator times the first row of the
inverse of its chain matrix. -/
def tailNums (l : List ℤ) : Fin l.length → ℤ := fun i => num (l.drop (i + 1))

/-- The pairing of a covector with the tail numerators. -/
def firstPairing (l : List ℤ) (ξ : Fin l.length → ℤ) : ℤ :=
  tailNums l ⬝ᵥ ξ

/-- The square of a covector for the inverse of the chain matrix. -/
def covectorSquare (l : List ℤ) (ξ : Fin l.length → ℤ) : ℚ :=
  (fun i => (ξ i : ℚ)) ⬝ᵥ ((chainMatrix l).map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (ξ i : ℚ)

/-- A covector of a chain is characteristic when its entries have the parity of the norms. -/
def IsCharCovector (l : List ℤ) (ξ : Fin l.length → ℤ) : Prop :=
  ∀ i, Even (ξ i + l.get i)

/-- The square of the empty covector is zero. -/
@[simp] theorem covectorSquare_nil (ξ : Fin ([] : List ℤ).length → ℤ) :
    covectorSquare [] ξ = 0 := by
  simp [covectorSquare, dotProduct]

/-- The pairing of the empty covector is zero. -/
@[simp] theorem firstPairing_nil (ξ : Fin ([] : List ℤ).length → ℤ) : firstPairing [] ξ = 0 := by
  simp [firstPairing, dotProduct]

/-- The pairing by the first entry. -/
theorem firstPairing_cons (a : ℤ) (t : List ℤ) (x : ℤ) (ξ : Fin t.length → ℤ) :
    firstPairing (a :: t) (Fin.cons x ξ) = num t * x + firstPairing t ξ := by
  simp [firstPairing, tailNums, dotProduct, Fin.sum_univ_succ]

/-- The entries of a chain matrix away from the first row and column are those of the tail. -/
theorem chainMatrix_succ_succ (a : ℤ) (t : List ℤ) (i j : Fin t.length) :
    chainMatrix (a :: t) i.succ j.succ = chainMatrix t i j := by
  simp [chainMatrix]

/-- The first row of a chain matrix away from the corner. -/
theorem chainMatrix_zero_succ (a : ℤ) (t : List ℤ) (j : Fin t.length) :
    chainMatrix (a :: t) 0 j.succ = if (j : ℕ) = 0 then -1 else 0 := by
  simp [chainMatrix, (Fin.succ_ne_zero j).symm, eq_comm]

/-- A chain matrix is symmetric. -/
theorem chainMatrix_transpose (l : List ℤ) : (chainMatrix l)ᵀ = chainMatrix l := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp [chainMatrix, h, h.symm, or_comm]

/-- The first row of a chain matrix applied to a vector. -/
theorem chainMatrix_mulVec_zero {R : Type*} [CommRing R] (a : ℤ) (t : List ℤ)
    (z : Fin (t.length + 1) → R) :
    ((chainMatrix (a :: t)).map (Int.cast : ℤ → R) *ᵥ z) 0 =
      a * z 0 - ∑ j : Fin t.length, if (j : ℕ) = 0 then z j.succ else 0 := by
  rw [mulVec, dotProduct]
  erw [Fin.sum_univ_succ]
  simp only [map_apply, chainMatrix_zero_succ, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The rows of a chain matrix after the first applied to a vector. -/
theorem chainMatrix_mulVec_succ {R : Type*} [CommRing R] (a : ℤ) (t : List ℤ)
    (z : Fin (t.length + 1) → R) (i : Fin t.length) :
    ((chainMatrix (a :: t)).map (Int.cast : ℤ → R) *ᵥ z) i.succ =
      ((chainMatrix t).map (Int.cast : ℤ → R) *ᵥ Fin.tail z) i -
        if (i : ℕ) = 0 then z 0 else 0 := by
  rw [mulVec, dotProduct, mulVec, dotProduct]
  erw [Fin.sum_univ_succ]
  simp only [map_apply, chainMatrix_succ_succ, Fin.tail]
  rw [show chainMatrix (a :: t) i.succ 0 = (chainMatrix (a :: t))ᵀ 0 i.succ from rfl,
    chainMatrix_transpose, chainMatrix_zero_succ, add_comm, sub_eq_add_neg]
  congr 1
  split_ifs <;> simp

/-- The tail numerators are carried to the numerator times the first unit vector. -/
theorem tailNums_vecMul_chainMatrix : ∀ (l : List ℤ) (j : Fin l.length),
    (tailNums l ᵥ* chainMatrix l) j = if (j : ℕ) = 0 then num l else 0
  | [], j => j.elim0
  | a :: t, j => by
    have ih := tailNums_vecMul_chainMatrix t
    have hG : tailNums (a :: t) ᵥ* chainMatrix (a :: t) =
        chainMatrix (a :: t) *ᵥ tailNums (a :: t) := by
      rw [← mulVec_transpose, chainMatrix_transpose]
    have hid : (chainMatrix (a :: t)) = (chainMatrix (a :: t)).map (Int.cast : ℤ → ℤ) := by
      ext; simp
    have htail : ∀ i : Fin t.length, tailNums (a :: t) i.succ = tailNums t i := fun i => by
      simp [tailNums]
    rw [hG, hid]
    cases j using Fin.cases with
    | zero =>
      erw [chainMatrix_mulVec_zero]
      simp only [Fin.val_zero, if_true, htail]
      cases t with
      | nil => simp [tailNums, num_cons]
      | cons b u => simp [tailNums, num_cons a, den_cons]
    | succ i =>
      erw [chainMatrix_mulVec_succ]
      have h0 : tailNums (a :: t) 0 = num t := by simp [tailNums]
      have hi := ih i
      rw [← mulVec_transpose, chainMatrix_transpose] at hi
      have htl : Fin.tail (tailNums (a :: t)) = tailNums t := funext htail
      have hid' : (chainMatrix t).map (Int.cast : ℤ → ℤ) = chainMatrix t := by ext; simp
      erw [htl, hid', hi, h0]
      simp

/-- The chain matrix over the rationals has determinant the numerator. -/
theorem det_chainMatrix_cast (l : List ℤ) :
    ((chainMatrix l).map (Int.cast : ℤ → ℚ)).det = (num l : ℚ) := by
  rw [show (chainMatrix l).map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix (chainMatrix l)
    from rfl, ← RingHom.map_det, det_chainMatrix]
  rfl

/-- The tail numerators over the rationals, carried by the chain matrix. -/
theorem chainMatrix_mulVec_tailNums (l : List ℤ) :
    (chainMatrix l).map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (tailNums l i : ℚ)) =
      fun j : Fin l.length => if (j : ℕ) = 0 then (num l : ℚ) else 0 := by
  funext j
  have h := congrArg (fun x : ℤ => (x : ℚ)) (tailNums_vecMul_chainMatrix l j)
  rw [← mulVec_transpose, chainMatrix_transpose] at h
  simp only [mulVec, dotProduct] at h ⊢
  push_cast at h
  exact h

/-- **The square of a covector by its first entry.** -/
theorem covectorSquare_cons (a : ℤ) (t : List ℤ) (hp : num (a :: t) ≠ 0) (hq : num t ≠ 0)
    (x : ℤ) (ξ : Fin t.length → ℤ) :
    covectorSquare (a :: t) (Fin.cons x ξ) =
      (firstPairing (a :: t) (Fin.cons x ξ) : ℚ) ^ 2 / (num (a :: t) * num t) +
        covectorSquare t ξ := by
  set G := (chainMatrix (a :: t)).map (Int.cast : ℤ → ℚ) with hG
  set G' := (chainMatrix t).map (Int.cast : ℤ → ℚ) with hG'
  have hpq : (num (a :: t) : ℚ) ≠ 0 := by exact_mod_cast hp
  have hqq : (num t : ℚ) ≠ 0 := by exact_mod_cast hq
  have hu : IsUnit G.det := by rw [hG, det_chainMatrix_cast]; exact isUnit_iff_ne_zero.2 hpq
  have hu' : IsUnit G'.det := by rw [hG', det_chainMatrix_cast]; exact isUnit_iff_ne_zero.2 hqq
  set X : Fin (t.length + 1) → ℚ := fun i => ((Fin.cons x ξ : Fin (t.length + 1) → ℤ) i : ℚ) with hX
  set z : Fin (t.length + 1) → ℚ := G⁻¹ *ᵥ X with hz
  set z' : Fin t.length → ℚ := G'⁻¹ *ᵥ fun i => (ξ i : ℚ) with hz'
  have hGz : G *ᵥ z = X := by rw [hz, mulVec_mulVec, mul_nonsing_inv G hu, one_mulVec]
  have hGz' : G' *ᵥ z' = fun i => (ξ i : ℚ) := by
    rw [hz', mulVec_mulVec, mul_nonsing_inv G' hu', one_mulVec]
  -- the first coordinate is the pairing
  have hN : (firstPairing (a :: t) (Fin.cons x ξ) : ℚ) = num (a :: t) * z 0 := by
    have e : (firstPairing (a :: t) (Fin.cons x ξ) : ℚ) =
        (fun i => (tailNums (a :: t) i : ℚ)) ⬝ᵥ X := by
      simp only [firstPairing, dotProduct, hX]
      push_cast
      rfl
    have hsym : Gᵀ = G := by rw [hG, ← transpose_map, chainMatrix_transpose]
    rw [e, ← hGz, dotProduct_mulVec, ← mulVec_transpose, hsym]
    erw [chainMatrix_mulVec_tailNums]
    simp only [dotProduct]
    erw [Fin.sum_univ_succ]
    simp
  -- the tail of the solution differs from the solution of the tail along the tail numerators
  have htail : Fin.tail z = z' + (z 0 / num t) • fun i => (tailNums t i : ℚ) := by
    have key : G' *ᵥ Fin.tail z =
        G' *ᵥ (z' + (z 0 / num t) • fun i => (tailNums t i : ℚ)) := by
      rw [mulVec_add, mulVec_smul, hGz', hG', chainMatrix_mulVec_tailNums]
      funext i
      have h := congrFun hGz i.succ
      rw [hG] at h
      erw [chainMatrix_mulVec_succ] at h
      simp only [hX, Fin.cons_succ] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs at h ⊢ with hi <;> [field_simp; skip] <;> linear_combination h
    simpa [mulVec_mulVec, nonsing_inv_mul G' hu'] using congrArg (G'⁻¹ *ᵥ ·) key
  have hsq : covectorSquare (a :: t) (Fin.cons x ξ) = X ⬝ᵥ z := rfl
  have hsq' : covectorSquare t ξ = (fun i => (ξ i : ℚ)) ⬝ᵥ z' := rfl
  have hNt : (fun i => (ξ i : ℚ)) ⬝ᵥ (fun i => (tailNums t i : ℚ)) = (firstPairing t ξ : ℚ) := by
    rw [dotProduct_comm]
    simp only [firstPairing, dotProduct]
    push_cast
    rfl
  have hsplit : X ⬝ᵥ z = (x : ℚ) * z 0 + (fun i => (ξ i : ℚ)) ⬝ᵥ Fin.tail z := by
    simp only [dotProduct, Fin.tail]
    rw [Fin.sum_univ_succ]
    simp [hX]
  rw [hsq, hsq', hsplit, htail, dotProduct_add, dotProduct_smul, hNt, hN, smul_eq_mul]
  have hN' := hN
  rw [firstPairing_cons] at hN'
  push_cast at hN'
  field_simp
  linear_combination (z 0) * hN'

/-- The pairing of a characteristic covector has the parity of `p + q + 1`. -/
theorem even_firstPairing_add : ∀ (l : List ℤ) (ξ : Fin l.length → ℤ), IsCharCovector l ξ →
    Even (firstPairing l ξ + num l + den l + 1)
  | [], ξ, _ => by simp
  | a :: t, ξ, h => by
    obtain ⟨x, ξ, rfl⟩ : ∃ x ξ', ξ = Fin.cons x ξ' :=
      ⟨ξ 0, Fin.tail ξ, (Fin.cons_self_tail ξ).symm⟩
    have ih := even_firstPairing_add t ξ fun i => by
      have := h i.succ
      simp at this
      exact this
    have h0 : Even (x + a) := by
      have := h 0
      simp at this
      exact this
    rw [firstPairing_cons, num_cons, den_cons]
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := h0
    exact ⟨k + num t * m - den t, by linear_combination hk + num t * hm⟩

end FarFloer.LensSpace

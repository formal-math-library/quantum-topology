/-
The numerical part of the integral of a chain of Hopf links.
-/
import Canon.Lemmas.Aarhus.ThetaExp
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Jacobi.GaussianParts.Blocks
import Canon.Lemmas.LinearAlgebra.ChainMatrix

/-!
# The numbers in the integral of a chain

The pairing of several wheels elements with a matrix is a product of one exponential of `θ` for
each of them and one two-colour pairing `P` for each two of them. Here this product is computed
for the two matrices of a chain, and the value of a chain is normalised by those of the two framed
unknots.

## Main definitions

* `Aarhus.pairProduct P A col`: the product for the wheels elements at the colours `col`.
* `Aarhus.chainValue P a`: the value of the integral of a chain.

## Main results

* `Aarhus.pairProduct_ends`, `Aarhus.pairProduct_firstMatrix`: the two products of a chain.
* `Aarhus.inverse_pow_mul_chainValue`: the normalised value is `P (1 / p) / P 1` times the
  exponential of the Dedekind sum.
* `Aarhus.chainValue_zero_zero`: the chain of two zeros.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Matrix Finset

variable (P : ℂ → Space.Completed ℂ)

/-- The product `∏ u, exp (-A_uu θ / 48) · ∏ u < v, P (A_uv)` at the colours `col`. -/
def pairProduct {m r : ℕ} (A : Matrix (Colour m) (Colour m) ℂ) (col : Fin r → Colour m) :
    Space.Completed ℂ :=
  (∏ u, thetaExp (-(A (col u) (col u)) / 48)) *
    ∏ u, ∏ v ∈ Finset.Ioi u, P (A (col u) (col v))

/-- The matrix of a chain over the complex numbers. -/
abbrev complexChain {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.chain a).map (Int.cast : ℤ → ℂ)

/-- The value of the integral of the chain `a`, from the corners of the inverse of its matrix. -/
def chainValue {l : ℕ} (a : Fin (l + 1) → ℤ) : Space.Completed ℂ :=
  Ring.inverse (P 1) ^ (l + 2) *
      thetaExp (-((∑ i, (a i : ℂ)) + (complexChain a)⁻¹ 0 0 +
        (complexChain a)⁻¹ (Fin.last l) (Fin.last l)) / 48) *
    P ((complexChain a)⁻¹ 0 (Fin.last l))

/-- The product of the ends of a chain. -/
theorem pairProduct_ends {l : ℕ} (A : Matrix (Colour (l + 1)) (Colour (l + 1)) ℂ) :
    pairProduct P A ![0, Fin.last l] =
      thetaExp (-(A 0 0 + A (Fin.last l) (Fin.last l)) / 48) * P (A 0 (Fin.last l)) := by
  have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  simp [pairProduct, Fin.prod_univ_two, h0, h1, ← thetaExp_add, add_div, add_comm]

/-- The path of the wheels of a chain: the plain one at the first end, the barred ones, and the
plain one at the last end. -/
def chainColours (l : ℕ) : Fin (l + 3) → Colour (l + 1 + (l + 1)) :=
  Fin.cons (Fin.natAdd (l + 1) 0)
    (Fin.snoc (Fin.castAdd (l + 1)) (Fin.natAdd (l + 1) (Fin.last l)))

/-- The matrix of the first stage along the path: `-1` at neighbours and zero elsewhere. -/
theorem firstMatrix_chainColours {l : ℕ} (a : Fin (l + 1) → ℤ) {u v : Fin (l + 3)} (h : u < v) :
    firstMatrix (complexChain a) (chainColours l u) (chainColours l v) =
      if (u : ℕ) + 1 = v then -1 else 0 := by
  have hsymm := isSymm_firstMatrix (Λ := complexChain a) ((Matrix.chain_isSymm a).map _)
  obtain ⟨v, rfl⟩ : ∃ v', Fin.succ v' = v :=
    Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le u) h))
  induction u using Fin.cases with
  | zero =>
    induction v using Fin.lastCases with
    | last =>
      simp only [chainColours, Fin.cons_zero, Fin.cons_succ, Fin.snoc_last,
        firstMatrix_natAdd_natAdd]
      simp
    | cast i =>
      simp only [chainColours, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc]
      rw [hsymm.apply, firstMatrix_castAdd_natAdd, Matrix.one_apply]
      by_cases hi : (i : ℕ) = 0
      · simp [Fin.ext_iff, hi]
      · simp [Fin.ext_iff, hi]
  | succ u =>
    rw [Fin.succ_lt_succ_iff] at h
    induction u using Fin.lastCases with
    | last => exact absurd h (Fin.le_last v).not_gt
    | cast i =>
      induction v using Fin.lastCases with
      | last =>
        simp only [chainColours, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
        rw [firstMatrix_castAdd_natAdd, Matrix.one_apply]
        by_cases hi : (i : ℕ) = l <;> simp [Fin.ext_iff, hi]
      | cast j =>
        rw [Fin.castSucc_lt_castSucc_iff] at h
        have h' : ¬ (j : ℕ) + 1 = i := by have := Fin.lt_def.1 h; omega
        simp only [chainColours, Fin.cons_succ, Fin.snoc_castSucc]
        rw [firstMatrix_castAdd_castAdd]
        by_cases hi : (i : ℕ) + 1 = j <;> simp [Matrix.chain, h.ne, h', hi]

/-- The pairs of neighbours in a chain. -/
theorem prod_chain_neighbours {M : Type*} [CommMonoid M] {n : ℕ} (c : M) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, if (i : ℕ) + 1 = j then c else 1) = c ^ n := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j ∈ Finset.Ioi (Fin.last n),
      if (Fin.last n : ℕ) + 1 = j then c else 1) = 1 :=
    Finset.prod_eq_one fun j _ => if_neg (by simp; omega)
  have hone : ∀ i : Fin n, (∏ j ∈ Finset.Ioi i.castSucc,
      if (i.castSucc : ℕ) + 1 = j then c else 1) = c := fun i => by
    rw [Finset.prod_eq_single i.succ (fun j _ hj => if_neg fun h => hj (Fin.ext (by
      simpa using h.symm))) (fun h => absurd (Finset.mem_Ioi.2 (Fin.castSucc_lt_succ (i := i))) h)]
    simp
  rw [hlast, mul_one, Finset.prod_congr rfl fun i _ => hone i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The diagonal along the path. -/
theorem sum_firstMatrix_chainColours {l : ℕ} (a : Fin (l + 1) → ℤ) :
    (∑ u, -firstMatrix (complexChain a) (chainColours l u) (chainColours l u) / 48) =
      (∑ i, (a i : ℂ)) / 48 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [chainColours, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
    firstMatrix_castAdd_castAdd, firstMatrix_natAdd_natAdd]
  simp [Matrix.chain, Finset.sum_div]

variable {P}

/-- **The product for the barred and plain colours of a chain.** -/
theorem pairProduct_firstMatrix (hP0 : P 0 = 1) (hP : ∀ c, P (-c) = P c) {l : ℕ}
    (a : Fin (l + 1) → ℤ) :
    pairProduct P (firstMatrix (complexChain a)) (chainColours l) =
      thetaExp ((∑ i, (a i : ℂ)) / 48) * P 1 ^ (l + 2) := by
  rw [pairProduct, ← thetaExp_sum, sum_firstMatrix_chainColours, ← prod_chain_neighbours (P 1)]
  congr 1
  refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun v hv => ?_
  rw [firstMatrix_chainColours a (Finset.mem_Ioi.1 hv)]
  split_ifs
  · exact hP 1
  · exact hP0

/-- The corners of the inverse of the complex matrix of a regular chain. -/
theorem complexChain_inv_apply {l : ℕ} (a : Fin (l + 1) → ℤ) (h : Matrix.IsChainRegular a) :
    (complexChain a)⁻¹ 0 0 = Matrix.chainState a 1 0 / Matrix.chainState a 0 0 ∧
      (complexChain a)⁻¹ (Fin.last l) (Fin.last l) =
        Matrix.chainState a 0 1 / Matrix.chainState a 0 0 ∧
      (complexChain a)⁻¹ 0 (Fin.last l) = (-1) ^ l / (Matrix.chainState a 0 0 : ℂ) := by
  obtain ⟨h00, hll, -, h0l⟩ := Matrix.chain_inv_apply a h
  set B := (Matrix.chain a).map (Int.cast : ℤ → ℝ)
  have hu := Matrix.isUnit_det_chain_map a h
  have hmap : B.map Complex.ofRealHom = complexChain a := by
    ext i j
    simp [B, complexChain]
  have hinv : (complexChain a)⁻¹ = B⁻¹.map Complex.ofRealHom := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _)
      (map_one _)]
  rw [hinv, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, h00, hll, h0l]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The complex matrix of a regular chain is invertible. -/
theorem isUnit_det_complexChain {l : ℕ} (a : Fin (l + 1) → ℤ) (h : Matrix.IsChainRegular a) :
    IsUnit (complexChain a).det := by
  rw [show complexChain a = (Int.castRingHom ℂ).mapMatrix (Matrix.chain a) from rfl,
    ← RingHom.map_det, Matrix.det_chain a h]
  exact isUnit_iff_ne_zero.2 (by simpa using h.1)

/-- The value for an unknot with framing `1` or `-1`. -/
theorem chainValue_unknot (h1 : IsUnit (P 1)) (hP : ∀ c, P (-c) = P c) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    chainValue P (fun _ : Fin 1 => ε) = Ring.inverse (P 1) * thetaExp (-(ε : ℂ) / 16) := by
  have hs : Matrix.chainState (fun _ : Fin 1 => ε) 0 0 = ε ∧
      Matrix.chainState (fun _ : Fin 1 => ε) 1 0 = 1 ∧
      Matrix.chainState (fun _ : Fin 1 => ε) 0 1 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.chainState]
  have hreg : Matrix.IsChainRegular (fun _ : Fin 1 => ε) := by
    refine ⟨?_, trivial⟩
    rw [hs.1]
    rcases hε with rfl | rfl <;> norm_num
  obtain ⟨e00, ell, e0l⟩ := complexChain_inv_apply _ hreg
  have hinv : (1 : ℂ) / (ε : ℂ) = ε := by rcases hε with rfl | rfl <;> norm_num
  have hPe : P (ε : ℂ) = P 1 := by rcases hε with rfl | rfl <;> simp [hP]
  rw [chainValue, e00, ell, e0l, hs.1, hs.2.1, hs.2.2, pow_zero, Int.cast_one, hinv, hPe,
    show (0 : ℕ) + 2 = 1 + 1 from rfl, pow_succ, pow_one]
  rw [mul_right_comm, mul_assoc (Ring.inverse (P 1)), Ring.inverse_mul_cancel _ h1, mul_one]
  congr 2
  simp
  ring

/-- The inverse of the value for an unknot. -/
theorem inverse_unknot (h1 : IsUnit (P 1)) (c : ℂ) :
    Ring.inverse (Ring.inverse (P 1) * thetaExp c) = P 1 * thetaExp (-c) := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := isUnit_thetaExp c
  have hvi : ((v⁻¹ : (Space.Completed ℂ)ˣ) : Space.Completed ℂ) = thetaExp (-c) := by
    rw [← Ring.inverse_unit, hv, inverse_thetaExp]
  rw [← hu, ← hv, Ring.inverse_unit, ← Units.val_mul, Ring.inverse_unit, mul_inv, inv_inv,
    Units.val_mul, hvi]

/-- **The normalised value of a chain.** -/
theorem inverse_pow_mul_chainValue (h1 : IsUnit (P 1)) (hP : ∀ c, P (-c) = P c) {l : ℕ}
    (a : Fin (l + 1) → ℤ) (h : Matrix.IsChainRegular a) {p : ℕ} (hp : 1 ≤ p) {q : ℤ}
    (hs : Matrix.chainState a 0 0 = p ∧ Matrix.chainState a 1 0 = q ∨
      Matrix.chainState a 0 0 = -(p : ℤ) ∧ Matrix.chainState a 1 0 = -q) :
    Ring.inverse (chainValue P fun _ : Fin 1 => 1) ^
          ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (chainValue P fun _ : Fin 1 => -1) ^
          ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).negInertia *
        chainValue P a =
      Ring.inverse (P 1) * P ((p : ℂ)⁻¹) * thetaExp (-(dedekindSum q p : ℂ) / 4) := by
  set B := (Matrix.chain a).map (Int.cast : ℤ → ℝ) with hB
  have hcard : B.posInertia + B.negInertia = l + 1 := by
    rw [hB, Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero (Matrix.chain_isSymm a)
      (by rw [Matrix.det_chain a h]; exact h.1), Fintype.card_fin]
  obtain ⟨e00, ell, e0l⟩ := complexChain_inv_apply a h
  have hded := Matrix.chain_dedekind a h
  have harg : Int.sign (Matrix.chainState a 0 0) * Matrix.chainState a 1 0 = q ∧
      (Matrix.chainState a 0 0).natAbs = p := by
    have hp' : (p : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', hp']
  rw [harg.1, harg.2] at hded
  have hPc : P ((complexChain a)⁻¹ 0 (Fin.last l)) = P ((p : ℂ)⁻¹) := by
    rw [e0l]
    rcases neg_one_pow_eq_or ℂ l with e | e <;> rcases hs with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp [e, e', neg_div, div_neg, hP]
  have hsig : ((B.signature : ℤ) : ℂ) = (B.posInertia : ℂ) - (B.negInertia : ℂ) := by
    simp [Matrix.signature]
  have key : (∑ i, (a i : ℂ)) + (complexChain a)⁻¹ 0 0 +
      (complexChain a)⁻¹ (Fin.last l) (Fin.last l) =
        12 * (dedekindSum q p : ℂ) + 3 * ((B.posInertia : ℂ) - B.negInertia) := by
    rw [e00, ell, ← hsig]
    have hc := congrArg (fun x : ℚ => (x : ℂ)) hded
    push_cast at hc
    rw [add_div] at hc
    linear_combination hc
  rw [chainValue_unknot h1 hP (Or.inl rfl), chainValue_unknot h1 hP (Or.inr rfl),
    inverse_unknot h1, inverse_unknot h1, chainValue, hPc, key, mul_pow, mul_pow, thetaExp_pow,
    thetaExp_pow]
  have hu : P 1 ^ (l + 1) * Ring.inverse (P 1) ^ (l + 2) = Ring.inverse (P 1) := by
    rw [pow_succ _ (l + 1), ← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ h1, one_pow,
      one_mul]
  have ht : thetaExp ((B.posInertia : ℂ) * -(-((1 : ℤ) : ℂ) / 16)) *
      thetaExp ((B.negInertia : ℂ) * -(-((-1 : ℤ) : ℂ) / 16)) *
      thetaExp (-(12 * (dedekindSum q p : ℂ) +
        3 * ((B.posInertia : ℂ) - B.negInertia)) / 48) =
      thetaExp (-(dedekindSum q p : ℂ) / 4) := by
    rw [← thetaExp_add, ← thetaExp_add]
    congr 1
    push_cast
    ring
  calc _ = P 1 ^ (B.posInertia + B.negInertia) * Ring.inverse (P 1) ^ (l + 2) * P ((p : ℂ)⁻¹) *
        (thetaExp ((B.posInertia : ℂ) * -(-((1 : ℤ) : ℂ) / 16)) *
          thetaExp ((B.negInertia : ℂ) * -(-((-1 : ℤ) : ℂ) / 16)) *
          thetaExp (-(12 * (dedekindSum q p : ℂ) +
            3 * ((B.posInertia : ℂ) - B.negInertia)) / 48)) := by
          rw [pow_add]; ring
    _ = _ := by rw [hcard, hu, ht]

/-- The chain with the framings `0`, `0`: a sphere. -/
theorem chainValue_zero_zero :
    chainValue P (![0, 0] : Fin 2 → ℤ) = Ring.inverse (P 1) ^ 3 * P 1 ∧
      ((Matrix.chain (![0, 0] : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((Matrix.chain (![0, 0] : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ)).negInertia = 1 := by
  have hinv : (complexChain (![0, 0] : Fin 2 → ℤ))⁻¹ = !![0, 1; 1, 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexChain, Matrix.chain, Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · simp [chainValue, hinv, thetaExp_zero, Fin.sum_univ_two]
  · have hdet : ((Matrix.chain (![0, 0] : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ)).det < 0 := by
      simp [Matrix.det_fin_two, Matrix.chain]
    exact Matrix.posInertia_negInertia_of_card_two_of_det_neg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.chain]) (by simp) hdet

/-- **The normalised value of the chain of two zeros**, with `p = 1` and `q = 0`. -/
theorem inverse_pow_mul_chainValue_zero_zero (h1 : IsUnit (P 1)) (hP : ∀ c, P (-c) = P c) :
    Ring.inverse (chainValue P fun _ : Fin 1 => 1) ^
          ((Matrix.chain (![0, 0] : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (chainValue P fun _ : Fin 1 => -1) ^
          ((Matrix.chain (![0, 0] : Fin 2 → ℤ)).map (Int.cast : ℤ → ℝ)).negInertia *
        chainValue P (![0, 0] : Fin 2 → ℤ) = 1 := by
  obtain ⟨hv, hp, hn⟩ := chainValue_zero_zero (P := P)
  rw [hv, hp, hn, chainValue_unknot h1 hP (Or.inl rfl), chainValue_unknot h1 hP (Or.inr rfl),
    inverse_unknot h1, inverse_unknot h1, pow_one, pow_one]
  have ht : thetaExp (-(-((1 : ℤ) : ℂ) / 16)) * thetaExp (-(-((-1 : ℤ) : ℂ) / 16)) = 1 := by
    rw [← thetaExp_add, ← thetaExp_zero]
    congr 1
    push_cast
    ring
  have hu : P 1 * Ring.inverse (P 1) = 1 := Ring.mul_inverse_cancel _ h1
  calc _ = (thetaExp (-(-((1 : ℤ) : ℂ) / 16)) * thetaExp (-(-((-1 : ℤ) : ℂ) / 16))) *
        (P 1 * Ring.inverse (P 1)) ^ 3 := by ring
    _ = 1 := by rw [ht, hu, one_pow, one_mul]

end Aarhus

end

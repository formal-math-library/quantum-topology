/-
Integral symmetric forms: solving for a dual vector, and characteristic covectors.
-/
import Canon.Lemmas.Inertia.Perturbation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Integral symmetric forms

A functional on a lattice with a symmetric form has a positive multiple represented by a vector
exactly when it vanishes on the radical of the form.  A functional is characteristic when its value
on every vector has the parity of the square of the vector; the square of such a functional for a
unimodular form is the signature modulo four.

The last fact is proved over `ℤ/4`: there the square is the size of the matrix plus its determinant
less one.  This holds for blocks of size one and two, and splitting off an invertible block respects
it.

## Main results

* `FurtherNotions.ChernSquare.exists_mulVec_eq`: representing a multiple of a functional.
* `FurtherNotions.ChernSquare.hasCharacteristicSquares`: characteristic squares over `ℤ/4`.
* `FurtherNotions.ChernSquare.four_dvd_sub_signature`: the square and the signature.
-/

open Matrix

namespace FurtherNotions.ChernSquare

/-- Rational numbers have a common denominator. -/
theorem exists_clear {ι : Type*} [Finite ι] (r : ι → ℚ) :
    ∃ (m : ℤ) (k : ι → ℤ), 0 < m ∧ ∀ i, (k i : ℚ) = m * r i := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) r
  choose k hk using hm
  have hm0 := nonZeroDivisors.coe_ne_zero m
  refine ⟨m * m, fun i => m * k i, mul_self_pos.2 hm0, fun i => ?_⟩
  have := hk i
  simp only [algebraMap_int_eq, Int.coe_castRingHom, zsmul_eq_mul] at this
  push_cast
  rw [this]
  ring

/-- **Solving a symmetric system.**  A vector orthogonal to the integral kernel of a symmetric
matrix has a positive multiple in its integral image. -/
theorem exists_mulVec_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm) {l : Fin n → ℤ}
    (h : ∀ r : Fin n → ℤ, M *ᵥ r = 0 → r ⬝ᵥ l = 0) :
    ∃ (m : ℤ) (w : Fin n → ℤ), 0 < m ∧ M *ᵥ w = m • l := by
  set Q : Matrix (Fin n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ) with hQ
  have hcast : ∀ w : Fin n → ℤ, Q *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := fun w =>
    funext fun i => by simp [Q, Matrix.mulVec, dotProduct]
  have hl : (fun i => (l i : ℚ)) ∈ LinearMap.range Q.mulVecLin := by
    by_contra hn
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    set r : Fin n → ℚ := fun i => f (Pi.single i 1) with hr
    have hfr : ∀ u : Fin n → ℚ, f u = r ⬝ᵥ u := fun u => by
      conv_lhs => rw [← Finset.univ_sum_single u]
      simp only [map_sum, dotProduct, hr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (u i) : Fin n → ℚ) = u i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    obtain ⟨m, k, hm, hk⟩ := exists_clear r
    have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm.ne'
    have hk' : (fun i => (k i : ℚ)) = (m : ℚ) • r := funext fun i => by simp [hk i]
    have hker : M *ᵥ k = 0 := by
      have h0 : Q *ᵥ r = 0 := by
        refine dotProduct_eq_zero _ fun u => ?_
        have h1 : f (Q *ᵥ u) = 0 := by
          have : f (Q *ᵥ u) ∈ (LinearMap.range Q.mulVecLin).map f := ⟨_, ⟨u, rfl⟩, rfl⟩
          rwa [hf0, Submodule.mem_bot] at this
        have hQs : Qᵀ = Q := by rw [hQ, ← Matrix.transpose_map, hM.eq]
        rw [hfr, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQs] at h1
        exact h1
      have h1 := hcast k
      rw [hk', Matrix.mulVec_smul, h0, smul_zero] at h1
      exact funext fun i => Int.cast_injective ((congrFun h1 i).symm.trans Int.cast_zero.symm)
    refine hf ?_
    rw [hfr]
    have h2 : ((k ⬝ᵥ l : ℤ) : ℚ) = m * (r ⬝ᵥ fun i => (l i : ℚ)) := by
      simp [dotProduct, Finset.mul_sum, hk, mul_assoc]
    rw [h k hker, Int.cast_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hm'
  obtain ⟨u, hu⟩ := hl
  obtain ⟨m, w, hm, hw⟩ := exists_clear u
  refine ⟨m, w, hm, funext fun i => ?_⟩
  have h1 := congrFun (hcast w) i
  rw [show (fun i => (w i : ℚ)) = (m : ℚ) • u from funext fun i => by simp [hw i],
    Matrix.mulVec_smul, show Q *ᵥ u = _ from hu] at h1
  simp at h1
  have : ((m * l i : ℤ) : ℚ) = ((M *ᵥ w) i : ℤ) := by push_cast; exact h1
  simpa using (Int.cast_injective this).symm

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The square of a characteristic vector `M w` of a symmetric matrix over `ℤ/4` is the size of the
matrix plus its determinant less one. -/
def HasCharacteristicSquares (M : Matrix ι ι (ZMod 4)) : Prop :=
  ∀ w : ι → ZMod 4, (∀ i, 2 * (M *ᵥ w) i = 2 * M i i) →
    w ⬝ᵥ M *ᵥ w = Fintype.card ι + M.det - 1

/-- A characteristic covector has the parity of the square on all vectors. -/
theorem two_mul_dotProduct {M : Matrix ι ι (ZMod 4)} (hM : Mᵀ = M) {c : ι → ZMod 4}
    (hc : ∀ i, 2 * c i = 2 * M i i) (y : ι → ZMod 4) : 2 * (c ⬝ᵥ y) = 2 * (y ⬝ᵥ M *ᵥ y) := by
  let φ : (ι → ZMod 4) →+ ZMod 4 :=
    AddMonoidHom.mk' (fun y => 2 * (c ⬝ᵥ y) - 2 * (y ⬝ᵥ M *ᵥ y)) fun u w => by
      have hsym : w ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ w := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
      have h4 : (4 : ZMod 4) = 0 := rfl
      simp only [dotProduct_add, add_dotProduct, mulVec_add, hsym]
      linear_combination -(u ⬝ᵥ M *ᵥ w) * h4
  have hφ : φ = 0 := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    have hsq : ∀ u : ZMod 4, 2 * (u * u) = 2 * u := by decide
    show 2 * (c ⬝ᵥ Pi.single i x) - 2 * (Pi.single i x ⬝ᵥ M *ᵥ Pi.single i x) = 0
    rw [dotProduct_single, single_dotProduct, mulVec_single]
    simp only [MulOpposite.smul_eq_mul_unop, Pi.smul_apply, col_apply, MulOpposite.unop_op]
    linear_combination x * hc i - M i i * hsq x
  exact sub_eq_zero.1 (DFunLike.congr_fun hφ y)

/-- The property does not depend on the numbering. -/
theorem HasCharacteristicSquares.of_submatrix {M : Matrix ι ι (ZMod 4)} (e : κ ≃ ι)
    (h : HasCharacteristicSquares (M.submatrix e e)) : HasCharacteristicSquares M := by
  intro w hw
  have e₁ : M.submatrix e e *ᵥ (w ∘ e) = (M *ᵥ w) ∘ e := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have := h (w ∘ e) fun i => by rw [e₁]; exact hw (e i)
  rw [e₁, det_submatrix_equiv_self, Fintype.card_congr e] at this
  rw [← this]
  exact (Equiv.sum_comp e fun i => w i * (M *ᵥ w) i).symm

/-- **The step**: a symmetric matrix with an invertible block has the property when the block and
its complement have it. -/
theorem HasCharacteristicSquares.fromBlocks {A : Matrix κ κ (ZMod 4)} {B : Matrix κ ι (ZMod 4)}
    {D : Matrix ι ι (ZMod 4)} (hA : Aᵀ = A) [Invertible A]
    (h₁ : HasCharacteristicSquares A) (h₂ : HasCharacteristicSquares (D - Bᵀ * ⅟A * B))
    (hu : IsUnit (D - Bᵀ * ⅟A * B).det) :
    HasCharacteristicSquares (fromBlocks A B Bᵀ D) := by
  intro w hw
  obtain ⟨w₁, w₂, rfl⟩ : ∃ w₁ w₂, w = Sum.elim w₁ w₂ :=
    ⟨w ∘ Sum.inl, w ∘ Sum.inr, (Sum.elim_comp_inl_inr w).symm⟩
  set c₁ := A *ᵥ w₁ + B *ᵥ w₂ with hc₁
  set c₂ := Bᵀ *ᵥ w₁ + D *ᵥ w₂ with hc₂
  have hc : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim w₁ w₂ = Sum.elim c₁ c₂ :=
    fromBlocks_mulVec _ _ _ _ _
  rw [hc] at hw ⊢
  have hi : (⅟A)ᵀ = ⅟A := by
    rw [invOf_eq_nonsing_inv, transpose_nonsing_inv, hA]
  have hAi : ∀ u, A *ᵥ (⅟A *ᵥ u) = u := fun u => by rw [mulVec_mulVec, mul_invOf_self, one_mulVec]
  have hiA : ∀ u, ⅟A *ᵥ (A *ᵥ u) = u := fun u => by rw [mulVec_mulVec, invOf_mul_self, one_mulVec]
  have hw₁ : w₁ = ⅟A *ᵥ c₁ - ⅟A *ᵥ (B *ᵥ w₂) := by
    rw [hc₁, mulVec_add, hiA, add_sub_cancel_right]
  have hS : (D - Bᵀ * ⅟A * B) *ᵥ w₂ = c₂ - Bᵀ *ᵥ (⅟A *ᵥ c₁) := by
    rw [hc₂, sub_mulVec]
    nth_rw 1 [hw₁]
    rw [mulVec_sub, mulVec_mulVec (v := B *ᵥ w₂), mulVec_mulVec (v := w₂)]
    abel
  set u := ⅟A *ᵥ c₁ with hu'
  have e₁ : u ⬝ᵥ c₁ = Fintype.card κ + A.det - 1 := by
    have := h₁ u fun i => by
      rw [hAi]
      simpa using hw (Sum.inl i)
    rwa [hAi] at this
  have e₂ := h₂ w₂ fun i => by
    have hx : (Bᵀ *ᵥ u) i = c₁ ⬝ᵥ ⅟A *ᵥ B.col i := by
      rw [hu', dotProduct_mulVec, ← mulVec_transpose, hi, dotProduct_comm]
      rfl
    have hy : (Bᵀ * ⅟A * B) i i = (⅟A *ᵥ B.col i) ⬝ᵥ A *ᵥ (⅟A *ᵥ B.col i) := by
      rw [hAi, dotProduct_comm, Matrix.mul_assoc]
      rfl
    have hi₂ := hw (Sum.inr i)
    simp only [Sum.elim_inr, fromBlocks_apply₂₂] at hi₂
    rw [hS, Pi.sub_apply, Matrix.sub_apply, hx, hy, mul_sub, mul_sub, hi₂,
      two_mul_dotProduct hA fun j => by simpa using hw (Sum.inl j)]
  have hsum : w₁ ⬝ᵥ c₁ + w₂ ⬝ᵥ c₂ = u ⬝ᵥ c₁ + w₂ ⬝ᵥ (D - Bᵀ * ⅟A * B) *ᵥ w₂ := by
    have h₃ : (⅟A *ᵥ (B *ᵥ w₂)) ⬝ᵥ c₁ = w₂ ⬝ᵥ Bᵀ *ᵥ u := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hi, dotProduct_mulVec,
        ← mulVec_transpose, dotProduct_comm]
    rw [hS, dotProduct_sub, ← h₃]
    nth_rw 1 [hw₁]
    rw [sub_dotProduct]
    ring
  have hunits : ∀ a a' b b' : ZMod 4, a * a' = 1 → b * b' = 1 → a + b - 1 = a * b := by decide
  obtain ⟨a', ha'⟩ := ((isUnit_iff_isUnit_det A).1 (isUnit_of_invertible A)).exists_right_inv
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  rw [sumElim_dotProduct_sumElim, hsum, e₁, e₂, det_fromBlocks₁₁, ← hunits _ _ _ _ ha' hb',
    Fintype.card_sum]
  push_cast
  ring

/-- An invertible matrix of size one has the property. -/
theorem hasCharacteristicSquares_one {M : Matrix (Fin 1) (Fin 1) (ZMod 4)} (hu : IsUnit M.det) :
    HasCharacteristicSquares M := by
  intro w hw
  have key : ∀ m m' w : ZMod 4, m * m' = 1 → 2 * (m * w) = 2 * m → w * (m * w) = 1 + m - 1 := by
    decide
  obtain ⟨m', hm'⟩ := hu.exists_right_inv
  rw [det_fin_one] at hm' ⊢
  have h0 := hw 0
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one] at h0 ⊢
  exact key _ _ _ hm' h0

/-- A symmetric matrix of size two with even diagonal entries and odd others has the property. -/
theorem hasCharacteristicSquares_two {M : Matrix (Fin 2) (Fin 2) (ZMod 4)} (hM : Mᵀ = M)
    (h₀ : 2 * M 0 0 = 0) (h₁ : 2 * M 1 1 = 0) (h : M 0 1 * M 0 1 = 1) :
    HasCharacteristicSquares M := by
  intro w hw
  have key : ∀ a b c, 2 * a = 0 → 2 * c = 0 → b * b = 1 → ∀ u v : ZMod 4,
      2 * (a * u + b * v) = 2 * a → 2 * (b * u + c * v) = 2 * c →
        u * (a * u + b * v) + v * (b * u + c * v) = 2 + (a * c - b * b) - 1 := by
    decide
  have e : M 1 0 = M 0 1 := congrFun (congrFun hM 0) 1
  have e₀ := hw 0
  have e₁ := hw 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two, Fintype.card_fin, Nat.cast_ofNat,
    e] at e₀ e₁ ⊢
  exact key _ _ _ h₀ h₁ h _ _ e₀ e₁

/-- **Characteristic squares modulo four.**  Every invertible symmetric matrix over `ℤ/4` has the
property. -/
theorem hasCharacteristicSquares (n : ℕ) : ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n → ∀ {M : Matrix ι ι (ZMod 4)}, Mᵀ = M → IsUnit M.det →
      HasCharacteristicSquares M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ hn M hM hu
  -- the complement of an invertible block is smaller
  have step : ∀ {k : ℕ} (p : ι → Prop) [DecidablePred p] (e₀ : Fin k ≃ {i // p i}), 0 < k →
      IsUnit (M.submatrix (fun i => (e₀ i : ι)) fun i => (e₀ i : ι)).det →
      HasCharacteristicSquares (M.submatrix (fun i => (e₀ i : ι)) fun i => (e₀ i : ι)) →
      HasCharacteristicSquares M := by
    intro k p _ e₀ hk huA hA
    let e : Fin k ⊕ {i // ¬ p i} ≃ ι := (Equiv.sumCongr e₀ (Equiv.refl _)).trans (Equiv.sumCompl p)
    refine HasCharacteristicSquares.of_submatrix e ?_
    set A := M.submatrix (fun i => (e₀ i : ι)) fun i => (e₀ i : ι) with hAdef
    set B : Matrix (Fin k) {i // ¬ p i} (ZMod 4) := M.submatrix (fun i => (e₀ i : ι)) fun i => i
    set D : Matrix {i // ¬ p i} {i // ¬ p i} (ZMod 4) := M.submatrix (fun i => i) fun i => i
    have hblocks : M.submatrix e e = Matrix.fromBlocks A B Bᵀ D := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · exact (congrFun (congrFun hM _) _).symm
      · rfl
    have hAt : Aᵀ = A := by rw [hAdef, transpose_submatrix, hM]
    have hDt : Dᵀ = D := by
      show (M.submatrix _ _)ᵀ = M.submatrix _ _
      rw [transpose_submatrix, hM]
    let _ : Invertible A := A.invertibleOfIsUnitDet huA
    have hdet : M.det = A.det * (D - Bᵀ * ⅟A * B).det := by
      rw [← det_submatrix_equiv_self e, hblocks, det_fromBlocks₁₁]
    have hS : IsUnit (D - Bᵀ * ⅟A * B).det := isUnit_of_mul_isUnit_right (hdet ▸ hu)
    have hSt : (D - Bᵀ * ⅟A * B)ᵀ = D - Bᵀ * ⅟A * B := by
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hDt,
        invOf_eq_nonsing_inv, transpose_nonsing_inv, hAt, Matrix.mul_assoc]
    have hcard : Fintype.card {i // ¬ p i} < n := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin] at this
      omega
    rw [hblocks]
    exact hA.fromBlocks hAt (ih _ hcard rfl hSt hS) hS
  have hodd : ∀ u : ZMod 4, 2 * u ≠ 0 → u * u = 1 := by decide
  have single : ∀ i, 2 * M i i ≠ 0 → HasCharacteristicSquares M := fun i hi => by
    have hdet : IsUnit (M.submatrix (fun _ : Fin 1 => i) fun _ => i).det := by
      rw [det_fin_one]
      exact IsUnit.of_mul_eq_one _ (hodd _ hi)
    exact step (· = i) (Equiv.ofUnique (Fin 1) {j // j = i}) one_pos hdet
      (hasCharacteristicSquares_one hdet)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · intro w _
    simp [dotProduct]
  by_cases hi : 2 * M i i = 0
  swap
  · exact single i hi
  -- some entry of the row is odd
  obtain ⟨j, hj⟩ : ∃ j, 2 * M i j ≠ 0 := by
    by_contra! h
    have h0 : 2 * M.det = 0 := by
      have := det_updateRow_smul M i 2 (M i)
      rw [updateRow_eq_self] at this
      rw [← this]
      exact det_eq_zero_of_row_eq_zero i fun j => by simp [h j]
    have : ∀ u u' : ZMod 4, u * u' = 1 → 2 * u ≠ 0 := by decide
    obtain ⟨u', hu'⟩ := hu.exists_right_inv
    exact this _ _ hu' h0
  by_cases hjj : 2 * M j j = 0
  swap
  · exact single j hjj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  let f : Fin 2 → {k // k = i ∨ k = j} := ![⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f, hij.symm]
    · rintro ⟨k, rfl | rfl⟩
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hsub : M.submatrix (fun a => (f a : ι)) (fun a => (f a : ι)) =
      !![M i i, M i j; M i j, M j j] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [f]
    exact congrFun (congrFun hM i) j
  have hprod : ∀ a b c : ZMod 4, 2 * a = 0 → 2 * c = 0 → 2 * b ≠ 0 → (a * c - b * b) * 3 = 1 := by
    decide
  refine step (fun k => k = i ∨ k = j) (Equiv.ofBijective f hf) two_pos ?_ ?_
  · show IsUnit (M.submatrix (fun a => (f a : ι)) fun a => (f a : ι)).det
    rw [hsub, det_fin_two_of]
    exact IsUnit.of_mul_eq_one _ (hprod _ _ _ hi hjj hj)
  · show HasCharacteristicSquares (M.submatrix (fun a => (f a : ι)) fun a => (f a : ι))
    rw [hsub]
    exact hasCharacteristicSquares_two (by ext a b; fin_cases a <;> fin_cases b <;> rfl) hi hjj
      (hodd _ hj)

/-- **The square of a characteristic covector** of a unimodular form is its signature modulo
four. -/
theorem four_dvd_sub_signature {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.IsSymm)
    (hu : IsUnit M.det) {w : Fin n → ℤ} (hw : ∀ i, Even ((M *ᵥ w) i + M i i)) :
    4 ∣ w ⬝ᵥ M *ᵥ w - (M.map (Int.cast : ℤ → ℝ)).signature := by
  set Z : Matrix (Fin n) (Fin n) (ZMod 4) := M.map (Int.cast : ℤ → ZMod 4) with hZ
  have hcast : ∀ i, (Z *ᵥ fun i => (w i : ZMod 4)) i = ((M *ᵥ w) i : ZMod 4) := fun i => by
    simp [Z, mulVec, dotProduct]
  have hdet : Z.det = (M.det : ZMod 4) := by
    rw [hZ, show M.map (Int.cast : ℤ → ZMod 4) = (Int.castRingHom (ZMod 4)).mapMatrix M from rfl,
      ← RingHom.map_det]
    rfl
  have key := hasCharacteristicSquares n (Fintype.card_fin n) (M := Z)
    (by rw [hZ, ← transpose_map, hM.eq])
    (by rw [hdet]; exact hu.map (Int.castRingHom (ZMod 4))) (fun i => (w i : ZMod 4)) fun i => by
      rw [hcast]
      obtain ⟨k, hk⟩ := hw i
      have h4 : (4 : ZMod 4) = 0 := rfl
      have : ((M *ᵥ w) i : ZMod 4) + (M i i : ZMod 4) = k + k := by exact_mod_cast congrArg _ hk
      show 2 * ((M *ᵥ w) i : ZMod 4) = 2 * (M i i : ZMod 4)
      linear_combination 2 * this + ((k : ZMod 4) - M i i) * h4
  have hreal : (M.map (Int.cast : ℤ → ℝ)).det = M.det := ((Int.castRingHom ℝ).map_det M).symm
  obtain ⟨k, hk, hpos⟩ := exists_signature_eq_card_sub (B := M.map (Int.cast : ℤ → ℝ))
    (by
      ext i j
      simpa using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hM.eq i) j))
    (by
      rw [hreal]
      exact_mod_cast hu.ne_zero)
  have hdk : M.det = (-1) ^ k := by
    rw [hreal] at hpos
    have h' : 0 < (-1 : ℤ) ^ k * M.det := by exact_mod_cast hpos
    rcases Int.isUnit_iff.1 hu with h | h <;> rcases neg_one_pow_eq_or ℤ k with h'' | h'' <;>
      rw [h, h''] at h' ⊢ <;> omega
  rw [hk]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 ?_
  have e : ((w ⬝ᵥ M *ᵥ w : ℤ) : ZMod 4) = n + (-1) ^ k - 1 := by
    have : ((w ⬝ᵥ M *ᵥ w : ℤ) : ZMod 4) =
        (fun i => (w i : ZMod 4)) ⬝ᵥ Z *ᵥ fun i => (w i : ZMod 4) := by
      simp only [dotProduct, hcast]
      push_cast
      rfl
    rw [this, key, hdet, hdk, Fintype.card_fin]
    push_cast
    rfl
  push_cast
  rw [e, Fintype.card_fin]
  have h4 : (4 : ZMod 4) = 0 := rfl
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [pow_mul, neg_one_sq, one_pow]
    push_cast
    linear_combination (j : ZMod 4) * h4
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast
    linear_combination (j : ZMod 4) * h4

end FurtherNotions.ChernSquare

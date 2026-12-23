/-
A reflection matrix is invertible exactly when its quantum determinant is.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Alternating

/-!
# Invertibility and the quantum determinant

A matrix satisfying the reflection equation is invertible if and only if its quantum determinant
is, over any algebra and for any unit `q`.
-/

noncomputable section

open Matrix

namespace QuantumGroup.BraidedCopies

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- A braided copy is a conjugate of the first copy by a matrix of which the sign row is an
eigenvector with unit eigenvalue. -/
theorem exists_braidedCopy_eq_conj (A : Matrix (Fin N) (Fin N) B) (p : ℕ) (hp : p < N) :
    ∃ G : (Matrix (Fin N → Fin N) (Fin N → Fin N) B)ˣ,
      braidedCopy q A p hp = G.val * onLeg ⟨0, by omega⟩ A * G⁻¹.val ∧
        signRow q B N * G.val = ((-(↑q⁻¹ : k)) ^ p) • signRow q B N := by
  induction p with
  | zero => exact ⟨1, by simp [braidedCopy], by simp⟩
  | succ p ih =>
    obtain ⟨G, hC, hG⟩ := ih (by omega)
    refine ⟨adjBraiding q B N N p hp * G, ?_, ?_⟩
    · rw [braidedCopy_succ, hC, _root_.mul_inv_rev]
      simp only [Units.val_mul, mul_assoc]
    · rw [Units.val_mul, ← Matrix.mul_assoc,
        show (adjBraiding q B N N p hp).val = braiding q (posAt p hp) (posSucc p hp) from rfl,
        signRow_mul_braiding, Matrix.smul_mul, hG, smul_smul, ← pow_succ']

/-- The product of the first copies starts with the first one. -/
theorem exists_partialProduct_eq_first (A : Matrix (Fin N) (Fin N) B) (m : ℕ) (hm : m + 1 ≤ N) :
    ∃ Z, partialProduct q A (m + 1) hm = onLeg ⟨0, by omega⟩ A * Z := by
  induction m with
  | zero => exact ⟨1, by simp [partialProduct, braidedCopy]⟩
  | succ m ih =>
    obtain ⟨Z, hZ⟩ := ih (by omega)
    exact ⟨Z * braidedCopy q A (m + 1) (by omega), by rw [partialProduct, hZ, mul_assoc]⟩

/-- A row against a matrix on one factor. -/
theorem mul_onLeg_apply {κ : Type*} (u : Matrix κ (Fin N → Fin N) B) (P : Fin N)
    (A : Matrix (Fin N) (Fin N) B) (r : κ) (y : Fin N → Fin N) :
    (u * onLeg P A) r y = ∑ a, u r (Function.update y P a) * A a (y P) := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun a => Function.update y P a) (fun a b e => ?_) _ _
    (fun z hz => ?_) fun a => ?_
  · simpa using congrFun e P
  · simp only [onLeg, Matrix.of_apply]
    rw [if_neg, mul_zero]
    exact fun H => hz ⟨z P, funext fun l => by
      rcases eq_or_ne l P with rfl | hl
      · simp
      · simp [hl, H l hl]⟩
  · simp only [onLeg, Matrix.of_apply]
    rw [if_pos fun l hl => Function.update_of_ne hl _ _, Function.update_self]

/-- A matrix on one factor against a column. -/
theorem onLeg_mul_apply {κ : Type*} (v : Matrix (Fin N → Fin N) κ B) (P : Fin N)
    (A : Matrix (Fin N) (Fin N) B) (x : Fin N → Fin N) (s : κ) :
    (onLeg P A * v) x s = ∑ a, A (x P) a * v (Function.update x P a) s := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun a => Function.update x P a) (fun a b e => ?_) _ _
    (fun z hz => ?_) fun a => ?_
  · simpa using congrFun e P
  · simp only [onLeg, Matrix.of_apply]
    rw [if_neg, zero_mul]
    exact fun H => hz ⟨z P, funext fun l => by
      rcases eq_or_ne l P with rfl | hl
      · simp
      · simp [hl, H l hl]⟩
  · simp only [onLeg, Matrix.of_apply]
    rw [if_pos fun l hl => (Function.update_of_ne hl _ _).symm, Function.update_self]

/-- The sign is a unit at permutations and vanishes after changing one value. -/
theorem qSign_update_perm (σ : Equiv.Perm (Fin N)) (P b : Fin N) :
    qSign q (Function.update σ P b) =
      if b = σ P then (-(↑q⁻¹ : k)) ^ inversions σ else 0 := by
  by_cases hb : b = σ P
  · rw [if_pos hb, hb, Function.update_eq_self, qSign, if_pos σ.injective]
  · rw [if_neg hb, qSign, if_neg]
    intro hi
    have : σ.symm b ≠ P := fun e => hb (by rw [← e, Equiv.apply_symm_apply])
    refine this (hi ?_)
    simp [Function.update_of_ne this]

/-- The quantum determinant is a multiple of a reflection matrix from either side. -/
theorem exists_mul_eq_reflectionQDet {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) :
    (∃ M, M * A = Matrix.diagonal fun _ => reflectionQDet q A) ∧
      ∃ M, A * M = Matrix.diagonal fun _ => reflectionQDet q A := by
  obtain _ | n := N
  · exact ⟨⟨0, Matrix.ext fun i => i.elim0⟩, ⟨0, Matrix.ext fun i => i.elim0⟩⟩
  set P : Fin (n + 1) := ⟨0, by omega⟩ with hP
  have hu : ∀ m : ℕ, (↑((-q⁻¹ : kˣ) ^ m) : k) = (-(↑q⁻¹ : k)) ^ m := fun m => by simp
  have hY : braidedProduct q A = partialProduct q A (n + 1) le_rfl := braidedProduct_eq A
  have left : ∃ M, M * A = Matrix.diagonal fun _ => reflectionQDet q A := by
    obtain ⟨G, hC, hG⟩ := exists_braidedCopy_eq_conj (q := q) A n (by omega)
    set u : Matrix Unit (Fin (n + 1) → Fin (n + 1)) B :=
      signRow q B (n + 1) * partialProduct q A n (by omega) * G.val
    have e : u * onLeg P A = signRow q B (n + 1) * braidedProduct q A * G.val := by
      rw [hY, partialProduct, hC]
      simp only [u, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rfl
    have key : ∀ y : Fin (n + 1) → Fin (n + 1), ∑ a, u () (Function.update y P a) * A a (y P) =
        ((-(↑q⁻¹ : k)) ^ n * qSign q y) • reflectionQDet q A := by
      intro y
      rw [← mul_onLeg_apply, e, Matrix.mul_apply]
      simp only [signRow_mul_braidedProduct hA]
      have h := congrFun (congrFun hG ()) y
      rw [Matrix.mul_apply, Matrix.smul_apply] at h
      calc ∑ z, qSign q z • reflectionQDet q A * G.val z y
          = reflectionQDet q A * ∑ z, signRow q B (n + 1) () z * G.val z y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp [signRow, Algebra.smul_def, mul_assoc, Algebra.left_comm]
        _ = _ := by
            rw [h]
            rw [signRow, Matrix.of_apply, Algebra.smul_def, ← map_mul, ← Algebra.commutes,
              ← Algebra.smul_def]
    refine ⟨Matrix.of fun i a =>
      ((((-q⁻¹ : kˣ) ^ (n + inversions (Equiv.swap P i)))⁻¹ : kˣ) : k) •
        u () (Function.update (Equiv.swap P i) P a), Matrix.ext fun i b => ?_⟩
    have k1 := key (Function.update (Equiv.swap P i) P b)
    simp only [Function.update_idem, Function.update_self, qSign_update_perm,
      Equiv.swap_apply_left] at k1
    simp only [Matrix.mul_apply, Matrix.of_apply, smul_mul_assoc]
    rw [← Finset.smul_sum, k1]
    by_cases hbi : b = i
    · subst hbi
      rw [if_pos rfl, ← pow_add, ← hu, smul_smul, Units.inv_mul, one_smul, Matrix.diagonal_apply_eq]
    · rw [if_neg hbi, mul_zero, zero_smul, smul_zero, Matrix.diagonal_apply_ne _ (Ne.symm hbi)]
  have right : ∃ M, A * M = Matrix.diagonal fun _ => reflectionQDet q A := by
    obtain ⟨Z, hZ⟩ := exists_partialProduct_eq_first (q := q) A n le_rfl
    set v : Matrix (Fin (n + 1) → Fin (n + 1)) Unit B := Z * signCol q B (n + 1)
    have key : ∀ x : Fin (n + 1) → Fin (n + 1), ∑ a, A (x P) a * v (Function.update x P a) () =
        qSign q x • reflectionQDet q A := by
      intro x
      rw [← onLeg_mul_apply, ← braidedProduct_mul_signCol hA x, hY, hZ, Matrix.mul_assoc]
    refine ⟨Matrix.of fun a i =>
      ((((-q⁻¹ : kˣ) ^ inversions (Equiv.swap P i))⁻¹ : kˣ) : k) •
        v (Function.update (Equiv.swap P i) P a) (), Matrix.ext fun b i => ?_⟩
    have k1 := key (Function.update (Equiv.swap P i) P b)
    simp only [Function.update_idem, Function.update_self, qSign_update_perm,
      Equiv.swap_apply_left] at k1
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_smul_comm]
    rw [← Finset.smul_sum, k1]
    by_cases hbi : b = i
    · subst hbi
      rw [if_pos rfl, smul_smul, ← hu, Units.inv_mul, one_smul, Matrix.diagonal_apply_eq]
    · rw [if_neg hbi, zero_smul, smul_zero, Matrix.diagonal_apply_ne _ hbi]
  exact ⟨left, right⟩

/-- If a matrix satisfies the reflection equation and its quantum determinant is a unit, it is
invertible. -/
theorem isUnit_of_isUnit_reflectionQDet {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (hd : IsUnit (reflectionQDet q A)) : IsUnit A := by
  obtain ⟨δ, hδ⟩ := hd
  obtain ⟨⟨M, hM⟩, ⟨M', hM'⟩⟩ := exists_mul_eq_reflectionQDet hA
  have hl : Matrix.diagonal (fun _ => (↑δ⁻¹ : B)) * M * A = 1 := by
    simp [Matrix.mul_assoc, hM, Matrix.diagonal_mul_diagonal, ← hδ]
  have hr : A * (M' * Matrix.diagonal fun _ => (↑δ⁻¹ : B)) = 1 := by
    simp [← Matrix.mul_assoc, hM', Matrix.diagonal_mul_diagonal, ← hδ]
  exact isUnit_iff_exists.2 ⟨_, hr, by rwa [← left_inv_eq_right_inv hl hr]⟩

/-- If a matrix satisfying the reflection equation is invertible, so is its quantum
determinant. -/
theorem isUnit_reflectionQDet_of_isUnit {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (h : IsUnit A) : IsUnit (reflectionQDet q A) := by
  obtain ⟨Y, hY⟩ := isUnit_braidedProduct (q := q) h
  set D := reflectionQDet q A
  have hr : D * (signRow q B N * Y⁻¹.val) () id = 1 := by
    have e : signRow q B N * Y.val * Y⁻¹.val = signRow q B N := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have e1 := congrFun (congrFun e ()) id
    rw [Matrix.mul_apply, hY] at e1
    simp only [signRow_mul_braidedProduct hA] at e1
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun z _ => ?_).trans (e1.trans (by simp [signRow, qSign_id]))
    simp [D, signRow, Algebra.smul_def, mul_assoc, Algebra.left_comm]
  have hl : (Y⁻¹.val * signCol q B N) id () * D = 1 := by
    have e : Y⁻¹.val * (Y.val * signCol q B N) = signCol q B N := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have e1 := congrFun (congrFun e id) ()
    rw [Matrix.mul_apply, hY] at e1
    simp only [braidedProduct_mul_signCol hA] at e1
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun z _ => ?_).trans (e1.trans (by simp [signCol, qSign_id]))
    simp [D, signCol, Algebra.smul_def, mul_assoc]
  exact isUnit_iff_exists.2 ⟨_, hr, by rwa [← left_inv_eq_right_inv hl hr]⟩

/-- **A reflection matrix is invertible exactly when its quantum determinant is.** -/
theorem isUnit_iff_isUnit_reflectionQDet {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) : IsUnit A ↔ IsUnit (reflectionQDet q A) :=
  ⟨isUnit_reflectionQDet_of_isUnit hA, isUnit_of_isUnit_reflectionQDet hA⟩

end QuantumGroup.BraidedCopies

end

/-
The braided copies of a reflection matrix.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Braiding
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Mathlib.Algebra.BigOperators.Fin

/-!
# The braided copies of a reflection matrix

For a reflection matrix `A` the product of the braided copies commutes with the braiding of every
two adjacent factors.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.BraidedCopies

variable {k : Type*} [CommRing k] (q : kˣ) (B : Type*) [Ring B] [Algebra k B] (N : ℕ)

/-- The braiding of the factors `p` and `p + 1`, as a unit. -/
def adjBraiding (m : ℕ) (p : ℕ) (h : p + 1 < m) : (Matrix (Fin m → Fin N) (Fin m → Fin N) B)ˣ :=
  ⟨braiding q ⟨p, by omega⟩ ⟨p + 1, h⟩,
    braiding q ⟨p, by omega⟩ ⟨p + 1, h⟩ - ((q : k) - ↑q⁻¹) • 1,
    braiding_mul_inv q (by simp [Fin.ext_iff]), braiding_inv_mul q (by simp [Fin.ext_iff])⟩

variable {B N} {m : ℕ}

/-- The next braided copy is the conjugate of the previous one. -/
theorem braidedCopy_succ (A : Matrix (Fin N) (Fin N) B) (p : ℕ) (h : p + 1 < m) :
    braidedCopy q A (p + 1) h =
      (adjBraiding q B N m p h).val * braidedCopy q A p (by omega) *
        (adjBraiding q B N m p h)⁻¹.val :=
  rfl

/-- Adjacent braidings satisfy the braid relation. -/
theorem adjBraiding_braid (p : ℕ) (h : p + 2 < m) :
    adjBraiding q B N m p (by omega) * adjBraiding q B N m (p + 1) h *
        adjBraiding q B N m p (by omega) =
      adjBraiding q B N m (p + 1) h * adjBraiding q B N m p (by omega) *
        adjBraiding q B N m (p + 1) h :=
  Units.ext (braiding_braid q (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]; omega))

/-- Distant braidings commute. -/
theorem adjBraiding_comm {p l : ℕ} (hp : p + 1 < m) (hl : l + 1 < m) (hpl : p + 1 < l) :
    Commute (adjBraiding q B N m p hp) (adjBraiding q B N m l hl) :=
  Units.ext (braiding_comm q (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega))

variable {q}

/-- A braiding commutes with every braided copy but the two that it exchanges. -/
theorem commute_adjBraiding_braidedCopy (A : Matrix (Fin N) (Fin N) B) (p : ℕ) (hp : p < m)
    (l : ℕ) (hl : l + 1 < m) (h1 : l ≠ p) (h2 : l + 1 ≠ p) :
    Commute (adjBraiding q B N m l hl).val (braidedCopy q A p hp) := by
  induction p using Nat.strong_induction_on generalizing l with
  | _ p ih =>
    obtain _ | p := p
    · exact braiding_onLeg_comm q (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]) A
    · rw [braidedCopy_succ]
      by_cases h : l + 1 = p
      · subst h
        rw [braidedCopy_succ]
        set a := adjBraiding q B N m l hl
        set b := adjBraiding q B N m (l + 1) hp
        set C := braidedCopy (m := m) q A l (by omega)
        have hb : Commute b.val C :=
          ih l (by omega) (by omega) (l + 1) hp (by omega) (by omega)
        have hbr : a * b * a = b * a * b := adjBraiding_braid q l hp
        have e1 : a.val * b.val * a.val = b.val * a.val * b.val := by
          rw [← Units.val_mul, ← Units.val_mul, hbr, Units.val_mul, Units.val_mul]
        have e2 : b.val * a⁻¹.val * b⁻¹.val = a⁻¹.val * b⁻¹.val * a.val := by
          have : b * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * a := by
            calc b * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * (b * a * b) * (a⁻¹ * b⁻¹) := by group
              _ = a⁻¹ * b⁻¹ * (a * b * a) * (a⁻¹ * b⁻¹) := by rw [hbr]
              _ = a⁻¹ * b⁻¹ * a := by group
          rw [← Units.val_mul, ← Units.val_mul, this, Units.val_mul, Units.val_mul]
        show a.val * (b.val * (a.val * C * a⁻¹.val) * b⁻¹.val) =
          b.val * (a.val * C * a⁻¹.val) * b⁻¹.val * a.val
        calc a.val * (b.val * (a.val * C * a⁻¹.val) * b⁻¹.val)
            = (a.val * b.val * a.val) * C * (a⁻¹.val * b⁻¹.val) := by simp only [mul_assoc]
          _ = b.val * a.val * (b.val * C) * (a⁻¹.val * b⁻¹.val) := by
            rw [e1]
            simp only [mul_assoc]
          _ = b.val * a.val * C * (b.val * a⁻¹.val * b⁻¹.val) := by
            rw [hb.eq]
            simp only [mul_assoc]
          _ = b.val * (a.val * C * a⁻¹.val) * b⁻¹.val * a.val := by
            rw [e2]
            simp only [mul_assoc]
      · have hC := ih p (by omega) (by omega) l hl (by omega) h
        have hc : Commute (adjBraiding q B N m l hl) (adjBraiding q B N m p hp) := by
          rcases Nat.lt_or_gt_of_ne (show l ≠ p by omega) with hlt | hgt
          · exact adjBraiding_comm q hl hp (by omega)
          · exact (adjBraiding_comm q hp hl (by omega)).symm
        exact (hc.units_val.mul_right hC).mul_right hc.inv_right.units_val

/-- The reflection equation read with the braiding on one factor. -/
theorem reflection_braiding {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) {i j : Fin m} (hij : i ≠ j) :
    braiding q i j * onLeg i A * braiding q i j * onLeg i A =
      onLeg i A * braiding q i j * onLeg i A * braiding q i j := by
  set R : Matrix (Fin N × Fin N) (Fin N × Fin N) B := QuiverFrobenius.rMat q N with hR
  set H := R.submatrix id Prod.swap with hH
  set A1 := QuiverFrobenius.legOne A N with hA1
  have hsw : Function.Bijective (Prod.swap : Fin N × Fin N → Fin N × Fin N) :=
    (Equiv.prodComm _ _).bijective
  have e1 : (QuiverFrobenius.legTwo N A).submatrix Prod.swap id = A1.submatrix id Prod.swap := by
    ext x y
    simp [A1, kroneckerMap_apply, Matrix.one_apply, Prod.swap]
  have e2 : (QuiverFrobenius.rMat21 q N : Matrix _ _ B).submatrix Prod.swap id = H := rfl
  have e3 : H.submatrix id Prod.swap = R := rfl
  have key : H * A1 * H * A1 = A1 * H * A1 * H := by
    have h := congrArg (fun Z => Z.submatrix Prod.swap id) hA
    have l : (QuiverFrobenius.rMat21 q N * A1 * R * QuiverFrobenius.legTwo N A).submatrix
        Prod.swap id = (H * A1 * H * A1).submatrix id Prod.swap := by
      rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id, e2,
        Matrix.submatrix_mul _ A1 id id Prod.swap Function.bijective_id, submatrix_id_id, ← e1,
        Matrix.mul_assoc (H * A1), Matrix.mul_assoc (H * A1)]
      congr 1
      rw [hH, ← Matrix.submatrix_mul _ _ id Prod.swap id hsw, submatrix_id_id]
    have r : (QuiverFrobenius.legTwo N A * QuiverFrobenius.rMat21 q N * A1 * R).submatrix
        Prod.swap id = (A1 * H * A1 * H).submatrix id Prod.swap := by
      rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id, e1,
        Matrix.submatrix_mul _ H id id Prod.swap Function.bijective_id, submatrix_id_id, e3]
      congr 2
      refine Matrix.ext fun x y => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => by simp [← e2]
    rw [l, r] at h
    refine Matrix.ext fun x y => ?_
    simpa using congrFun (congrFun h x) y.swap
  have hb : (braiding q i j : Matrix _ _ B) = onLegPair i j H := rfl
  have ha : onLeg i A = onLegPair i j A1 := by
    rw [← onLegPair_first hij A]
    congr 1
    ext x y
    simp [A1, kroneckerMap_apply, Matrix.one_apply]
  rw [hb, ha]
  simp only [onLegPair_mul hij, key]

/-- The reflection equation of every braided copy. -/
theorem reflection_braidedCopy {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (p : ℕ) (hp : p + 1 < m) :
    (adjBraiding q B N m p hp).val * braidedCopy (m := m) q A p (by omega) *
        (adjBraiding q B N m p hp).val * braidedCopy (m := m) q A p (by omega) =
      braidedCopy (m := m) q A p (by omega) * (adjBraiding q B N m p hp).val *
        braidedCopy (m := m) q A p (by omega) * adjBraiding q B N m p hp := by
  induction p with
  | zero =>
    exact reflection_braiding hA (i := ⟨0, by omega⟩) (j := ⟨1, hp⟩) (by simp [Fin.ext_iff])
  | succ p ih =>
    set a := adjBraiding q B N m p (by omega)
    set b := adjBraiding q B N m (p + 1) hp
    set C := braidedCopy (m := m) q A p (by omega)
    set C' := braidedCopy (m := m) q A (p + 1) (by omega)
    have hb : Commute b.val C :=
      commute_adjBraiding_braidedCopy A p (by omega) (p + 1) hp (by omega) (by omega)
    have s1 : SemiconjBy (a * b).val
        a.val b := by
      have hbr : a * b * a = b * a * b := adjBraiding_braid q p hp
      show _ * _ = _ * _
      rw [← Units.val_mul, hbr, ← Units.val_mul, ← mul_assoc]
    have s2 : SemiconjBy (a * b).val
        C C' := by
      show _ * _ = _ * _
      rw [show C' = a.val * C * a⁻¹.val from rfl, Units.val_mul,
        mul_assoc a.val, hb.eq]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    have l := ((s1.mul_right s2).mul_right s1).mul_right s2
    have r := ((s2.mul_right s1).mul_right s2).mul_right s1
    refine (a * b).isUnit.mul_left_injective ?_
    show _ * _ = _ * _
    rw [← l.eq, ← r.eq, ih (by omega)]

/-- A braiding commutes with the product of the two copies that it exchanges. -/
theorem commute_adjBraiding_pair {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (p : ℕ) (hp : p + 1 < m) :
    Commute (adjBraiding q B N m p hp).val
      (braidedCopy (m := m) q A p (by omega) * braidedCopy (m := m) q A (p + 1) hp) := by
  set a := adjBraiding q B N m p hp
  set C := braidedCopy (m := m) q A p (by omega)
  have e : a.val * C * a.val * C = C * a.val * C * a.val := reflection_braidedCopy hA p hp
  show a.val * (C * (a.val * C * a⁻¹.val)) = C * (a.val * C * a⁻¹.val) * a.val
  calc a.val * (C * (a.val * C * a⁻¹.val)) = (a.val * C * a.val * C) * a⁻¹.val := by
        simp only [mul_assoc]
    _ = C * (a.val * C * a⁻¹.val) * a.val := by
        rw [e]
        simp only [mul_assoc, Units.mul_inv, Units.inv_mul, mul_one]

variable (q)

/-- The product of the first `m` braided copies. -/
def partialProduct (A : Matrix (Fin N) (Fin N) B) :
    (m : ℕ) → m ≤ N → Matrix (Fin N → Fin N) (Fin N → Fin N) B
  | 0, _ => 1
  | m + 1, h => partialProduct A m (by omega) * braidedCopy q A m (by omega)

variable {q}

/-- The partial product is the product of a list. -/
theorem partialProduct_eq (A : Matrix (Fin N) (Fin N) B) (m : ℕ) (hm : m ≤ N) :
    partialProduct q A m hm =
      (List.ofFn fun p : Fin m => braidedCopy q A (p : ℕ) (p.isLt.trans_le hm)).prod := by
  induction m with
  | zero => simp [partialProduct]
  | succ m ih =>
    rw [partialProduct, ih (by omega), List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    rfl

/-- The product of all copies is the last partial product. -/
theorem braidedProduct_eq (A : Matrix (Fin N) (Fin N) B) :
    braidedProduct q A = partialProduct q A N le_rfl := by
  rw [partialProduct_eq, braidedProduct, List.ofFn_eq_map]

/-- A braiding of two of the first `m` factors commutes with the product of `m` copies. -/
theorem commute_partialProduct {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (m : ℕ) (hm : m ≤ N) (l : ℕ) (hl : l + 1 < N)
    (h : l + 1 < m ∨ m ≤ l) :
    Commute (adjBraiding q B N N l hl).val (partialProduct q A m hm) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain _ | m := m
    · exact Commute.one_right _
    · rcases h with h | h
      · by_cases hlm : l + 1 = m
        · subst hlm
          rw [partialProduct, partialProduct, mul_assoc]
          exact (ih l (by omega) (by omega) (Or.inr le_rfl)).mul_right
            (commute_adjBraiding_pair hA l hl)
        · exact (ih m (by omega) (by omega) (Or.inl (by omega))).mul_right
            (commute_adjBraiding_braidedCopy A m (by omega) l hl (by omega) (by omega))
      · exact (ih m (by omega) (by omega) (Or.inr (by omega))).mul_right
          (commute_adjBraiding_braidedCopy A m (by omega) l hl (by omega) (by omega))

/-- Every braiding commutes with the product of all copies. -/
theorem commute_braidedProduct {A : Matrix (Fin N) (Fin N) B}
    (hA : QuiverFrobenius.IsReflection q A) (l : ℕ) (hl : l + 1 < N) :
    Commute (adjBraiding q B N N l hl).val (braidedProduct q A) := by
  rw [braidedProduct_eq]
  exact commute_partialProduct hA N le_rfl l hl (Or.inl hl)

/-- A braided copy of an invertible matrix is invertible. -/
theorem isUnit_braidedCopy {A : Matrix (Fin N) (Fin N) B} (hA : IsUnit A) (p : ℕ) (hp : p < m) :
    IsUnit (braidedCopy q A p hp) := by
  induction p with
  | zero =>
    obtain ⟨u, rfl⟩ := hA
    exact isUnit_iff_exists.2 ⟨onLeg ⟨0, hp⟩ (↑u⁻¹ : Matrix _ _ B),
      (onLeg_mul _ _ _).trans (by rw [Units.mul_inv, onLeg_one]),
      (onLeg_mul _ _ _).trans (by rw [Units.inv_mul, onLeg_one])⟩
  | succ p ih =>
    rw [braidedCopy_succ]
    exact (((adjBraiding q B N m p hp).isUnit).mul (ih (by omega))).mul
      ((adjBraiding q B N m p hp)⁻¹).isUnit

/-- The product of the copies of an invertible matrix is invertible. -/
theorem isUnit_braidedProduct {A : Matrix (Fin N) (Fin N) B} (hA : IsUnit A) :
    IsUnit (braidedProduct q A) := by
  rw [braidedProduct_eq]
  suffices ∀ m (hm : m ≤ N), IsUnit (partialProduct q A m hm) from this N le_rfl
  intro m
  induction m with
  | zero => exact fun _ => isUnit_one
  | succ m ih => exact fun hm => (ih _).mul (isUnit_braidedCopy hA m (by omega))

end QuantumGroup.BraidedCopies

end

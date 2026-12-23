/-
The product of the quantum determinants of the two matrices of a loop.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Units
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Localising a loop at `det_q A * det_q D`

For a loop pair `(A, D)` the determinant of `D` moves past the entries of `A` up to a scalar
matrix, so both matrices are invertible as soon as the product of their determinants is.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.BraidedCopies

open QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N m : ℕ}

/-- The relation between `D` and `A` read with the braiding. -/
theorem loop_braiding {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D) {i j : Fin m}
    (hij : i ≠ j) :
    braiding q i j * onLeg i D * braiding q i j * onLeg i A =
      onLeg i A * braiding q i j * onLeg i D *
        (braiding q i j - ((q : k) - ↑q⁻¹) • 1) := by
  set R : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat q N with hR
  set H := R.submatrix id Prod.swap with hH
  set H' := (rMat21 q⁻¹ N : Matrix _ _ B).submatrix id Prod.swap with hH'
  set A1 := legOne A N with hA1
  set D1 := legOne D N with hD1
  have hsw : Function.Bijective (Prod.swap : Fin N × Fin N → Fin N × Fin N) :=
    (Equiv.prodComm _ _).bijective
  have e1 : (legTwo N A).submatrix Prod.swap id = A1.submatrix id Prod.swap := by
    ext x y
    simp [A1, kroneckerMap_apply, Matrix.one_apply, Prod.swap]
  have e2 : (rMat21 q N : Matrix _ _ B).submatrix Prod.swap id = H := rfl
  have hHH : H * H' = 1 := by
    refine Matrix.ext fun x y => ?_
    rw [← rMat_mul_inv (B := B) q N, Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => by
      simp [H, H', hR]
  have key : H * D1 * H * A1 = A1 * H * D1 * H' := by
    have h' := congrArg (fun Z => Z.submatrix Prod.swap id) h.da
    have l : (rMat21 q N * D1 * R * legTwo N A).submatrix
        Prod.swap id = (H * D1 * H * A1).submatrix id Prod.swap := by
      rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id, e2,
        Matrix.submatrix_mul _ A1 id id Prod.swap Function.bijective_id, submatrix_id_id, ← e1,
        Matrix.mul_assoc (H * D1), Matrix.mul_assoc (H * D1)]
      congr 1
      rw [hH, ← Matrix.submatrix_mul _ _ id Prod.swap id hsw, submatrix_id_id]
    have r : (legTwo N A * rMat21 q N * D1 * rMat21 q⁻¹ N).submatrix
        Prod.swap id = (A1 * H * D1 * H').submatrix id Prod.swap := by
      rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id,
        Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, submatrix_id_id, e1,
        Matrix.submatrix_mul _ H' id id Prod.swap Function.bijective_id, submatrix_id_id]
      rw [show H'.submatrix id Prod.swap = rMat21 q⁻¹ N from rfl]
      congr 2
      refine Matrix.ext fun x y => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => by simp [← e2]
    rw [hD1, hR] at l
    rw [hD1] at r
    simp only [legOne] at l r h' ⊢
    rw [l, r] at h'
    refine Matrix.ext fun x y => ?_
    simpa [hA1, hD1, legOne] using congrFun (congrFun h' x) y.swap
  have hb : (braiding q i j : Matrix (Fin m → Fin N) (Fin m → Fin N) B) = onLegPair i j H := rfl
  have h1 : onLegPair i j (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) B) = 1 := by
    rw [← onLeg_one (B := B) i, ← onLegPair_first hij]
    congr 1
    ext x y
    simp [Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  have hb' : (braiding q i j - ((q : k) - ↑q⁻¹) • 1 : Matrix (Fin m → Fin N) (Fin m → Fin N) B) =
      onLegPair i j H' :=
    left_inv_eq_right_inv (braiding_inv_mul q hij) (by rw [hb, onLegPair_mul hij, hHH, h1])
  have leg : ∀ M : Matrix (Fin N) (Fin N) B, onLeg i M = onLegPair i j (legOne M N) := fun M => by
    rw [← onLegPair_first hij M]
    congr 1
    ext x y
    simp [kroneckerMap_apply, Matrix.one_apply]
  rw [hb', hb, leg A, leg D]
  simp only [onLegPair_mul hij]
  rw [key]

variable (q B N)

/-- The adjacent braiding at a place, the identity beyond the last place. -/
def legBraiding (m p : ℕ) : (Matrix (Fin m → Fin N) (Fin m → Fin N) B)ˣ :=
  if h : p + 1 < m then adjBraiding q B N m p h else 1

/-- The matrices with scalar entries. -/
def scalarOperators (m : ℕ) : Subring (Matrix (Fin m → Fin N) (Fin m → Fin N) B) :=
  (algebraMap k B).mapMatrix.range

variable {q B N}

/-- The braided copy at a place, the identity beyond the last place. -/
def legCopy (q : kˣ) (D : Matrix (Fin N) (Fin N) B) (m p : ℕ) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) B :=
  if h : p < m then braidedCopy q D p h else 1

/-- The braidings and their inverses have scalar entries. -/
theorem legBraiding_mem (p : ℕ) :
    (legBraiding q B N m p).val ∈ scalarOperators (k := k) B N m ∧
      (legBraiding q B N m p)⁻¹.val ∈ scalarOperators (k := k) B N m := by
  unfold legBraiding
  split_ifs with h
  · have hb : (braiding q ⟨p, by omega⟩ ⟨p + 1, h⟩ : Matrix (Fin m → Fin N) (Fin m → Fin N) B) ∈
        scalarOperators (k := k) B N m := by
      refine ⟨braiding q ⟨p, by omega⟩ ⟨p + 1, h⟩, Matrix.ext fun r s => ?_⟩
      simp [braiding, onLegPair, apply_ite (algebraMap k B)]
    have hc : ((((q : k) - ↑q⁻¹) • 1 : Matrix (Fin m → Fin N) (Fin m → Fin N) B)) ∈
        scalarOperators (k := k) B N m := by
      refine ⟨((q : k) - ↑q⁻¹) • 1, Matrix.ext fun r s => ?_⟩
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, Algebra.smul_def, map_mul]
      simp [Matrix.one_apply, apply_ite (algebraMap k B)]
    exact ⟨hb, sub_mem hb hc⟩
  · exact ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩

/-- A scalar matrix has central entries. -/
theorem scalarOperators_commute {K : Matrix (Fin m → Fin N) (Fin m → Fin N) B}
    (hK : K ∈ scalarOperators (k := k) B N m) (x y : Fin m → Fin N) (b : B) :
    Commute (K x y) b := by
  obtain ⟨K₀, rfl⟩ := hK
  simpa using Algebra.commute_algebraMap_left (K₀ x y) b

/-- The next copy is a conjugate. -/
theorem legCopy_succ (D : Matrix (Fin N) (Fin N) B) {p : ℕ} (hp : p + 1 < m) :
    (legBraiding q B N m p).val * legCopy q D m p =
      legCopy q D m (p + 1) * (legBraiding q B N m p).val := by
  rw [legBraiding, dif_pos hp, legCopy, dif_pos (by omega), legCopy, dif_pos hp, braidedCopy_succ,
    Matrix.mul_assoc _ (adjBraiding q B N m p hp)⁻¹.val, Units.inv_mul, Matrix.mul_one]

/-- A braiding commutes with the copies away from it. -/
theorem commute_legBraiding_legCopy (D : Matrix (Fin N) (Fin N) B) {l p : ℕ} (h1 : l ≠ p)
    (h2 : l + 1 ≠ p) : Commute (legBraiding q B N m l).val (legCopy q D m p) := by
  unfold legBraiding legCopy
  split_ifs with hl hp
  · exact commute_adjBraiding_braidedCopy D p hp l hl h1 h2
  all_goals first | exact Commute.one_left _ | exact Commute.one_right _

/-- Distant braidings commute. -/
theorem commute_legBraiding {l p : ℕ} (h : l + 1 < p) :
    Commute (legBraiding q B N m l) (legBraiding q B N m p) := by
  unfold legBraiding
  split_ifs with hl hp
  · exact adjBraiding_comm q hl hp h
  all_goals first | exact Commute.one_left _ | exact Commute.one_right _

variable (q B N)

/-- The scalar by which `A` on the first place and the copy at the place `p + 1` fail to
commute. -/
def loopCrossing (m : ℕ) : ℕ → Matrix (Fin m → Fin N) (Fin m → Fin N) B
  | 0 => (legBraiding q B N m 0).val * (legBraiding q B N m 0).val
  | p + 1 => (legBraiding q B N m (p + 1)).val * loopCrossing m p *
      (legBraiding q B N m (p + 1))⁻¹.val

/-- The product of the first `n` crossings. -/
def crossingProduct (m : ℕ) : ℕ → Matrix (Fin m → Fin N) (Fin m → Fin N) B
  | 0 => 1
  | n + 1 => crossingProduct m n * loopCrossing q B N m n

/-- The product of the first `n` braidings. -/
def shiftUnit (m : ℕ) : ℕ → (Matrix (Fin m → Fin N) (Fin m → Fin N) B)ˣ
  | 0 => 1
  | n + 1 => shiftUnit m n * legBraiding q B N m n

variable {q B N}

/-- The product of the copies at the places `1, …, n`. -/
def shiftedProduct (q : kˣ) (D : Matrix (Fin N) (Fin N) B) (m : ℕ) :
    ℕ → Matrix (Fin m → Fin N) (Fin m → Fin N) B
  | 0 => 1
  | n + 1 => shiftedProduct q D m n * legCopy q D m (n + 1)

/-- The product of the copies at the places `0, …, n - 1`. -/
def initialProduct (q : kˣ) (D : Matrix (Fin N) (Fin N) B) (m : ℕ) :
    ℕ → Matrix (Fin m → Fin N) (Fin m → Fin N) B
  | 0 => 1
  | n + 1 => initialProduct q D m n * legCopy q D m n

/-- A crossing commutes with the later copies. -/
theorem commute_loopCrossing (D : Matrix (Fin N) (Fin N) B) {n p : ℕ} (h : n + 1 < p) :
    Commute (loopCrossing q B N m n) (legCopy q D m p) := by
  induction n with
  | zero =>
    exact (commute_legBraiding_legCopy D (by omega) (by omega)).mul_left
      (commute_legBraiding_legCopy D (by omega) (by omega))
  | succ n ih =>
    exact ((commute_legBraiding_legCopy D (by omega) (by omega)).mul_left (ih (by omega))).mul_left
      (commute_legBraiding_legCopy D (by omega) (by omega)).units_inv_left

/-- `A` on the first place moves past a copy of `D` up to the crossing. -/
theorem loop_legCopy {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D) (p : ℕ)
    (hp : p + 1 < m) :
    onLeg ⟨0, by omega⟩ A * legCopy q D m (p + 1) =
      legCopy q D m (p + 1) * loopCrossing q B N m p * onLeg ⟨0, by omega⟩ A := by
  induction p with
  | zero =>
    set a := legBraiding q B N m 0 with ha
    set X := onLeg (⟨0, by omega⟩ : Fin m) A
    set Y := onLeg (⟨0, by omega⟩ : Fin m) D
    have e : a.val * Y * a.val * X = X * a.val * Y * a⁻¹.val := by
      rw [ha, legBraiding, dif_pos hp]
      exact loop_braiding h (i := ⟨0, by omega⟩) (j := ⟨1, hp⟩) (by simp [Fin.ext_iff])
    have hC : legCopy q D m 1 = a.val * Y * a⁻¹.val := by
      rw [ha, legBraiding, dif_pos hp, legCopy, dif_pos hp]
      exact braidedCopy_succ q D 0 hp
    rw [hC, show loopCrossing q B N m 0 = a.val * a.val from rfl]
    calc X * (a.val * Y * a⁻¹.val) = a.val * Y * a.val * X := by
          rw [e]; simp only [mul_assoc]
      _ = a.val * Y * a⁻¹.val * (a.val * a.val) * X := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
  | succ p ih =>
    set b := legBraiding q B N m (p + 1)
    set X := onLeg (⟨0, by omega⟩ : Fin m) A
    set C := legCopy q D m (p + 1)
    have hX : Commute b.val X := by
      have := commute_legBraiding_legCopy (q := q) A (m := m) (l := p + 1) (p := 0) (by omega)
        (by omega)
      rwa [legCopy, dif_pos (by omega), show braidedCopy q A 0 _ = X from rfl] at this
    have hC : legCopy q D m (p + 2) = b.val * C * b⁻¹.val := by
      rw [legCopy_succ D hp, Units.mul_inv_cancel_right]
    rw [hC, show loopCrossing q B N m (p + 1) = b.val * loopCrossing q B N m p * b⁻¹.val from rfl]
    calc X * (b.val * C * b⁻¹.val) = b.val * (X * C) * b⁻¹.val := by
          rw [← mul_assoc X, ← mul_assoc X, ← hX.eq]
          simp only [mul_assoc]
      _ = b.val * C * loopCrossing q B N m p * (X * b⁻¹.val) := by
          rw [ih (by omega)]
          simp only [mul_assoc]
          rfl
      _ = b.val * C * b⁻¹.val * (b.val * loopCrossing q B N m p * b⁻¹.val) * X := by
          rw [← hX.units_inv_left.eq]
          simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- `A` on the first place moves past a product of copies of `D` up to a scalar matrix. -/
theorem loop_shiftedProduct {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D) (n : ℕ)
    (hn : n < m) :
    onLeg ⟨0, by omega⟩ A * shiftedProduct q D m n =
      shiftedProduct q D m n * crossingProduct q B N m n * onLeg ⟨0, by omega⟩ A := by
  induction n with
  | zero => simp [shiftedProduct, crossingProduct]
  | succ n ih =>
    have hc : Commute (crossingProduct q B N m n) (legCopy q D m (n + 1)) := by
      suffices ∀ i ≤ n, Commute (crossingProduct q B N m i) (legCopy q D m (n + 1)) from
        this n le_rfl
      intro i hi
      induction i with
      | zero => exact Commute.one_left _
      | succ i ihi => exact (ihi (by omega)).mul_left (commute_loopCrossing D (by omega))
    have ih' := ih (by omega)
    simp only [shiftedProduct, crossingProduct]
    calc onLeg ⟨0, by omega⟩ A * (shiftedProduct q D m n * legCopy q D m (n + 1))
        = shiftedProduct q D m n * crossingProduct q B N m n *
            (onLeg ⟨0, by omega⟩ A * legCopy q D m (n + 1)) := by
          rw [← mul_assoc, ih']
          simp only [mul_assoc]
      _ = shiftedProduct q D m n * (crossingProduct q B N m n * legCopy q D m (n + 1)) *
            loopCrossing q B N m n * onLeg ⟨0, by omega⟩ A := by
          rw [loop_legCopy h n hn]
          simp only [mul_assoc]
      _ = _ := by
          rw [hc.eq]
          simp only [mul_assoc]

/-- The shift carries a braiding to the next one. -/
theorem shiftUnit_mul_legBraiding (n p : ℕ) (hp : p + 2 ≤ n) (hn : n < m) :
    shiftUnit q B N m n * legBraiding q B N m p =
      legBraiding q B N m (p + 1) * shiftUnit q B N m n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : p + 1 = n
    · subst e
      have hc : Commute (shiftUnit q B N m p) (legBraiding q B N m (p + 1)) := by
        suffices ∀ i ≤ p, Commute (shiftUnit q B N m i) (legBraiding q B N m (p + 1)) from
          this p le_rfl
        intro i hi
        induction i with
        | zero => exact Commute.one_left _
        | succ i ihi => exact (ihi (by omega)).mul_left (commute_legBraiding (by omega))
      have hbr : legBraiding q B N m p * legBraiding q B N m (p + 1) * legBraiding q B N m p =
          legBraiding q B N m (p + 1) * legBraiding q B N m p * legBraiding q B N m (p + 1) := by
        simp only [legBraiding, dif_pos (show p + 1 < m by omega),
          dif_pos (show p + 1 + 1 < m by omega)]
        exact adjBraiding_braid q p (by omega)
      simp only [shiftUnit]
      rw [mul_assoc, mul_assoc (shiftUnit q B N m p), ← mul_assoc (legBraiding q B N m p), hbr,
        ← mul_assoc, ← mul_assoc, hc.eq]
      simp only [mul_assoc]
    · simp only [shiftUnit]
      rw [mul_assoc, ← (commute_legBraiding (show p + 1 < n by omega)).eq, ← mul_assoc,
        ih (by omega) (by omega), mul_assoc]

/-- The shift carries a copy to the next one. -/
theorem shiftUnit_mul_legCopy (D : Matrix (Fin N) (Fin N) B) (n p : ℕ) (hp : p < n) (hn : n < m) :
    (shiftUnit q B N m n).val * legCopy q D m p =
      legCopy q D m (p + 1) * (shiftUnit q B N m n).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [shiftUnit, Units.val_mul]
    by_cases e : p = n
    · subst e
      have hc : Commute (shiftUnit q B N m p).val (legCopy q D m (p + 1)) := by
        suffices ∀ i ≤ p, Commute (shiftUnit q B N m i).val (legCopy q D m (p + 1)) from
          this p le_rfl
        intro i hi
        induction i with
        | zero => exact Commute.one_left _
        | succ i ihi =>
          simp only [shiftUnit, Units.val_mul]
          exact (ihi (by omega)).mul_left (commute_legBraiding_legCopy D (by omega) (by omega))
      rw [mul_assoc, legCopy_succ D (by omega), ← mul_assoc, hc.eq, mul_assoc]
    · rw [mul_assoc, (commute_legBraiding_legCopy (q := q) D (m := m) (l := n) (p := p)
        (by omega) (by omega)).eq, ← mul_assoc, ih (by omega) (by omega), mul_assoc]

/-- The shifted product is the conjugate of the initial one. -/
theorem shiftedProduct_mul_shiftUnit (D : Matrix (Fin N) (Fin N) B) (T n : ℕ) (hn : n ≤ T)
    (hT : T < m) :
    shiftedProduct q D m n * (shiftUnit q B N m T).val =
      (shiftUnit q B N m T).val * initialProduct q D m n := by
  induction n with
  | zero => simp [shiftedProduct, initialProduct]
  | succ n ih =>
    simp only [shiftedProduct, initialProduct]
    rw [mul_assoc, ← shiftUnit_mul_legCopy D T n (by omega) hT, ← mul_assoc, ih (by omega),
      mul_assoc]

/-- An operator on the first `N` of `N + 1` places. -/
def padLast (M : Matrix (Fin m → Fin N) (Fin m → Fin N) B) :
    Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) B :=
  Matrix.of fun x y => if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0

/-- Padding is multiplicative. -/
theorem padLast_mul (M M' : Matrix (Fin m → Fin N) (Fin m → Fin N) B) :
    padLast M * padLast M' = padLast (M * M') := by
  refine Matrix.ext fun x y => ?_
  simp only [padLast, Matrix.mul_apply, Matrix.of_apply]
  rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin N).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (x (Fin.last m))]
  · simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc, if_true]
    split_ifs <;> simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [Fin.snocEquiv, Ne.symm hb]
  · simp

/-- Padding fixes the identity. -/
theorem padLast_one : padLast (1 : Matrix (Fin m → Fin N) (Fin m → Fin N) B) = 1 := by
  refine Matrix.ext fun x y => ?_
  by_cases h : x = y
  · subst h
    simp [padLast]
  · simp only [padLast, Matrix.of_apply, Matrix.one_apply, h, if_false]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (by rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, h1, h2]) h

/-- Padding carries the braidings to braidings. -/
theorem padLast_braiding (i j : Fin m) :
    padLast (braiding q i j : Matrix (Fin m → Fin N) (Fin m → Fin N) B) =
      braiding q i.castSucc j.castSucc := by
  refine Matrix.ext fun x y => ?_
  simp only [padLast, braiding, onLegPair, Matrix.of_apply]
  refine (ite_and ..).symm.trans ?_
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ l
    induction l using Fin.lastCases with
    | last => exact fun _ _ => h1
    | cast l => exact fun a b => h2 l (by simpa using a) (by simpa using b)
  · exact fun h => ⟨h _ i.castSucc_ne_last.symm j.castSucc_ne_last.symm,
      fun l a b => h _ (by simpa using a) (by simpa using b)⟩

/-- Padding carries a matrix on one place to that matrix there. -/
theorem padLast_onLeg (i : Fin m) (A : Matrix (Fin N) (Fin N) B) :
    padLast (onLeg i A) = onLeg i.castSucc A := by
  refine Matrix.ext fun x y => ?_
  simp only [padLast, onLeg, Matrix.of_apply]
  refine (ite_and ..).symm.trans ?_
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ l
    induction l using Fin.lastCases with
    | last => exact fun _ => h1
    | cast l => exact fun a => h2 l (by simpa using a)
  · exact fun h => ⟨h _ i.castSucc_ne_last.symm, fun l a => h _ (by simpa using a)⟩

/-- Padding carries the copies to copies. -/
theorem padLast_braidedCopy (D : Matrix (Fin N) (Fin N) B) (p : ℕ) (hp : p < m) :
    padLast (braidedCopy q D p hp) = braidedCopy q D p (by omega) := by
  induction p with
  | zero => exact padLast_onLeg _ D
  | succ p ih =>
    simp only [braidedCopy]
    rw [← padLast_mul, ← padLast_mul, ih (by omega), padLast_braiding]
    congr 1
    have hs : padLast (((q : k) - ↑q⁻¹) • (1 : Matrix (Fin m → Fin N) (Fin m → Fin N) B)) =
        ((q : k) - ↑q⁻¹) • 1 := by
      rw [← padLast_one (B := B) (m := m)]
      exact Matrix.ext fun x y => by simp [padLast, apply_ite (((q : k) - ↑q⁻¹) • ·)]
    rw [← hs]
    refine Matrix.ext fun x y => ?_
    simp only [padLast, Matrix.of_apply, Matrix.sub_apply]
    rw [show (braiding q (⟨p, by omega⟩ : Fin (m + 1)) ⟨p + 1, by omega⟩ :
      Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) B) = padLast (braiding q ⟨p, by omega⟩
        ⟨p + 1, hp⟩) from (padLast_braiding (m := m) ⟨p, by omega⟩ ⟨p + 1, hp⟩).symm]
    simp only [padLast, Matrix.of_apply]
    split_ifs <;> simp

/-- The initial product on `N + 1` places is the padded product of the copies. -/
theorem initialProduct_eq (D : Matrix (Fin N) (Fin N) B) :
    initialProduct q D (N + 1) N = padLast (braidedProduct q D) := by
  rw [braidedProduct_eq]
  suffices ∀ n (hn : n ≤ N), initialProduct q D (N + 1) n = padLast (partialProduct q D n hn) from
    this N le_rfl
  intro n
  induction n with
  | zero => exact fun _ => padLast_one.symm
  | succ n ih =>
    intro hn
    rw [initialProduct, ih (by omega), partialProduct, ← padLast_mul, padLast_braidedCopy, legCopy,
      dif_pos (by omega)]

variable (q B N)

/-- The row, one for each index `a`, of `e_a` tensored with the sign tensor. -/
def loopRow : Matrix (Fin N) (Fin (N + 1) → Fin N) B :=
  Matrix.of fun a x => algebraMap k B (if x 0 = a then qSign q (Fin.tail x) else 0)

variable {q B N}

/-- A row against the shift, read on the first `N` places, is a multiple of the sign tensor. -/
theorem loopRow_mul_shiftUnit (a b : Fin N) (y : Fin N → Fin N) :
    (loopRow q B N * (shiftUnit q B N (N + 1) N).val) a (Fin.snoc y b) =
      qSign q y • (loopRow q B N * (shiftUnit q B N (N + 1) N).val) a (Fin.snoc id b) := by
  refine IsAlternating.eq_qSign_smul
    (v := fun y => (loopRow q B N * (shiftUnit q B N (N + 1) N).val) a (Fin.snoc y b)) ?_ y
  intro p hp
  set P : Fin (N + 1) := (posAt p hp).castSucc
  set P' : Fin (N + 1) := (posSucc p hp).castSucc
  set S : Fin (N + 1) := (posAt p hp).succ
  set S' : Fin (N + 1) := (posSucc p hp).succ
  have hne : P ≠ P' := by simp [P, P', Fin.ext_iff]
  have hne' : S ≠ S' := by simp [S, S', Fin.ext_iff]
  let u : Matrix (Fin N) (Fin (N + 1) → Fin N) B := Matrix.of fun a x =>
    algebraMap k B (if x 0 = a ∧ x S < x S' then -(↑q⁻¹ : k) * qSign q (Fin.tail x) else 0)
  have hu : loopRow q B N = u * braiding q S S' - (q : k) • u := by
    refine Matrix.ext fun a x => ?_
    rw [Matrix.sub_apply, mul_braiding_apply q hne']
    have h0 : Equiv.swap S S' 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    have ht : Fin.tail (x ∘ Equiv.swap S S') =
        Fin.tail x ∘ Equiv.swap (posAt p hp) (posSucc p hp) :=
      funext fun l => by
        simp only [Fin.tail, Function.comp_apply, S, S']
        rcases eq_or_ne l (posAt p hp) with rfl | h1
        · simp
        rcases eq_or_ne l (posSucc p hp) with rfl | h2
        · simp
        · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne h1)
            ((Fin.succ_injective _).ne h2), Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp only [u, loopRow, Matrix.of_apply, Matrix.smul_apply, Algebra.smul_def, ← map_mul,
      ← map_add, ← map_sub, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      h0, ht]
    congr 1
    by_cases ha : x 0 = a
    · rcases lt_trichotomy (x S) (x S') with hc | hc | hc
      · simp [ha, hc, hc.ne, hc.not_gt]
      · simp [ha, hc, qSign_eq_zero q (Fin.tail x) p hp hc]
      · simp only [ha, true_and, if_true]
        rw [if_neg hc.ne', if_pos hc, if_pos hc, if_neg hc.not_gt,
          qSign_descent q (Fin.tail x) p hp hc]
        simp
    · simp [ha]
  set w := u * (shiftUnit q B N (N + 1) N).val
  have hsh : (shiftUnit q B N (N + 1) N).val * braiding q P P' =
      braiding q S S' * (shiftUnit q B N (N + 1) N).val := by
    have := congrArg Units.val (shiftUnit_mul_legBraiding (q := q) (B := B) (N := N) (m := N + 1)
      N p (by omega) (by omega))
    simp only [legBraiding, dif_pos (show p + 1 < N + 1 by omega),
      dif_pos (show p + 1 + 1 < N + 1 by omega), Units.val_mul] at this
    exact this
  have hv : loopRow q B N * (shiftUnit q B N (N + 1) N).val =
      w * braiding q P P' - (q : k) • w := by
    rw [hu, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hsh, ← Matrix.mul_assoc]
  intro x
  have hs : (Fin.snoc x b : Fin (N + 1) → Fin N) ∘ Equiv.swap P P' =
      Fin.snoc (x ∘ Equiv.swap (posAt p hp) (posSucc p hp)) b := funext fun l => by
    induction l using Fin.lastCases with
    | last =>
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
        (Fin.castSucc_ne_last _).symm]
      simp
    | cast l =>
      rcases eq_or_ne l (posAt p hp) with rfl | h1
      · rw [Function.comp_apply, Equiv.swap_apply_left, Fin.snoc_castSucc, Fin.snoc_castSucc]
        simp
      rcases eq_or_ne l (posSucc p hp) with rfl | h2
      · rw [Function.comp_apply, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_castSucc]
        simp
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne h1)
          ((Fin.castSucc_injective _).ne h2), Fin.snoc_castSucc, Fin.snoc_castSucc,
          Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hss : (Fin.snoc (x ∘ Equiv.swap (posAt p hp) (posSucc p hp)) b : Fin (N + 1) → Fin N) ∘
      Equiv.swap P P' = Fin.snoc x b := by
    rw [← hs]
    funext l
    simp
  simp only [hv, Matrix.sub_apply, Matrix.smul_apply, mul_braiding_apply q hne, hs, hss]
  simp only [P, P', Fin.snoc_castSucc, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  refine ⟨fun he => ?_, fun hd => ?_⟩
  · rw [show x ∘ Equiv.swap (posAt p hp) (posSucc p hp) = x from funext fun l => by
      rcases eq_or_ne l (posAt p hp) with rfl | h1
      · simp [he]
      rcases eq_or_ne l (posSucc p hp) with rfl | h2
      · simp [he]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]]
    rw [if_pos he, if_neg (lt_irrefl _ ∘ fun hlt => he ▸ hlt)]
    simp
  · rw [if_neg hd.ne', if_pos hd, if_neg hd.ne, if_neg hd.not_gt]
    have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
    match_scalars <;> first | (ring; done) | linear_combination hq | linear_combination -hq

/-- The rows are eigenvectors of the shifted product of the copies. -/
theorem loopRow_mul_shiftedProduct {D : Matrix (Fin N) (Fin N) B} (hD : IsReflection q D)
    (a : Fin N) (x : Fin (N + 1) → Fin N) :
    (loopRow q B N * shiftedProduct q D (N + 1) N) a x =
      reflectionQDet q D * loopRow q B N a x := by
  set T := shiftUnit q B N (N + 1) N
  set F := loopRow q B N * T.val with hF
  have hFY : ∀ z, (F * padLast (braidedProduct q D)) a z = reflectionQDet q D * F a z := by
    intro z
    obtain ⟨⟨b, y⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (N + 1) => Fin N).surjective z
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    rw [Matrix.mul_apply, ← (Fin.snocEquiv fun _ : Fin (N + 1) => Fin N).sum_comp,
      Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [Fin.snocEquiv, Equiv.coe_fn_mk, padLast, Matrix.of_apply, Fin.snoc_last,
        Fin.init_snoc, if_true]
      have hrow := signRow_mul_braidedProduct (B := B) hD y
      rw [Matrix.mul_apply] at hrow
      have hc : Commute (F a (Fin.snoc id b)) (reflectionQDet q D) := by
        rw [hF, Matrix.mul_apply]
        refine Commute.sum_left _ _ _ fun i _ => ?_
        have hT : T.val ∈ scalarOperators (k := k) B N (N + 1) := by
          suffices ∀ i, (shiftUnit q B N (N + 1) i).val ∈ scalarOperators (k := k) B N (N + 1) from
            this N
          intro i
          induction i with
          | zero => exact one_mem _
          | succ i ihi =>
            simp only [shiftUnit, Units.val_mul]
            exact mul_mem ihi (legBraiding_mem i).1
        exact (Algebra.commute_algebraMap_left _ _).mul_left (scalarOperators_commute hT _ _ _)
      calc ∑ y', F a (Fin.snoc y' b) * braidedProduct q D y' y
          = F a (Fin.snoc id b) * ∑ y', signRow q B N () y' * braidedProduct q D y' y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [show F a (Fin.snoc y' b) = _ from loopRow_mul_shiftUnit a b y', smul_mul_assoc]
            simp only [signRow, Matrix.of_apply, Algebra.smul_def]
            rw [Algebra.commutes, mul_assoc, Algebra.commutes]
        _ = _ := by
            rw [hrow, mul_smul_comm, hc.eq, ← mul_smul_comm,
              show F a (Fin.snoc y b) = _ from loopRow_mul_shiftUnit a b y]
    · intro b' _ hb
      exact Finset.sum_eq_zero fun y' _ => by simp [Fin.snocEquiv, padLast, hb]
    · simp
  have e : loopRow q B N * shiftedProduct q D (N + 1) N =
      F * padLast (braidedProduct q D) * T⁻¹.val := by
    rw [← initialProduct_eq, hF, Matrix.mul_assoc (loopRow q B N),
      ← shiftedProduct_mul_shiftUnit D N N le_rfl (by omega)]
    simp only [Matrix.mul_assoc, T, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_apply]
  simp only [hFY, mul_assoc]
  rw [← Finset.mul_sum, ← Matrix.mul_apply, hF, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- An entry of `A` moves past the quantum determinant of `D` up to a scalar matrix. -/
theorem exists_mul_reflectionQDet_eq {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D) :
    ∃ Λ : Matrix (Fin N) (Fin N) B,
      ∀ a b, A a b * reflectionQDet q D = reflectionQDet q D * (Λ * A) a b := by
  set E := loopRow q B N
  set K := crossingProduct q B N (N + 1) N
  refine ⟨Matrix.of fun a c => (E * K) a (Fin.cons c id), fun a b => ?_⟩
  have col : ∀ u : Matrix (Fin N) (Fin (N + 1) → Fin N) B,
      (u * onLeg (⟨0, by omega⟩ : Fin (N + 1)) A) a (Fin.cons b id) =
        ∑ c, u a (Fin.cons c id) * A c b := fun u => by
    rw [Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective (fun c => (Fin.cons c id : Fin (N + 1) → Fin N))
      (fun c c' e => by simpa using congrFun e 0) _ _ (fun z hz => ?_) fun c => ?_
    · simp only [onLeg, Matrix.of_apply]
      rw [if_neg, mul_zero]
      intro H
      refine hz ⟨z 0, funext fun l => ?_⟩
      induction l using Fin.cases with
      | zero => simp
      | succ l => simpa using (H l.succ (by simp [Fin.ext_iff])).symm
    · simp only [onLeg, Matrix.of_apply]
      rw [if_pos fun l hl => ?_]
      · simp
      · induction l using Fin.cases with
        | zero => simp at hl
        | succ l => simp
  have lhs : (E * (onLeg (⟨0, by omega⟩ : Fin (N + 1)) A * shiftedProduct q D (N + 1) N)) a
      (Fin.cons b id) = A a b * reflectionQDet q D := by
    have h1 : E * onLeg (⟨0, by omega⟩ : Fin (N + 1)) A = A * E := by
      refine Matrix.ext fun r y => ?_
      rw [Matrix.mul_apply]
      trans A r (y 0) * algebraMap k B (qSign q (Fin.tail y))
      · rw [Finset.sum_eq_single (Fin.cons r (Fin.tail y) : Fin (N + 1) → Fin N)]
        · simp only [E, loopRow, onLeg, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons, if_true]
          rw [if_pos fun l hl => ?_]
          · rw [Algebra.commutes]
            rfl
          · induction l using Fin.cases with
            | zero => simp at hl
            | succ l => simp [Fin.tail]
        · intro z _ hz
          simp only [E, loopRow, onLeg, Matrix.of_apply]
          by_cases hr : z 0 = r
          · rw [if_neg (c := ∀ l, _) fun H => hz (funext fun l => ?_), mul_zero]
            induction l using Fin.cases with
            | zero => simp [hr]
            | succ l => simpa [Fin.tail] using H l.succ (by simp [Fin.ext_iff])
          · simp [hr]
        · simp
      · rw [Matrix.mul_apply, Finset.sum_eq_single (y 0)]
        · simp [E, loopRow]
        · intro c _ hc
          simp [E, loopRow, Ne.symm hc]
        · simp
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [E, loopRow_mul_shiftedProduct ((IsLoopPair.dd h : IsReflection q D))]
    rw [Finset.sum_eq_single b]
    · simp [loopRow, qSign_id]
    · intro c _ hc
      simp [loopRow, Ne.symm hc]
    · simp
  rw [← lhs, loop_shiftedProduct (m := N + 1) h N (by omega),
    Matrix.mul_assoc (shiftedProduct q D (N + 1) N), ← Matrix.mul_assoc E,
    show E * shiftedProduct q D (N + 1) N = reflectionQDet q D • E from
      Matrix.ext fun r y => loopRow_mul_shiftedProduct h.dd r y,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc, col]
  rfl

/-- If `det_q A * det_q D` is a unit, both matrices of a loop are invertible. -/
theorem isUnit_loopPair_of_isUnit_mul {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D)
    (hu : IsUnit (reflectionQDet q A * reflectionQDet q D)) : IsUnit A ∧ IsUnit D := by
  obtain ⟨u, hu⟩ := hu
  have hA : IsUnit A := by
    obtain ⟨⟨M, hM⟩, ⟨M', hM'⟩⟩ := exists_mul_eq_reflectionQDet h.aa
    obtain ⟨Λ, hΛ⟩ := exists_mul_reflectionQDet_eq h
    have hs : ∀ (X : Matrix (Fin N) (Fin N) B) (c : B), X * Matrix.diagonal (fun _ => c) =
        X.map (· * c) := fun X c => Matrix.ext fun i j => by simp
    have hr : A * (M' * Matrix.diagonal fun _ => reflectionQDet q D * ↑u⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, hM', Matrix.diagonal_mul_diagonal]
      simp [← mul_assoc, ← hu]
    have hl : (Matrix.diagonal (fun _ => (↑u⁻¹ : B)) * M *
        Matrix.diagonal (fun _ => reflectionQDet q D) * Λ) * A = 1 := by
      have e : A * Matrix.diagonal (fun _ => reflectionQDet q D) =
          Matrix.diagonal (fun _ => reflectionQDet q D) * (Λ * A) :=
        Matrix.ext fun a b => by simp [hΛ]
      rw [Matrix.mul_assoc, Matrix.mul_assoc (_ * M), ← e, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Matrix.diagonal _), hM, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp [← hu]
    exact isUnit_iff_exists.2 ⟨_, hr, by rwa [← left_inv_eq_right_inv hl hr]⟩
  refine ⟨hA, isUnit_of_isUnit_reflectionQDet h.dd ?_⟩
  obtain ⟨v, hv⟩ := isUnit_reflectionQDet_of_isUnit h.aa hA
  exact ⟨v⁻¹ * u, by rw [Units.val_mul, hu, ← hv, Units.inv_mul_cancel_left]⟩

/-- Both matrices of a loop are invertible exactly when `det_q A * det_q D` is. -/
theorem isUnit_loopPair_iff {A D : Matrix (Fin N) (Fin N) B} (h : IsLoopPair q A D) :
    IsUnit (reflectionQDet q A * reflectionQDet q D) ↔ IsUnit A ∧ IsUnit D :=
  ⟨isUnit_loopPair_of_isUnit_mul h, fun hu =>
    (isUnit_reflectionQDet_of_isUnit h.aa hu.1).mul (isUnit_reflectionQDet_of_isUnit h.dd hu.2)⟩

end QuantumGroup.BraidedCopies

end

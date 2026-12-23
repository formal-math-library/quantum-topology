/-
Graded matrices on the sides of a square with a matching of corners.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Graded matrices

Fix finitely many corners on four sides, the handle involution `τ` taking a side to the opposite
one and an involution `π` changing sides.  A labelling orders the corners of each side in steps;
a graded matrix preserves the sides, is triangular for the labelling and acts in the same way on
two steps matched by `π`.

## Main definitions

* `BorderedFloer.CurveClassification.HandleTriangular`, `AreConjugate`: the matrices of morphisms
  on corners and conjugacy by them.
* `BorderedFloer.CurveClassification.IsLabelling`, `IsGraded`: labellings and graded matrices.
* `BorderedFloer.CurveClassification.IsFlexible`: all graded changes of a basis give conjugate
  matrices.
-/

namespace BorderedFloer.CurveClassification

variable {I : Type*}

/-- Four sides, with a handle involution and a matching of corners on different sides. -/
structure Frame (I : Type*) where
  /-- The side of a corner. -/
  side : I → Fin 4
  /-- The opposite corner through the handle. -/
  handle : Equiv.Perm I
  /-- The matched corner inside the square. -/
  partner : Equiv.Perm I
  /-- The handle is an involution. -/
  handle_handle : ∀ i, handle (handle i) = i
  /-- The handle leads two sides further. -/
  side_handle : ∀ i, side (handle i) = side i + 2
  /-- The matching is an involution. -/
  partner_partner : ∀ i, partner (partner i) = i
  /-- The matching changes sides. -/
  side_partner : ∀ i, side (partner i) ≠ side i

variable (F : Frame I)

/-- Triangular for the sides, with equal blocks on opposite sides. -/
structure HandleTriangular (P : Matrix I I (ZMod 2)) : Prop where
  /-- No entries from a higher side to a lower one. -/
  blockTriangular : P.BlockTriangular F.side
  /-- The diagonal blocks of opposite sides agree. -/
  handle_apply : ∀ i j, F.side i = F.side j → P (F.handle i) (F.handle j) = P i j

/-- The matrix preserves the sides. -/
def IsSideDiagonal (A : Matrix I I (ZMod 2)) : Prop :=
  ∀ i j, F.side i ≠ F.side j → A i j = 0

/-- A labelling: equal labels mean equal sides and equal labels of the partners. -/
structure IsLabelling (κ : I → ℕ) : Prop where
  /-- Equally labelled corners lie on one side. -/
  side_eq : ∀ i j, κ i = κ j → F.side i = F.side j
  /-- Their partners are equally labelled. -/
  partner_eq : ∀ i j, κ i = κ j → κ (F.partner i) = κ (F.partner j)

/-- A graded matrix for a labelling. -/
structure IsGraded (κ : I → ℕ) (U : Matrix I I (ZMod 2)) : Prop where
  /-- It preserves the sides. -/
  sideDiagonal : IsSideDiagonal F U
  /-- It is triangular for the labelling. -/
  blockTriangular : U.BlockTriangular κ
  /-- Its blocks on matched steps agree. -/
  partner_apply : ∀ i j, κ i = κ j → U (F.partner i) (F.partner j) = U i j

/-- The partners of two corners are equally labelled exactly when the corners are. -/
theorem IsLabelling.partner_eq_iff {κ : I → ℕ} (h : IsLabelling F κ) (i j : I) :
    κ (F.partner i) = κ (F.partner j) ↔ κ i = κ j :=
  ⟨fun e => by simpa [F.partner_partner] using h.partner_eq _ _ e, h.partner_eq i j⟩

/-- A matrix preserves the sides if and only if it is triangular for both orders on them. -/
theorem isSideDiagonal_iff {A : Matrix I I (ZMod 2)} : IsSideDiagonal F A ↔
    A.BlockTriangular F.side ∧ A.BlockTriangular (OrderDual.toDual ∘ F.side) := by
  refine ⟨fun h => ⟨fun i j hij => h i j hij.ne', fun i j hij => h i j ?_⟩, fun h i j hij => ?_⟩
  · exact (OrderDual.toDual_lt_toDual.1 hij).ne
  · rcases lt_or_gt_of_ne hij with h' | h'
    · exact h.2 (OrderDual.toDual_lt_toDual.2 h')
    · exact h.1 h'

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A product on a diagonal block uses only that block. -/
theorem mul_apply_of_eq {α : Type*} [LinearOrder α] {b : I → α} {A C : Matrix I I (ZMod 2)}
    (hA : A.BlockTriangular b) (hC : C.BlockTriangular b) {i j : I} (h : b i = b j) :
    (A * C) i j = ∑ l ∈ Finset.univ.filter (fun l => b l = b i), A i l * C l j := by
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rfl
  · rcases lt_or_gt_of_ne hl with h' | h'
    · rw [hA h', zero_mul]
    · rw [hC (h ▸ h'), mul_zero]

/-- The inverse of a block triangular unit is block triangular. -/
theorem blockTriangular_unit_inv {α : Type*} [LinearOrder α] {b : I → α}
    {U : (Matrix I I (ZMod 2))ˣ} (h : U.val.BlockTriangular b) :
    (↑(U⁻¹) : Matrix I I (ZMod 2)).BlockTriangular b := by
  have : Invertible U.val := U.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

/-- A block triangular matrix with identity diagonal blocks is a unit. -/
theorem isUnit_of_diag_eq_one {α : Type*} [LinearOrder α] {b : I → α} {A : Matrix I I (ZMod 2)}
    (h : A.BlockTriangular b)
    (hd : ∀ i j, b i = b j → A i j = (1 : Matrix I I (ZMod 2)) i j) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, h.det]
  have : ∀ a ∈ Finset.univ.image b, (A.toSquareBlock b a).det = 1 := fun a _ => by
    have : A.toSquareBlock b a = 1 := by
      ext i j
      rw [Matrix.toSquareBlock_def, Matrix.of_apply, hd _ _ (i.2.trans j.2.symm)]
      simp [Matrix.one_apply, Subtype.ext_iff]
    rw [this, Matrix.det_one]
  rw [Finset.prod_eq_one this]
  exact isUnit_one

omit [DecidableEq I] in
/-- Matrices preserving the sides are closed under products. -/
theorem IsSideDiagonal.mul {A C : Matrix I I (ZMod 2)} (hA : IsSideDiagonal F A)
    (hC : IsSideDiagonal F C) : IsSideDiagonal F (A * C) := by
  rw [isSideDiagonal_iff] at *
  exact ⟨hA.1.mul hC.1, hA.2.mul hC.2⟩

/-- The inverse of a unit preserving the sides preserves them. -/
theorem IsSideDiagonal.inv {U : (Matrix I I (ZMod 2))ˣ} (h : IsSideDiagonal F U.val) :
    IsSideDiagonal F (↑(U⁻¹) : Matrix I I (ZMod 2)) := by
  rw [isSideDiagonal_iff] at *
  exact ⟨blockTriangular_unit_inv h.1, blockTriangular_unit_inv h.2⟩

omit [Fintype I] in
/-- The identity is handle triangular. -/
theorem HandleTriangular.one : HandleTriangular F 1 :=
  ⟨Matrix.blockTriangular_one, fun i j _ => by simp [Matrix.one_apply]⟩

omit [DecidableEq I] in
/-- Handle triangular matrices are closed under products. -/
theorem HandleTriangular.mul {P Q : Matrix I I (ZMod 2)} (hP : HandleTriangular F P)
    (hQ : HandleTriangular F Q) : HandleTriangular F (P * Q) := by
  refine ⟨hP.blockTriangular.mul hQ.blockTriangular, fun i j h => ?_⟩
  have hb : F.side (F.handle i) = F.side (F.handle j) := by rw [F.side_handle, F.side_handle, h]
  rw [mul_apply_of_eq hP.blockTriangular hQ.blockTriangular h,
    mul_apply_of_eq hP.blockTriangular hQ.blockTriangular hb]
  refine Finset.sum_equiv F.handle ?_ ?_ |>.symm
  · intro l
    simp [F.side_handle]
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [hP.handle_apply i l hl.symm, hQ.handle_apply l j (hl.trans h)]

/-- The inverse of a handle triangular unit is handle triangular. -/
theorem HandleTriangular.inv {P : (Matrix I I (ZMod 2))ˣ} (h : HandleTriangular F P.val) :
    HandleTriangular F (↑(P⁻¹) : Matrix I I (ZMod 2)) := by
  have hinv := blockTriangular_unit_inv h.blockTriangular
  refine ⟨hinv, ?_⟩
  let D : Matrix I I (ZMod 2) → Matrix I I (ZMod 2) := fun A =>
    Matrix.of fun i j => if F.side i = F.side j then A i j else 0
  have hD : ∀ A C : Matrix I I (ZMod 2), A.BlockTriangular F.side → C.BlockTriangular F.side →
      D A * D C = D (A * C) := fun A C hA hC => by
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.of_apply]
    split_ifs with hij
    · rw [← Matrix.mul_apply, mul_apply_of_eq hA hC hij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : F.side l = F.side i
      · simp [hl, hij]
      · have hl' : ¬F.side l = F.side j := fun e => hl (e.trans hij.symm)
        simp [hl', hl]
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : F.side i = F.side l
      · rw [if_neg (fun e : F.side l = F.side j => hij (hl.trans e)), mul_zero]
      · rw [if_neg hl, zero_mul]
  have h1 : D P.val * D ↑(P⁻¹) = 1 := by
    rw [hD _ _ h.blockTriangular hinv, Units.mul_inv]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  have hsym : (D P.val).submatrix F.handle F.handle = D P.val := by
    ext i j
    simp only [D, Matrix.submatrix_apply, Matrix.of_apply, F.side_handle, add_left_inj]
    split_ifs with hij
    · exact h.handle_apply i j hij
    · rfl
  have h2 : D P.val * (D ↑(P⁻¹)).submatrix F.handle F.handle = 1 := by
    conv_lhs => rw [← hsym]
    rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  have h3 := left_inv_eq_right_inv (mul_eq_one_comm.1 h1) h2
  intro i j hij
  have h4 := congrFun (congrFun h3 i) j
  simp only [D, Matrix.submatrix_apply, Matrix.of_apply, F.side_handle, add_left_inj, if_pos hij]
    at h4
  exact h4.symm

/-- Two matrices are conjugate by a handle triangular unit. -/
def AreConjugate (X Y : Matrix I I (ZMod 2)) : Prop :=
  ∃ P : (Matrix I I (ZMod 2))ˣ, HandleTriangular F P.val ∧
    Y = (↑(P⁻¹) : Matrix I I (ZMod 2)) * X * P.val

/-- Conjugacy by handle triangular units is transitive. -/
theorem AreConjugate.trans {X Y Z : Matrix I I (ZMod 2)} (h : AreConjugate F X Y)
    (h' : AreConjugate F Y Z) : AreConjugate F X Z := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨Q, hQ, rfl⟩ := h'
  exact ⟨P * Q, hP.mul F hQ, by simp [mul_inv_rev, Matrix.mul_assoc]⟩

/-- The matrix of the matching: one entry for each matched pair, from the lower side upwards. -/
def matchingMatrix : Matrix I I (ZMod 2) :=
  fun i j => if j = F.partner i ∧ F.side i < F.side j then 1 else 0

/-- The map of row vectors that has the matrix of the matching in the basis given by the rows of
`B`, as a matrix in the standard basis. -/
def matchingMap (B : (Matrix I I (ZMod 2))ˣ) : Matrix I I (ZMod 2) :=
  (↑(B⁻¹) : Matrix I I (ZMod 2)) * matchingMatrix F * B.val

/-- In the basis given by the rows of `B` the matrix of `matchingMap` is that of the matching. -/
theorem mul_matchingMap_mul_inv (B : (Matrix I I (ZMod 2))ˣ) :
    B.val * matchingMap F B * (↑(B⁻¹) : Matrix I I (ZMod 2)) = matchingMatrix F := by
  simp [matchingMap, Matrix.mul_assoc]

/-- All graded changes of the basis `B` give matrices conjugate to `d`. -/
def IsFlexible (d : Matrix I I (ZMod 2)) (κ : I → ℕ) (B : (Matrix I I (ZMod 2))ˣ) : Prop :=
  IsLabelling F κ ∧ IsSideDiagonal F B.val ∧
    ∀ U : (Matrix I I (ZMod 2))ˣ, IsGraded F κ U.val → AreConjugate F d (matchingMap F (U * B))

omit [Fintype I] in
/-- The identity is graded. -/
theorem IsGraded.one (κ : I → ℕ) : IsGraded F κ 1 :=
  ⟨fun i j h => Matrix.one_apply_ne fun e => h (congrArg F.side e), Matrix.blockTriangular_one,
    fun i j _ => by simp [Matrix.one_apply]⟩

omit [DecidableEq I] in
/-- Graded matrices are closed under products. -/
theorem IsGraded.mul {κ : I → ℕ} (hκ : IsLabelling F κ) {A C : Matrix I I (ZMod 2)}
    (hA : IsGraded F κ A) (hC : IsGraded F κ C) : IsGraded F κ (A * C) := by
  refine ⟨hA.sideDiagonal.mul F hC.sideDiagonal, hA.blockTriangular.mul hC.blockTriangular,
    fun i j h => ?_⟩
  rw [mul_apply_of_eq hA.blockTriangular hC.blockTriangular h,
    mul_apply_of_eq hA.blockTriangular hC.blockTriangular (hκ.partner_eq i j h)]
  refine Finset.sum_equiv F.partner ?_ ?_ |>.symm
  · intro l
    simp [hκ.partner_eq_iff F]
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [hA.partner_apply i l hl.symm, hC.partner_apply l j (hl.trans h)]

/-- A graded change keeps a flexible basis flexible. -/
theorem IsFlexible.mul {d : Matrix I I (ZMod 2)} {κ : I → ℕ} {B U : (Matrix I I (ZMod 2))ˣ}
    (h : IsFlexible F d κ B) (hU : IsGraded F κ U.val) : IsFlexible F d κ (U * B) := by
  refine ⟨h.1, hU.sideDiagonal.mul F h.2.1, fun V hV => ?_⟩
  rw [← mul_assoc]
  exact h.2.2 (V * U) (hV.mul F h.1 hU)

/-- A flexible basis gives a conjugate matrix. -/
theorem IsFlexible.areConjugate {d : Matrix I I (ZMod 2)} {κ : I → ℕ}
    {B : (Matrix I I (ZMod 2))ˣ} (h : IsFlexible F d κ B) : AreConjugate F d (matchingMap F B) := by
  simpa using h.2.2 1 (IsGraded.one F κ)

end BorderedFloer.CurveClassification

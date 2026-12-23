/-
Type D structures over the torus algebra as matrices on the four sides of the cut-open torus.
-/
import Canon.BorderedFloer.TypeD
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Corners of a type D structure

A generator in the idempotent `i` has a corner on each of the two sides of the cut-open torus whose
number has the parity of `i`.  Since the torus algebra consists of `4 × 4` matrices, a compatible
matrix over it is the same as a matrix on corners which is block triangular for the sides and whose
diagonal blocks agree on opposite sides.

## Main definitions

* `BorderedFloer.CurveClassification.Corner`: a generator with one of its two sides.
* `BorderedFloer.CurveClassification.cornerMatrix`: the matrix on corners of a matrix over the
  torus algebra.
* `BorderedFloer.CurveClassification.ofCornerMatrix`: the inverse construction.

## Main statements

* `BorderedFloer.CurveClassification.isHomotopyEquivalent_of_cornerMatrix`: structures whose
  matrices on corners are conjugate by such a matrix are homotopy equivalent.
-/

namespace BorderedFloer.CurveClassification

open TorusAlgebra

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  [Fintype G''] [DecidableEq G'']

/-- The idempotent of a side: its number modulo two. -/
def sideIdem (k : Fin 4) : ZMod 2 :=
  (k.val : ZMod 2)

theorem sideIdem_add_two (k : Fin 4) : sideIdem (k + 2) = sideIdem k := by
  revert k; decide

/-- A corner: a generator together with a side on which it lies. -/
abbrev Corner (N : TypeD G) : Type _ :=
  {p : G × Fin 4 // N.idem p.1 = sideIdem p.2}

/-- The side of a corner. -/
def Corner.side {N : TypeD G} (p : Corner N) : Fin 4 :=
  p.1.2

/-- The corner of the same generator on the opposite side. -/
def Corner.opp {N : TypeD G} (p : Corner N) : Corner N :=
  ⟨(p.1.1, p.1.2 + 2), by rw [sideIdem_add_two]; exact p.2⟩

/-- Passing to the opposite corner twice gives the corner back. -/
theorem Corner.opp_opp {N : TypeD G} (p : Corner N) : p.opp.opp = p := by
  obtain ⟨⟨x, k⟩, h⟩ := p
  refine Subtype.ext (Prod.ext rfl ?_)
  show k + 2 + 2 = k
  clear h
  revert k; decide

/-- The opposite corner lies two sides further. -/
theorem Corner.side_opp {N : TypeD G} (p : Corner N) : p.opp.side = p.side + 2 := rfl

variable (N : TypeD G) (N' : TypeD G') (N'' : TypeD G'')

/-- The matrix on corners of a matrix over the torus algebra: the entries of the `4 × 4` matrices. -/
def cornerMatrix (f : Matrix G G' torusSubalgebra) : Matrix (Corner N) (Corner N') (ZMod 2) :=
  fun p q => (f p.1.1 q.1.1).1 p.1.2 q.1.2

omit [DecidableEq G] [DecidableEq G'] [DecidableEq G''] in
/-- An entry of a product of elements of the torus algebra. -/
theorem coe_mul_apply (a b : torusSubalgebra) (k l : Fin 4) :
    (a * b).1 k l = ∑ m, a.1 k m * b.1 m l :=
  Matrix.mul_apply

/-- An entry of `ι i` on the diagonal. -/
theorem coe_ι_apply (i : ZMod 2) (k l : Fin 4) :
    (ι i).1 k l = if k = l ∧ sideIdem k = i then 1 else 0 := by
  show (ι i).1 k l = _
  fin_cases i <;> fin_cases k <;> fin_cases l <;> rfl

/-- Multiplying by idempotents on both sides keeps the entries of matching parities. -/
theorem coe_ι_mul_mul_ι_apply (i j : ZMod 2) (a : torusSubalgebra) (k l : Fin 4) :
    (ι i * a * ι j).1 k l = if sideIdem k = i ∧ sideIdem l = j then a.1 k l else 0 := by
  simp only [coe_mul_apply, coe_ι_apply, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : sideIdem k = i <;> by_cases h' : sideIdem l = j <;> simp [h, h']

variable {N N' N''}

/-- A compatible matrix has no entries outside the corners. -/
theorem coe_apply_eq_zero_of_isCompatible {f : Matrix G G' torusSubalgebra}
    (hf : N.IsCompatible N' f) {x : G} {y : G'} {k l : Fin 4}
    (h : ¬ (N.idem x = sideIdem k ∧ N'.idem y = sideIdem l)) : (f x y).1 k l = 0 := by
  rw [← hf x y, coe_ι_mul_mul_ι_apply, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

/-- Compatible matrices with the same matrix on corners are equal. -/
theorem eq_of_cornerMatrix_eq {f g : Matrix G G' torusSubalgebra} (hf : N.IsCompatible N' f)
    (hg : N.IsCompatible N' g) (h : cornerMatrix N N' f = cornerMatrix N N' g) : f = g := by
  refine Matrix.ext fun x y => Subtype.ext (Matrix.ext fun k l => ?_)
  by_cases hkl : N.idem x = sideIdem k ∧ N'.idem y = sideIdem l
  · exact congrFun (congrFun h ⟨(x, k), hkl.1⟩) ⟨(y, l), hkl.2⟩
  · rw [coe_apply_eq_zero_of_isCompatible hf hkl, coe_apply_eq_zero_of_isCompatible hg hkl]

/-- The matrix on corners of a product of compatible matrices is the product. -/
theorem cornerMatrix_mul {f : Matrix G G' torusSubalgebra} (hf : N.IsCompatible N' f)
    (g : Matrix G' G'' torusSubalgebra) :
    cornerMatrix N N'' (f * g) = cornerMatrix N N' f * cornerMatrix N' N'' g := by
  ext p q
  have hsum : (f * g) p.1.1 q.1.1 = ∑ y, f p.1.1 y * g y q.1.1 := Matrix.mul_apply
  simp only [cornerMatrix, hsum, Matrix.mul_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, coe_mul_apply]
  rw [← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Finset.sum_subtype (Finset.univ.filter fun r : G' × Fin 4 =>
    N'.idem r.1 = sideIdem r.2) (by simp)
    (fun r => (f p.1.1 r.1).1 p.1.2 r.2 * (g r.1 q.1.1).1 r.2 q.1.2))
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · rw [coe_apply_eq_zero_of_isCompatible hf (fun h => hr h.2), zero_mul]

/-- A sum of compatible matrices is compatible. -/
theorem isCompatible_add {f g : Matrix G G' torusSubalgebra} (hf : N.IsCompatible N' f)
    (hg : N.IsCompatible N' g) : N.IsCompatible N' (f + g) := fun x y => by
  rw [Matrix.add_apply, mul_add, add_mul, hf, hg]

/-- A product of compatible matrices is compatible. -/
theorem isCompatible_mul {f : Matrix G G' torusSubalgebra} {g : Matrix G' G'' torusSubalgebra}
    (hf : N.IsCompatible N' f) (hg : N'.IsCompatible N'' g) : N.IsCompatible N'' (f * g) :=
  fun x z => by
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Subtype.ext (Matrix.ext fun k l => ?_)
    rw [coe_ι_mul_mul_ι_apply]
    split_ifs with h
    · rfl
    · rw [coe_mul_apply]
      refine (Finset.sum_eq_zero fun m _ => ?_).symm
      by_cases hk : N.idem x = sideIdem k
      · rw [coe_apply_eq_zero_of_isCompatible hg (fun h' => h ⟨hk.symm, h'.2.symm⟩), mul_zero]
      · rw [coe_apply_eq_zero_of_isCompatible hf (fun h' => hk h'.1), zero_mul]

/-- The structure matrix is compatible with its idempotents. -/
theorem isCompatible_δ : N.IsCompatible N N.δ :=
  N.idem_mul_δ_mul_idem

/-- The identity matrix is compatible. -/
theorem isCompatible_idMatrix : N.IsCompatible N N.idMatrix := fun x y => by
  refine Subtype.ext (Matrix.ext fun k l => ?_)
  rw [coe_ι_mul_mul_ι_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [TypeD.idMatrix, Matrix.diagonal_apply_eq, coe_ι_apply]
    by_cases h1 : k = l ∧ sideIdem k = N.idem x
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1 ▸ h1.2⟩]
    · simp [if_neg h1]
  · simp [TypeD.idMatrix, Matrix.diagonal_apply_ne _ hxy]

/-- The identity morphism is the identity matrix on corners. -/
theorem cornerMatrix_idMatrix : cornerMatrix N N N.idMatrix = 1 := by
  ext ⟨⟨x, k⟩, hx⟩ ⟨⟨y, l⟩, hy⟩
  simp only [cornerMatrix, TypeD.idMatrix, Matrix.one_apply, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases hxy : x = y
  · subst hxy
    simp [coe_ι_apply, ← hx]
  · simp [hxy]

/-- The square of the structure matrix on corners vanishes. -/
theorem cornerMatrix_δ_mul_self : cornerMatrix N N N.δ * cornerMatrix N N N.δ = 0 := by
  rw [← cornerMatrix_mul isCompatible_δ, N.δ_mul_δ]
  rfl

/-- The matrix on corners is block triangular for the sides. -/
theorem blockTriangular_cornerMatrix (f : Matrix G G torusSubalgebra) :
    (cornerMatrix N N f).BlockTriangular Corner.side := fun p q h => (f p.1.1 q.1.1).2.1 _ _ h

/-- A matrix on corners vanishes from a higher side to a lower one and has equal blocks on
opposite sides. -/
structure IsAlgebraValued (P : Matrix (Corner N) (Corner N') (ZMod 2)) : Prop where
  /-- The entries below the diagonal blocks vanish. -/
  eq_zero_of_lt : ∀ p q, q.side < p.side → P p q = 0
  /-- The diagonal blocks of opposite sides agree. -/
  opp_apply : ∀ p q, p.side = q.side → P p.opp q.opp = P p q

open Classical in
/-- The entry of a matrix on corners, extended by zero to pairs of a generator and any side. -/
noncomputable def cornerEntry (P : Matrix (Corner N) (Corner N') (ZMod 2)) (x : G) (y : G')
    (k l : Fin 4) : ZMod 2 :=
  if h : N.idem x = sideIdem k ∧ N'.idem y = sideIdem l then P ⟨(x, k), h.1⟩ ⟨(y, l), h.2⟩ else 0

theorem cornerEntry_opp {P : Matrix (Corner N) (Corner N') (ZMod 2)} (hP : IsAlgebraValued P)
    (x : G) (y : G') (k : Fin 4) :
    cornerEntry P x y (k + 2) (k + 2) = cornerEntry P x y k k := by
  simp only [cornerEntry, sideIdem_add_two]
  split_ifs with h
  · exact hP.opp_apply ⟨(x, k), h.1⟩ ⟨(y, k), h.2⟩ rfl
  · rfl

open Classical in
/-- The matrix over the torus algebra of an algebra-valued matrix on corners. -/
noncomputable def ofCornerMatrix {P : Matrix (Corner N) (Corner N') (ZMod 2)}
    (hP : IsAlgebraValued P) : Matrix G G' torusSubalgebra :=
  fun x y => ⟨Matrix.of (cornerEntry P x y),
    fun k l hlk => by
      simp only [Matrix.of_apply, cornerEntry]
      split_ifs with h
      · exact hP.eq_zero_of_lt ⟨(x, k), h.1⟩ ⟨(y, l), h.2⟩ hlk
      · rfl,
    (cornerEntry_opp hP x y 0).symm, (cornerEntry_opp hP x y 1).symm⟩

/-- The constructed matrix is compatible. -/
theorem isCompatible_ofCornerMatrix {P : Matrix (Corner N) (Corner N') (ZMod 2)}
    (hP : IsAlgebraValued P) : N.IsCompatible N' (ofCornerMatrix hP) := fun x y => by
  refine Subtype.ext (Matrix.ext fun k l => ?_)
  rw [coe_ι_mul_mul_ι_apply]
  split_ifs with h
  · rfl
  · simp only [ofCornerMatrix, Matrix.of_apply, cornerEntry]
    rw [dif_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩]

/-- The constructed matrix has the given entries on corners. -/
theorem cornerMatrix_ofCornerMatrix {P : Matrix (Corner N) (Corner N') (ZMod 2)}
    (hP : IsAlgebraValued P) : cornerMatrix N N' (ofCornerMatrix hP) = P := by
  ext p q
  simp only [cornerMatrix, ofCornerMatrix, Matrix.of_apply, cornerEntry]
  rw [dif_pos ⟨p.2, q.2⟩]

/-- Structures whose matrices on corners are intertwined by mutually inverse algebra-valued
matrices are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_cornerMatrix {P : Matrix (Corner N) (Corner N') (ZMod 2)}
    {Q : Matrix (Corner N') (Corner N) (ZMod 2)} (hP : IsAlgebraValued P) (hQ : IsAlgebraValued Q)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (h : cornerMatrix N N N.δ * P = P * cornerMatrix N' N' N'.δ) :
    N.IsHomotopyEquivalent N' := by
  have hQd : cornerMatrix N' N' N'.δ * Q = Q * cornerMatrix N N N.δ := by
    calc cornerMatrix N' N' N'.δ * Q = Q * P * cornerMatrix N' N' N'.δ * Q := by
            rw [hQP, Matrix.one_mul]
      _ = Q * (cornerMatrix N N N.δ * P) * Q := by rw [h, Matrix.mul_assoc Q P]
      _ = Q * cornerMatrix N N N.δ * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * cornerMatrix N N N.δ := by rw [hPQ, Matrix.mul_one]
  have hf := isCompatible_ofCornerMatrix hP
  have hg := isCompatible_ofCornerMatrix hQ
  refine ⟨ofCornerMatrix hP, ofCornerMatrix hQ, 0, 0, hf, hg, fun x y => by simp,
    fun x y => by simp, ?_, ?_, ?_, ?_⟩
  · refine eq_of_cornerMatrix_eq (N := N) (N' := N')
      (isCompatible_add (isCompatible_mul isCompatible_δ hf) (isCompatible_mul hf isCompatible_δ))
      (fun x y => by simp) ?_
    have e : cornerMatrix N N' (N.δ * ofCornerMatrix hP + ofCornerMatrix hP * N'.δ) =
        cornerMatrix N N' (N.δ * ofCornerMatrix hP) +
          cornerMatrix N N' (ofCornerMatrix hP * N'.δ) := rfl
    rw [e, cornerMatrix_mul isCompatible_δ, cornerMatrix_mul hf, cornerMatrix_ofCornerMatrix, h]
    exact Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  · refine eq_of_cornerMatrix_eq (N := N') (N' := N)
      (isCompatible_add (isCompatible_mul isCompatible_δ hg) (isCompatible_mul hg isCompatible_δ))
      (fun x y => by simp) ?_
    have e : cornerMatrix N' N (N'.δ * ofCornerMatrix hQ + ofCornerMatrix hQ * N.δ) =
        cornerMatrix N' N (N'.δ * ofCornerMatrix hQ) +
          cornerMatrix N' N (ofCornerMatrix hQ * N.δ) := rfl
    rw [e, cornerMatrix_mul isCompatible_δ, cornerMatrix_mul hg, cornerMatrix_ofCornerMatrix, hQd]
    exact Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    refine eq_of_cornerMatrix_eq (isCompatible_mul hf hg) isCompatible_idMatrix ?_
    rw [cornerMatrix_mul hf, cornerMatrix_ofCornerMatrix, cornerMatrix_ofCornerMatrix, hPQ,
      cornerMatrix_idMatrix]
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    refine eq_of_cornerMatrix_eq (isCompatible_mul hg hf) isCompatible_idMatrix ?_
    rw [cornerMatrix_mul hg, cornerMatrix_ofCornerMatrix, cornerMatrix_ofCornerMatrix, hQP,
      cornerMatrix_idMatrix]

end BorderedFloer.CurveClassification

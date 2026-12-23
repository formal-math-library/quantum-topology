import Canon.DerivedGeometry.DG.TensorProduct

/-!
# The sign of the degree and the projections to the degrees

Elementary properties, in a commutative dg algebra, of the sign of the degree and of the
projections to the homogeneous parts.

* `CommDGAlgCat.degreeSign_d`: the sign anticommutes with the differential.
* `CommDGAlgCat.map_decompose`, `CommDGAlgCat.d_decompose`: the projections against maps and
  differentials.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k}

/-- The sign of the degree is an involution. -/
theorem degreeSign_degreeSign (a : A.obj.carrier) : degreeSign A (degreeSign A a) = a := by
  induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous i a =>
    rw [degreeSign_apply a.2, map_zsmul, degreeSign_apply a.2, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- The sign of the degree anticommutes with the differential. -/
theorem degreeSign_d (a : A.obj.carrier) :
    degreeSign A (A.obj.d a) = -A.obj.d (degreeSign A a) := by
  induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | @homogeneous i a =>
    rw [degreeSign_apply a.2, degreeSign_apply (A.obj.d_mem a.2), map_zsmul, Int.negOnePow_sub,
      Int.negOnePow_one, mul_neg_one, Units.val_neg, neg_smul]

/-- Maps of dg algebras commute with the sign of the degree. -/
theorem map_degreeSign (f : A ⟶ B) (a : A.obj.carrier) :
    f.hom.toAlgHom (degreeSign A a) = degreeSign B (f.hom.toAlgHom a) := by
  induction a using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous i a =>
    rw [degreeSign_apply a.2, degreeSign_apply (f.hom.map_mem a.2), map_zsmul]

/-- Maps of dg algebras commute with the projections to the degrees. -/
theorem map_decompose (f : A ⟶ B) (x : A.obj.carrier) (m : ℤ) :
    f.hom.toAlgHom (decompose A.obj.deg x m : A.obj.carrier) =
      decompose B.obj.deg (f.hom.toAlgHom x) m := by
  induction x using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add x y hx hy => simp [decompose_add, hx, hy]
  | @homogeneous i a =>
    obtain ⟨a, ha⟩ := a
    by_cases h : i = m
    · subst h
      rw [decompose_of_mem_same _ ha, decompose_of_mem_same _ (f.hom.map_mem ha)]
    · rw [decompose_of_mem_ne _ ha h, decompose_of_mem_ne _ (f.hom.map_mem ha) h, map_zero]

/-- The differential lowers the projections to the degrees by one. -/
theorem d_decompose (x : A.obj.carrier) (m : ℤ) :
    A.obj.d (decompose A.obj.deg x m : A.obj.carrier) =
      decompose A.obj.deg (A.obj.d x) (m - 1) := by
  induction x using DirectSum.Decomposition.inductionOn A.obj.deg with
  | zero => simp
  | add x y hx hy => simp [decompose_add, hx, hy]
  | @homogeneous i a =>
    obtain ⟨a, ha⟩ := a
    by_cases h : i = m
    · subst h
      rw [decompose_of_mem_same _ ha, decompose_of_mem_same _ (A.obj.d_mem ha)]
    · rw [decompose_of_mem_ne _ ha h, decompose_of_mem_ne _ (A.obj.d_mem ha) (by omega), map_zero]

end CommDGAlgCat

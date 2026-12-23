/-
Tests for external products of equivariant sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.ExternalProduct
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point

/-!
# Tests for external products

The external product of the free sheaves generated on opens `U`, `V` in weights `a`, `b` is the
free sheaf generated on `U × V` in weight `a + b`, so products of functions act factor by factor
and weights add.  With exactness in each variable this fixes the external product on presented
sheaves.  On two points the product of lines of weights `i` and `j` is a line of weight `i + j`,
and zero in every other weight.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.EquivariantExternalProductSanity

open CategoryTheory CategoryTheory.Linear Limits DirectSum TensorProduct Opposite LaurentCoaction LaurentPolynomial
  External

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The free module with one generator at an open and a weight. -/
abbrev freeModule (A₀ : X.Site) : X.Modules := RightModule.corep ℂ A₀

/-- The external product of free sheaves is free, weights adding. -/
theorem nonempty_externalProduct_freeModule_iso (U : P) (a : ℤ) (V : Q) (b : ℤ) :
    Nonempty (freeModule (⟨(U, V), a + b⟩ : (X.prod Y).Site) ≅
      ((externalProduct X Y).obj (freeModule ⟨U, a⟩)).obj (freeModule ⟨V, b⟩)) :=
  ⟨externalFreeIso ⟨U, a⟩ ⟨V, b⟩⟩

/-- On a point a free module is a line of pure weight. -/
theorem nontrivial_free_point_iff (i : ℤ) (A : point.Site) :
    Nontrivial ((freeModule (⟨PUnit.unit, i⟩ : point.Site)).obj.obj A) ↔ A.wt = i := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : (⟨PUnit.unit, i⟩ : point.Site) ⟶ A, y ≠ 0 := @exists_ne _ h 0
    exact hy (Subtype.ext (pointScalar_eq_zero (Ne.symm hne) y))
  · rintro rfl
    exact nontrivial_of_ne (𝟙 A : A ⟶ A) 0 fun e =>
      one_ne_zero (α := ℂ) (congrArg Subtype.val e)

/-- The weight spaces of a point. -/
theorem mem_piece_point_iff {e : ℤ} {r : ℂ} :
    r ∈ point.piece PUnit.unit e ↔
      Algebra.ofId ℂ ℂ[T;T⁻¹] r = LaurentPolynomial.C r * T e :=
  Iff.rfl

/-- The functions of a point have weight zero. -/
theorem mem_piece_point (r : ℂ) : (r : ℂ) ∈ point.piece PUnit.unit 0 := by
  refine mem_piece_point_iff.2 ?_
  simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]

/-- A function of the product of two points has weight zero. -/
theorem eq_zero_of_mem_piece_prod_point {d : ℤ} (hd : d ≠ 0)
    {r : (point.prod point).ring (PUnit.unit, PUnit.unit)}
    (hr : r ∈ (point.prod point).piece (PUnit.unit, PUnit.unit) d) : r = 0 := by
  have h0 : r ∈ (point.prod point).piece (PUnit.unit, PUnit.unit) 0 := by
    clear hr
    induction r using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b =>
      exact (mem_piece _).2 (prodCoaction_tmul (i := 0) (j := 0)
        (mem_piece_point a) (mem_piece_point b))
    | add s t hs ht => exact add_mem hs ht
  have h := congrArg (fun p => p.coeff d) (((mem_piece _).1 hr).symm.trans ((mem_piece _).1 h0))
  simpa [coeff_C_mul_T, hd, Ne.symm hd] using h

/-- The product of lines of weights `i` and `j` on two points lives in weight `i + j` alone. -/
theorem nontrivial_externalProduct_point_iff (i j : ℤ) (A : (point.prod point).Site) :
    Nontrivial ((((externalProduct point point).obj (freeModule ⟨PUnit.unit, i⟩)).obj
      (freeModule ⟨PUnit.unit, j⟩)).obj.obj A) ↔ A.wt = i + j := by
  obtain ⟨e⟩ := nonempty_externalProduct_freeModule_iso (X := point) (Y := point) PUnit.unit i
    PUnit.unit j
  refine ((((ObjectProperty.ι _ ⋙ (evaluation _ _).obj A).mapIso e).toLinearEquiv.toEquiv
    ).nontrivial_congr).symm.trans ?_
  obtain ⟨⟨u, v⟩, k⟩ := A
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : (⟨(PUnit.unit, PUnit.unit), i + j⟩ : (point.prod point).Site) ⟶
      ⟨(u, v), k⟩, y ≠ 0 := @exists_ne _ h 0
    exact hy (Subtype.ext (eq_zero_of_mem_piece_prod_point (sub_ne_zero.2 hne) y.2.1))
  · rintro rfl
    refine nontrivial_of_ne
      (𝟙 (⟨(u, v), i + j⟩ : (point.prod point).Site)) 0 fun e => ?_
    have h := congrArg (TensorProduct.lid ℂ ℂ) (congrArg Subtype.val e)
    exact one_ne_zero (α := ℂ) ((TensorProduct.lid_tmul (1 : ℂ) (1 : ℂ)).trans (mul_one 1)
      |>.symm.trans (h.trans (map_zero _)))

/-- The external product keeps exact sequences in its first variable. -/
theorem exact_externalProduct_left (N : Y.Modules) (S : ShortComplex X.Modules) (hS : S.Exact) :
    (S.map ((externalProduct X Y).flip.obj N)).Exact :=
  hS.map _

/-- The external product keeps exact sequences in its second variable. -/
theorem exact_externalProduct_right (M : X.Modules) (S : ShortComplex Y.Modules) (hS : S.Exact) :
    (S.map ((externalProduct X Y).obj M)).Exact :=
  hS.map _

end AlgebraicGeometry.GradedRingDiagram.EquivariantExternalProductSanity

end

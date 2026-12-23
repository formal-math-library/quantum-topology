/-
World sheets and cut sheets with other boundary labels.
-/
import Canon.DefectTQFT.FRS.Cut

/-!
# Other labels at the boundary insertions

The objects and fields of the boundary insertions of a world sheet may be changed, the modules
being kept.  A sheet cut along an interval becomes in this way the cut sheet with any other two
labels at its new insertions.

## Main definitions

* `DefectTQFT.FRS.WorldSheet.recolour X col G`: the sheet with other labels.
* `DefectTQFT.FRS.IntervalCut.recolour Y ψ ψ'`: the cut sheet with other new labels.
-/

open CategoryTheory

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The world sheet `X` with the objects `col` and the fields `G` at its boundary insertions. -/
def WorldSheet.recolour (X : WorldSheet k A) (col : X.Bdry → C)
    (G : ∀ b, boundaryFields k (X.bdrySource b) (X.bdryTarget b) (col b)) : WorldSheet k A :=
  { X with
    bdryColour := col
    bdryField := fun b => (G b).1
    bdryField_mem := fun b => (G b).2 }

/-- A boundary field read between equal modules. -/
def castBoundaryField {M M' N N' : Mod C A} {U U' : C} (hM : M = M') (hN : N = N') (hU : U = U')
    (f : boundaryFields k M N U) : boundaryFields k M' N' U' :=
  hM ▸ hN ▸ hU ▸ f

omit [BraidedCategory C] in
theorem mk_castBoundaryField {M M' N N' : Mod C A} {U U' : C} (hM : M = M') (hN : N = N')
    (hU : U = U') (f : boundaryFields k M N U) :
    Arrow.mk (castBoundaryField hM hN hU f).1 = Arrow.mk f.1 := by
  subst hM hN hU
  rfl

namespace IntervalCut

variable {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A} {U U' V V' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- The objects at the insertions, with `V` and `V'` at the new ones. -/
def newColour (V V' : C) : X.Bdry ⊕ Bool → C
  | .inl a => Y.sheet.bdryColour (Y.bdryEquiv (.inl a))
  | .inr true => V
  | .inr false => V'

/-- The fields at the insertions, with `χ` and `χ'` at the new ones. -/
def newField (χ : boundaryFields k M N V) (χ' : boundaryFields k N M V') :
    ∀ s, boundaryFields k (Y.sheet.bdrySource (Y.bdryEquiv s))
      (Y.sheet.bdryTarget (Y.bdryEquiv s)) (Y.newColour V V' s)
  | .inl a => ⟨Y.sheet.bdryField _, Y.sheet.bdryField_mem _⟩
  | .inr true => castBoundaryField Y.upper_field.2.1.symm Y.upper_field.2.2.1.symm rfl χ
  | .inr false => castBoundaryField Y.lower_field.2.1.symm Y.lower_field.2.2.1.symm rfl χ'

variable (χ : boundaryFields k M N V) (χ' : boundaryFields k N M V')

/-- The fields of the sheet with other new labels. -/
def sheetField (q : Y.sheet.Bdry) :
    boundaryFields k (Y.sheet.bdrySource q) (Y.sheet.bdryTarget q)
      (Y.newColour V V' (Y.bdryEquiv.symm q)) :=
  castBoundaryField (congrArg _ (Y.bdryEquiv.apply_symm_apply q))
    (congrArg _ (Y.bdryEquiv.apply_symm_apply q)) rfl (Y.newField χ χ' _)

theorem mk_sheetField (s : X.Bdry ⊕ Bool) :
    Arrow.mk (Y.sheetField χ χ' (Y.bdryEquiv s)).1 = Arrow.mk (Y.newField χ χ' s).1 := by
  refine (mk_castBoundaryField _ _ _ _).trans ?_
  rw [Y.bdryEquiv.symm_apply_apply]

/-- The cut sheet with other labels at its two new insertions. -/
def recolour : IntervalCut X f ε M N V V' χ χ' :=
  { collar := Y.collar
    sheet := Y.sheet.recolour (fun q => Y.newColour V V' (Y.bdryEquiv.symm q))
      (Y.sheetField χ χ')
    rest := Y.rest
    cap := Y.cap
    rest_smooth := Y.rest_smooth
    rest_injOn := Y.rest_injOn
    cap_smooth := Y.cap_smooth
    cap_positive := Y.cap_positive
    cap_injective := Y.cap_injective
    overlap := Y.overlap
    cover := Y.cover
    bulkEquiv := Y.bulkEquiv
    bdryEquiv := Y.bdryEquiv
    bulk_old := Y.bulk_old
    bdry_old := fun b => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Y.bdry_old b
      refine ⟨h1, h2, ?_, h4, h5, (Y.mk_sheetField χ χ' (.inl b)).trans h6⟩
      exact (congrArg (Y.newColour V V') (Y.bdryEquiv.symm_apply_apply _)).trans h3
    bdry_new := Y.bdry_new
    upper_field := by
      refine ⟨?_, Y.upper_field.2.1, Y.upper_field.2.2.1,
        (Y.mk_sheetField χ χ' (.inr true)).trans (mk_castBoundaryField _ _ _ χ)⟩
      exact congrArg (Y.newColour V V') (Y.bdryEquiv.symm_apply_apply _)
    lower_field := by
      refine ⟨?_, Y.lower_field.2.1, Y.lower_field.2.2.1,
        (Y.mk_sheetField χ χ' (.inr false)).trans (mk_castBoundaryField _ _ _ χ')⟩
      exact congrArg (Y.newColour V V') (Y.bdryEquiv.symm_apply_apply _)
    segment_old := Y.segment_old }

end IntervalCut

end DefectTQFT.FRS

end

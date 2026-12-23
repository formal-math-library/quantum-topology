import Canon.DerivedGeometry.DG.Algebra
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy

/-!
# Products of forms and elements of a module

For a semifree module `N` over `R` a form on a simplex and an element of `N` give an element of
`N ⊗ Ω(Δᵈ)`. The product is biadditive, satisfies the Leibniz rule and commutes with the
simplicial operators.

* `DerivedGeometry.formTimes N w`: the product with the form `w`.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (N : SemifreeModule R.obj)

variable (R) in
/-- A form as an element of `R ⊗ Ω(Δᵈ)`. -/
abbrev formScalar (d : SimplexCategoryᵒᵖ) (w : PolynomialForm k d.unop.len) :
    (levelAlg R d).carrier :=
  ((formsIncl R).app d).hom.toAlgHom w

/-- A form times an element of the complex. -/
def formTimes {d : SimplexCategoryᵒᵖ} (w : PolynomialForm k d.unop.len) :
    N.toDGModule.carrier →+
      (levelModule N d).carrier :=
  (DistribSMul.toAddMonoidHom (levelMod N d).toDGModule.carrier
    (formScalar R d w)).comp (toLevel N d)

theorem formTimes_apply {d : SimplexCategoryᵒᵖ} (w : PolynomialForm k d.unop.len)
    (x : N.toDGModule.carrier) :
    formTimes N w x = (show (levelModule N d).carrier from
      formScalar R d w • toLevel N d x) :=
  rfl

theorem formTimes_mem {d : SimplexCategoryᵒᵖ} {w : PolynomialForm k d.unop.len} {i j : ℤ}
    (hw : w ∈ PolynomialForm.deg k d.unop.len i)
    {x : N.toDGModule.carrier}
    (hx : x ∈ N.toDGModule.deg j) :
    formTimes N w x ∈ (levelModule N d).deg (i + j) :=
  (levelMod N d).toDGModule.smul_mem
    (((formsIncl R).app d).hom.map_mem hw) (toLevel_mem hx)

theorem d_formTimes {d : SimplexCategoryᵒᵖ} {w : PolynomialForm k d.unop.len} {i : ℤ}
    (hw : w ∈ PolynomialForm.deg k d.unop.len i)
    (x : N.toDGModule.carrier) :
    (levelModule N d).d (formTimes N w x) =
      formTimes N (PolynomialForm.d w) x +
        (i.negOnePow : ℤ) • formTimes N w (N.toDGModule.d x) := by
  refine ((levelMod N d).toDGModule.d_smul _
    (((formsIncl R).app d).hom.map_mem hw)).trans ?_
  rw [← toLevel_d]
  refine congrArg₂ (· + ·) (congrArg (· • toLevel N d x) ?_) rfl
  exact (((formsIncl R).app d).hom.map_d w).symm

theorem restrictModule_formTimes {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (w : PolynomialForm k d.unop.len) (x : N.toDGModule.carrier) :
    restrictModule N θ (formTimes N w x) =
      formTimes N (PolynomialForm.pullback θ.unop.toOrderHom w) x := by
  refine (N.baseChangeMap_smul (levelAlgMap R θ) _ _).trans ?_
  refine congrArg₂ (· • ·) ?_ (restrictLevel_toLevel θ x)
  exact (congrArg (fun f : (polynomialForms k).obj d ⟶ (tensorForms R).obj e =>
    f.hom.toAlgHom w) ((formsIncl R).naturality θ)).symm

/-- A form times a fixed element, as an additive map of the form. -/
def formTimesAt (d : SimplexCategoryᵒᵖ) (x : N.toDGModule.carrier) :
    PolynomialForm k d.unop.len →+ (levelModule N d).carrier :=
  AddMonoidHom.mk' (fun w => formTimes N w x) fun w w' => by
    show formScalar R d (w + w') • toLevel N d x =
      formScalar R d w • toLevel N d x +
        formScalar R d w' • toLevel N d x
    refine (congrArg (· • toLevel N d x) ?_).trans (add_smul _ _ _)
    exact map_add ((formsIncl R).app d).hom.toAlgHom w w'

theorem formTimes_sum {d : SimplexCategoryᵒᵖ} {ι : Type*} (s : Finset ι)
    (w : ι → PolynomialForm k d.unop.len) (x : N.toDGModule.carrier) :
    formTimes N (∑ i ∈ s, w i) x = ∑ i ∈ s, formTimes N (w i) x :=
  map_sum (formTimesAt N d x) w s

theorem formTimes_zsmul {d : SimplexCategoryᵒᵖ} (c : ℤ) (w : PolynomialForm k d.unop.len)
    (x : N.toDGModule.carrier) :
    formTimes N (c • w) x = c • formTimes N w x :=
  map_zsmul (formTimesAt N d x) c w

end DerivedGeometry

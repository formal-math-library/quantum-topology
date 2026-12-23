/-
The label of the unit of an adjunction with the evaluation of graded vector spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GradedVect
import Canon.FusionFieldTheory.Proofs.Boundary.UnitSimple
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductInvertible
import Canon.Lemmas.FusionFieldTheory.Separable.Product
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.ModuleCategoryInstances

/-!
# The selected label at graded vector spaces

In characteristic zero the unit of an adjunction between a boundary and the evaluation of
`Vec_G^ω` has a label whose endomorphisms are zero or invertible, and the identity of vector
spaces has a non-zero identity. These are the two conditions on labels for the detection of the
loop of one turn.

* `FusionFieldTheory.Boundary.exists_unit_label_vecG`: the label of the unit.
* `FusionFieldTheory.Boundary.id_id_regular_vect_ne_zero`: the identity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k]

/-- The identity of the regular bimodule category of vector spaces has a non-zero identity. -/
theorem id_id_regular_vect_ne_zero :
    𝟙 (𝟙 (regular (vect k))) ≠ (0 : 𝟙 (regular (vect k)) ⟶ 𝟙 (regular (vect k))) := fun h =>
  Simple.not_isZero (𝟙_ (FGModuleCat.{0} k)) ((IsZero.iff_id_eq_zero _).2
    (congrArg (fun t => t.1.app (𝟙_ (FGModuleCat.{0} k))) h))

variable [CharZero k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  {E : FinTensorCat.{0, 0, 1} k}

/-- **The label of the unit at `Vec_G^ω`**: its endomorphisms are zero or invertible. -/
theorem exists_unit_label_vecG
    (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
    {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
    (adj : R.one c ⊣ R.one P.evaluation) (cQ : Composite c P.evaluation Q) :
    ∃ s : regular (vect k) ⟶ Q, R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom ∧
      ∀ a : s ⟶ s, a = 0 ∨ IsIso a := by
  have hC := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have := hC.separable.2.1.toIsSemisimple
  have := simple_unit_vecG (k := k) ω
  exact exists_unit_label P R (hE := Separable.isSeparable_product P hC.separable
      (FinTensorCat.isSeparable_mop _ hC.separable))
    (hs := Dualizable.exists_eq_smul_id_product P hC.scalar
      (Dualizable.exists_eq_smul_id_mop hC.scalar)) hC.scalar adj cQ

end FusionFieldTheory.Boundary

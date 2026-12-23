/-
The disc at graded vector spaces followed by its adjoint.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GradedVect
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereAdjoint
import Canon.Lemmas.FusionFieldTheory.Boundary.ProductInvertible
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitProduct

/-!
# The disc at graded vector spaces followed by its adjoint

At the category of graded vector spaces of a finite group the label `s` of the unit of any
adjunction with the evaluation, such as the cap which a selection by loops gives to the disc,
composes with each right adjoint to the identity: the sphere cut into a disc and an adjoint disc
has the value of the identity.

## Main results

* `FusionFieldTheory.Normalisation.nonempty_disc_comp_iso_id`: **the sphere is a line.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Normalisation

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {R : Dualizable.TCReading k B} {c : FinBimodCat k (vect k) E}
  {Q : FinBimodCat k (vect k) (vect k)} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (T : TCPresentation k A) (adj : R.one c ⊣ R.one P.evaluation) (cQ : Composite c P.evaluation Q)
  {s : regular (vect k) ⟶ Q} (hs : R.two s = (R.unit _).hom ≫ adj.unit ≫ (R.comp cQ).hom)

include hs adj in
/-- **The sphere is a line.** The label of the disc followed by a bimodule functor whose
1-morphism is a right adjoint of its 1-morphism is the identity. -/
theorem nonempty_disc_comp_iso_id {t : Q ⟶ regular (vect k)}
    (a : Bicategory.Adjunction ((Dualizable.twoLabelFunctor T (regular (vect k)) Q).obj s)
      ((Dualizable.twoLabelFunctor T Q (regular (vect k))).obj t)) :
    Nonempty (s ≫ t ≅ 𝟙 (regular (vect k))) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have := Boundary.simple_unit_vecG (k := k) ω
  exact nonempty_comp_iso_id_of_twoLabel_adjunction T P R
    (Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable))
    (Dualizable.exists_eq_smul_id_product P hV.scalar
      (Dualizable.exists_eq_smul_id_mop hV.scalar))
    hV.scalar adj cQ hs a

end FusionFieldTheory.Normalisation

/-
Vector spaces in the Drinfeld centre of a braided tensor category.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UnitFunctor
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.PrTensor.Cells

/-!
# Scalars in the centre

* `BraidedDualizability.ScalarFunctor`: vector spaces in the centre of a tensor category.
* `BraidedDualizability.scalarFunctor`: those of a braided tensor category, `V ↦ V ⊗ 𝟙` with
  the braiding.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k]

/-- Vector spaces in the Drinfeld centre of a tensor category: a monoidal functor, cocontinuous
and linear to the tensor category, that carries the symmetry to the braiding and centralizes
every object of the centre. -/
structure ScalarFunctor (T : TensCat k) where
  /-- The functor. -/
  functor : (BrTensCat.vect k).carrier ⥤ Center T.carrier
  /-- It is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- It is cocontinuous and linear. -/
  isCocontinuousLinear : IsCocontinuousLinear k (functor ⋙ Center.forget T.carrier)
  /-- It carries the inverse symmetry to the braiding. -/
  map_braiding (V W : (BrTensCat.vect k).carrier) : μ functor V W ≫ functor.map (β_ W V).inv =
    (β_ (functor.obj V) (functor.obj W)).hom ≫ μ functor W V
  /-- It centralizes the centre. -/
  centralize (Z : Center T.carrier) (V : (BrTensCat.vect k).carrier) :
    (β_ Z (functor.obj V)).hom ≫ (β_ (functor.obj V) Z).hom = 𝟙 _

instance ScalarFunctor.instMonoidal {T : TensCat k} (R : ScalarFunctor T) :
    R.functor.Monoidal :=
  R.monoidal

/-- The symmetry of vector spaces is its own inverse. -/
theorem vect_braiding_inv (V W : (BrTensCat.vect k).carrier) : (β_ W V).inv = (β_ V W).hom :=
  (cancel_mono (β_ W V).hom).1
    ((β_ W V).inv_hom_id.trans (SymmetricCategory.symmetry (C := ModuleCat.{u} k) V W).symm)

/-- A braided tensor category has vector spaces in its Drinfeld centre. -/
theorem nonempty_scalarFunctor (A : BrTensCat k) : Nonempty (ScalarFunctor A.toTensCat) := by
  have h := A.isPrTensor
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := A.carrier)
    (self := h.locallyPresentable)
  have : HasCoproducts.{u} A.carrier := fun J => inferInstance
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have := h.preservesColimits_tensorRight
  let U := PrTensorLemmas.unitFunctor k A.carrier
  let _ : (Center.ofBraided A.carrier).Braided := PrTensorLemmas.ofBraidedBraided A.carrier
  let R : (BrTensCat.vect k).carrier ⥤ Center A.toTensCat.carrier :=
    U ⋙ Center.ofBraided A.carrier
  let _ : R.Monoidal := (inferInstance : (U ⋙ Center.ofBraided A.carrier).Monoidal)
  refine ⟨@ScalarFunctor.mk k _ A.toTensCat R inferInstance
    (IsCocontinuousLinear.of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      (⟨inferInstance, inferInstance, inferInstance⟩ : IsCocontinuousLinear k U))
    (fun V W => ?_) fun Z V => ?_⟩
  · rw [vect_braiding_inv]
    exact Functor.LaxBraided.braided (F := U ⋙ Center.ofBraided A.carrier) V W
  · obtain ⟨z, b⟩ := (show Σ z : A.carrier, HalfBraiding z from Z)
    obtain ⟨_, _, _⟩ := h.isCocontinuousBilinear_curriedTensor.1 z
    let G : ModuleCat.{u} k ⥤ A.carrier := U ⋙ (curriedTensor A.carrier).obj z
    let d : G ⟶ G :=
      { app := fun V => (b.β (U.obj V)).hom ≫ (β_ (U.obj V) z).hom
        naturality := fun V V' f => by
          change z ◁ U.map f ≫ (b.β _).hom ≫ (β_ _ z).hom =
            ((b.β _).hom ≫ (β_ _ z).hom) ≫ z ◁ U.map f
          rw [b.naturality_assoc, BraidedCategory.braiding_naturality_left, Category.assoc] }
    have hd : d = 𝟙 G := by
      apply PrTensorLemmas.natTrans_ext_of_app_unit
      change (b.β (U.obj (𝟙_ _))).hom ≫ (β_ (U.obj (𝟙_ _)) z).hom = 𝟙 _
      rw [← cancel_epi (z ◁ ε U), b.naturality_assoc, BraidedCategory.braiding_naturality_left,
        TensorCat.halfBraiding_unit_hom, braiding_tensorUnit_left]
      simp
    exact Center.ext _ _ (congrArg (fun t => t.app V) hd)

/-- A choice of vector spaces in the Drinfeld centre of a braided tensor category. -/
noncomputable def scalarFunctor (A : BrTensCat k) : ScalarFunctor A.toTensCat :=
  (nonempty_scalarFunctor A).some

/-- The scalars carry the symmetry of vector spaces to the braiding of the centre. -/
theorem scalarFunctor_braided (A : BrTensCat k) (V W : (BrTensCat.vect k).carrier) :
    μ (scalarFunctor A).functor V W ≫ (scalarFunctor A).functor.map (β_ V W).hom =
      (β_ ((scalarFunctor A).functor.obj V) ((scalarFunctor A).functor.obj W)).hom ≫
        μ (scalarFunctor A).functor W V := by
  rw [← vect_braiding_inv]
  exact (scalarFunctor A).map_braiding V W

/-- The scalars centralize the image of every functor to the centre, on the left. -/
theorem centralize_scalarFunctor_left (A : BrTensCat k) {D : Type*} [Category D]
    (H : D ⥤ Center A.toTensCat.carrier) (V : (BrTensCat.vect k).carrier) (p : D) :
    (β_ ((scalarFunctor A).functor.obj V) (H.obj p)).hom ≫
      (β_ (H.obj p) ((scalarFunctor A).functor.obj V)).hom = 𝟙 _ := by
  rw [← cancel_epi (β_ (H.obj p) ((scalarFunctor A).functor.obj V)).hom,
    reassoc_of% ((scalarFunctor A).centralize (H.obj p) V), Category.comp_id]

end BraidedDualizability

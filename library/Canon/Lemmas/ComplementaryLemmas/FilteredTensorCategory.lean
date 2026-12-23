import Canon.Lemmas.ComplementaryLemmas.FilteredTensor
import Canon.NumberTheory.PAdicHodge.FilteredModule.Category
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The tensor category of filtered vector spaces

Finite-dimensional filtered `K`-vector spaces form a symmetric monoidal category `Fil_K`, with the
tensor product, unit object, associativity and commutativity of the underlying vector spaces.
-/

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

universe u

namespace ComplementaryLemmas.FilteredTensor

variable {K : Type u} [Field K]

/-- An isomorphism of `Fil_K` from a linear equivalence that carries each step of one filtration
onto the step of the other. -/
def isoMk {D E : FDFilteredVectCat K} (e : D.obj ≃ₗ[K] E.obj)
    (h : ∀ i, (D.obj.fil i).map e.toLinearMap = E.obj.fil i) : D ≅ E :=
  ObjectProperty.isoMk _
    { hom := ⟨e.toLinearMap, fun i => (h i).le⟩
      inv := ⟨e.symm.toLinearMap, fun i => by
        rw [← h i]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact (e.symm_apply_apply x).symm ▸ hx⟩
      hom_inv_id := FilteredVectCat.Hom.ext (LinearMap.ext e.symm_apply_apply)
      inv_hom_id := FilteredVectCat.Hom.ext (LinearMap.ext e.apply_symm_apply) }

instance : MonoidalCategoryStruct (FDFilteredVectCat K) where
  tensorObj := FDFilteredVectCat.tensor
  tensorUnit := FDFilteredVectCat.unit K
  tensorHom f g := ObjectProperty.homMk ⟨TensorProduct.map f.hom.hom g.hom.hom,
    map_tensorFil_le f.hom.map_fil g.hom.map_fil⟩
  whiskerLeft _ _ _ g := ObjectProperty.homMk ⟨TensorProduct.map LinearMap.id g.hom.hom,
    map_tensorFil_le (fun _ => (Submodule.map_id _).le) g.hom.map_fil⟩
  whiskerRight f _ := ObjectProperty.homMk ⟨TensorProduct.map f.hom.hom LinearMap.id,
    map_tensorFil_le f.hom.map_fil fun _ => (Submodule.map_id _).le⟩
  associator D E G := isoMk (TensorProduct.assoc K D.obj E.obj G.obj) map_assoc_tensorFil
  leftUnitor D := isoMk (TensorProduct.lid K D.obj) (map_lid_tensorFil D.obj.antitone)
  rightUnitor D := isoMk (TensorProduct.rid K D.obj) (map_rid_tensorFil D.obj.antitone)

variable (K) in
/-- The underlying vector space of a filtered vector space, as a functor. -/
def forget : FDFilteredVectCat K ⥤ ModuleCat.{u} K where
  obj D := ModuleCat.of K D.obj
  map f := ModuleCat.ofHom f.hom.hom

instance : (forget K).Faithful where
  map_injective h :=
    ObjectProperty.hom_ext _ (FilteredVectCat.Hom.ext (congrArg ModuleCat.Hom.hom h))

variable (K) in
/-- `Fil_K → Vect_K` respects the tensor product, the unit and their constraints. -/
def inducing : Monoidal.InducingFunctorData (forget K) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- `Fil_K` is a monoidal category: the laws are those of vector spaces. -/
instance : MonoidalCategory (FDFilteredVectCat K) :=
  Monoidal.induced (forget K) (inducing K)

instance : (forget K).Monoidal := Monoidal.fromInducedMonoidal (forget K) (inducing K)

instance : BraidedCategory (FDFilteredVectCat K) :=
  .ofFaithful (forget K)
    (fun D E => isoMk (TensorProduct.comm K D.obj E.obj) map_comm_tensorFil)
    fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : (forget K).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- `Fil_K` is a symmetric monoidal category. -/
instance : SymmetricCategory (FDFilteredVectCat K) := .ofFaithful (forget K)

end ComplementaryLemmas.FilteredTensor

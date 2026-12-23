/-
Bases of scalar endomorphisms by the identity.
-/
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# The identity as a basis of scalar endomorphisms

* `CraneYetter.idBasis`: the basis `𝟙`.
* `CraneYetter.ribbonScalarDim_smulAut_neg_one`: a twist under which the unit has dimension `-1`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace CraneYetter

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The basis `𝟙` of the scalar endomorphisms. -/
noncomputable def idBasis {Y : C} (hY : Function.Bijective (algebraMap k (End Y))) :
    Module.Basis Unit k (Y ⟶ Y) :=
  (Module.Basis.singleton Unit k).map
    (LinearEquiv.ofBijective (Algebra.linearMap k (End Y)) hY : k ≃ₗ[k] (Y ⟶ Y))

/-- The vector of the basis is the identity. -/
theorem idBasis_apply {Y : C} (hY : Function.Bijective (algebraMap k (End Y))) (i : Unit) :
    idBasis hY i = 𝟙 Y := by
  simp [idBasis]
  exact map_one (algebraMap k (End Y))

variable (K : Type u) [Field K]

/-- The endomorphisms of `K ⊗ K` are the scalars. -/
theorem bijective_algebraMap_end_unit_tensor_unit :
    Function.Bijective (algebraMap K
      (End (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)))) :=
  bijective_algebraMap_end_of_iso fgModuleCat_unit_end (λ_ (𝟙_ (FGModuleCat.{u} K))).symm

/-- The scalar twist `u` gives the unit object the dimension `u`. -/
theorem ribbonScalarDim_smulAut_unit (v : Kˣ) :
    ribbonScalarDim K (smulAut K (FGModuleCat.{u} K) v) (𝟙_ (FGModuleCat.{u} K)) = v := by
  rw [ribbonScalarDim, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp,
    smulAut_hom_app, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    endScalar_smul fgModuleCat_unit_end]
  have h := isTwist_refl_of_symmetric.ribbonScalarDim_unit (C := FGModuleCat.{u} K) K
    (fgModuleCat_id_tensorUnit_ne_zero K)
  rw [ribbonScalarDim, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp] at h
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj] at h
  simp only [Functor.id_obj, h, mul_one]

/-- The scalar twist `-1` gives the unit object the dimension `-1`. -/
theorem ribbonScalarDim_smulAut_neg_one :
    ribbonScalarDim K (smulAut K (FGModuleCat.{u} K) (-1)) (𝟙_ (FGModuleCat.{u} K)) = -1 :=
  (ribbonScalarDim_smulAut_unit K (-1)).trans (by simp)

end CraneYetter

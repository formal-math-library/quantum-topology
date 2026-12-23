import Canon.GradedObject.ModuleCat
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Mathlib.Algebra.Homology.Monoidal

/-!
# Tensor products of K-flat complexes of modules

The tensor product of two K-flat complexes is K-flat, and the tensor product of two
quasi-isomorphisms of K-flat complexes is a quasi-isomorphism.

## Main results

* `CochainComplex.IsKFlat.tensorObj`;
* `CochainComplex.IsKFlat.quasiIso_tensorHom`, `CochainComplex.IsKFlat.quasiIso_tensor_left`.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type u} [CommRing R]

/-- The symmetry of tensor products is natural in the second complex. -/
lemma tensorSwapIso_hom_naturality (C : CochainComplex (ModuleCat.{u} R) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (g : L ⟶ L') :
    mapBifunctorMap (𝟙 C) g (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) ≫
        (tensorSwapIso C L').hom =
      (tensorSwapIso C L).hom ≫ leftMap (curriedTensor (ModuleCat.{u} R)) C g := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ ?_
  simp only [tensorSwapIso, Iso.trans_hom, HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc,
    HomologicalComplex₂.total.mapIso_hom, HomologicalComplex₂.ιTotal_map_assoc, Category.assoc]
  simp

/-- By symmetry, a map on the right gives a quasi-isomorphism if it does on the left. -/
theorem quasiIso_mapBifunctorMap_id (C : CochainComplex (ModuleCat.{u} R) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (g : L ⟶ L')
    (h : QuasiIso (leftMap (curriedTensor (ModuleCat.{u} R)) C g)) :
    QuasiIso (mapBifunctorMap (𝟙 C) g (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (tensorSwapIso C L) (tensorSwapIso C L')
    (tensorSwapIso_hom_naturality C g).symm)).2 h

namespace IsKFlat

/-- The tensor product of K-flat complexes is K-flat. -/
theorem tensorObj {C D : CochainComplex (ModuleCat.{u} R) ℤ} (hC : C.IsKFlat) (hD : D.IsKFlat) :
    CochainComplex.IsKFlat (HomologicalComplex.tensorObj C D) := fun L _ hL n ↦
  (hC _ (hD L hL) n).of_iso (HomologicalComplex.associator C D L).symm

/-- Tensoring on the left with a K-flat complex preserves all quasi-isomorphisms. -/
theorem quasiIso_tensor_left {C L L' : CochainComplex (ModuleCat.{u} R) ℤ} (hC : C.IsKFlat)
    (g : L ⟶ L') [QuasiIso g] :
    QuasiIso (mapBifunctorMap (𝟙 C) g (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)) :=
  quasiIso_mapBifunctorMap_id C g (hC.quasiIso_tensor g)

/-- The tensor product of quasi-isomorphisms of K-flat complexes is a quasi-isomorphism. -/
theorem quasiIso_tensorHom {C C' D D' : CochainComplex (ModuleCat.{u} R) ℤ} (hC : C.IsKFlat)
    (hC' : C'.IsKFlat) (hD : D.IsKFlat) (hD' : D'.IsKFlat) (f : C ⟶ C') (g : D ⟶ D')
    [QuasiIso f] [QuasiIso g] :
    QuasiIso (mapBifunctorMap f g (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)) := by
  let F := curriedTensor (ModuleCat.{u} R)
  have h₁ := hC.quasiIso_tensor_right hC' f D
  have h₂ := hD.quasiIso_tensor_right hD' g C'
  have h₃ := quasiIso_mapBifunctorMap_id C' g h₂
  have e : mapBifunctorMap f g F (ComplexShape.up ℤ) =
      leftMap F D f ≫ mapBifunctorMap (𝟙 C') g F (ComplexShape.up ℤ) :=
    HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
  rw [e]
  infer_instance

end IsKFlat

end CochainComplex

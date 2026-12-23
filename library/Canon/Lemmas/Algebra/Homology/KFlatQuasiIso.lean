import Canon.Lemmas.Algebra.Homology.KProjectiveKFlat
import Canon.Lemmas.Algebra.Homology.SemifreeResolution
import Canon.Lemmas.Algebra.Homology.TensorBaseChange
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.Homology.MapBifunctorCone
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.BifunctorFlip

/-!
# Quasi-isomorphisms and K-flat complexes of modules

Tensor product with a K-flat complex preserves quasi-isomorphisms, and so does tensor product of a
quasi-isomorphism of K-flat complexes with any complex. Hence extension of scalars preserves
K-flatness and quasi-isomorphisms of K-flat complexes.

## Main results

* `CochainComplex.IsKFlat.mappingCone`: a cone of K-flat complexes is K-flat;
* `CochainComplex.IsKFlat.quasiIso_tensor`, `CochainComplex.IsKFlat.quasiIso_tensor_right`;
* `CochainComplex.IsKFlat.extendScalars`, `CochainComplex.IsKFlat.quasiIso_extendScalars`.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace CochainComplex

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The symmetry, with Koszul signs, of the tensor product of cochain complexes of modules. -/
def tensorSwapIso (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomologicalComplex.tensorObj K L ≅ HomologicalComplex.tensorObj L K :=
  HomologicalComplex₂.total.mapIso
      (Hom.isoOfComponents
        (fun p ↦ Hom.isoOfComponents (fun q ↦ β_ (K.X p) (L.X q))
          fun q q' _ ↦ (BraidedCategory.braiding_naturality_right (K.X p) (L.d q q')).symm)
        fun p p' _ ↦ by
          ext q : 1
          exact (BraidedCategory.braiding_naturality_left (K.d p p') (L.X q)).symm :
        (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex _ _).obj K).obj L ≅
          (((curriedTensor (ModuleCat.{u} R)).flip.mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L)
      (ComplexShape.up ℤ) ≪≫
    mapBifunctorFlipIso L K (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)

/-- Acyclicity does not depend on the order of the factors. -/
lemma acyclic_tensorObj_swap {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (h : (HomologicalComplex.tensorObj K L).Acyclic) :
    (HomologicalComplex.tensorObj L K).Acyclic := fun n ↦
  (h n).of_iso (tensorSwapIso K L)

namespace IsKFlat

variable {C K K' : CochainComplex (ModuleCat.{u} R) ℤ}

/-- K-flatness is invariant under isomorphism. -/
theorem of_iso (hK : K.IsKFlat) (e : K ≅ K') : K'.IsKFlat := fun L _ hL n ↦
  (hK L hL n).of_iso
    { hom := leftMap (curriedTensor (ModuleCat.{u} R)) L e.hom
      inv := leftMap (curriedTensor (ModuleCat.{u} R)) L e.inv
      hom_inv_id := by
        rw [← leftMap_comp, e.hom_inv_id]
        exact HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
      inv_hom_id := by
        rw [← leftMap_comp, e.inv_hom_id]
        exact HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp }

/-- Tensor product with a K-flat complex preserves quasi-isomorphisms. -/
theorem quasiIso_tensor (hC : C.IsKFlat) (g : K ⟶ K') [QuasiIso g] :
    QuasiIso (leftMap (curriedTensor (ModuleCat.{u} R)) C g) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  have hg : (CochainComplex.mappingCone g).Acyclic := by
    rwa [← quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ (acyclic_tensorObj_swap (hC _ hg) n).of_iso
    (mapBifunctorConeIso _ C g).symm

/-- The cone of a map of K-flat complexes is K-flat. -/
theorem mappingCone (hK : K.IsKFlat) (hK' : K'.IsKFlat) (g : K ⟶ K') :
    (CochainComplex.mappingCone g).IsKFlat := by
  intro L _ hL
  have : QuasiIso (leftMap (curriedTensor (ModuleCat.{u} R)) L g) :=
    ⟨fun n ↦ (quasiIsoAt_iff_exactAt _ n (hK L hL n)).2 (hK' L hL n)⟩
  exact fun n ↦ ((quasiIso_iff_acyclic_mappingCone _).1 this n).of_iso
    (mapBifunctorConeIso _ L g)

/-- An acyclic K-flat complex stays acyclic after tensoring with any complex. -/
theorem acyclic_tensorObj (hC : C.IsKFlat) (hC' : C.Acyclic)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (HomologicalComplex.tensorObj M C).Acyclic := by
  obtain ⟨P, f, hP, -, hf⟩ := exists_isKProjective_free_quasiIso M
  have := hC.quasiIso_tensor f
  exact fun n ↦ (exactAt_iff_of_quasiIsoAt (leftMap (curriedTensor (ModuleCat.{u} R)) C f) n).1
    (isKFlat_of_isKProjective P C hC' n)

/-- Tensor product of a quasi-isomorphism of K-flat complexes with any complex is a
quasi-isomorphism. -/
theorem quasiIso_tensor_right (hK : K.IsKFlat) (hK' : K'.IsKFlat) (g : K ⟶ K') [QuasiIso g]
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso (leftMap (curriedTensor (ModuleCat.{u} R)) M g) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  have hg : (CochainComplex.mappingCone g).Acyclic := by
    rwa [← quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ (acyclic_tensorObj_swap ((hK.mappingCone hK' g).acyclic_tensorObj hg M) n).of_iso
    (mapBifunctorConeIso _ M g).symm

variable (φ : R →+* S)

/-- Extension of scalars along any map preserves K-flatness. -/
theorem extendScalars (hC : C.IsKFlat) : (extend φ C).IsKFlat := by
  intro L _ hL n
  have hL' : (restrict φ L).Acyclic := fun m ↦ (hL m).map (ModuleCat.restrictScalars φ)
  have h := ((acyclic_tensorObj_swap (hC _ hL')) n).of_iso (tensorExtendScalarsIso φ L C).symm
  have h' : (restrict φ (HomologicalComplex.tensorObj (extend φ C) L)).ExactAt n :=
    h.of_iso (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).mapIso
      (tensorSwapIso L (extend φ C)))
  exact (ShortComplex.exact_map_iff_of_faithful _ (ModuleCat.restrictScalars φ)).1 h'

/-- Extension of scalars keeps an acyclic K-flat complex acyclic. -/
theorem acyclic_extend (hC : C.IsKFlat) (hC' : C.Acyclic) : (extend φ C).Acyclic := by
  intro n
  have h := (hC.acyclic_tensorObj hC'
    (restrict φ (tensorUnit (ModuleCat.{u} S) (ComplexShape.up ℤ))) n).of_iso
      (tensorExtendScalarsIso φ _ C).symm
  have h' : (restrict φ (extend φ C)).ExactAt n :=
    h.of_iso (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).mapIso
      (leftUnitor (extend φ C)))
  exact (ShortComplex.exact_map_iff_of_faithful _ (ModuleCat.restrictScalars φ)).1 h'

/-- Extension of scalars preserves quasi-isomorphisms of K-flat complexes. -/
theorem quasiIso_extendScalars (hK : K.IsKFlat) (hK' : K'.IsKFlat) (g : K ⟶ K') [QuasiIso g] :
    QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex _).map g) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  have hg : (CochainComplex.mappingCone g).Acyclic := by
    rwa [← quasiIso_iff_acyclic_mappingCone]
  exact fun n ↦ ((hK.mappingCone hK' g).acyclic_extend φ hg n).of_iso
    (mappingCone.mapHomologicalComplexIso g (ModuleCat.extendScalars φ))

end IsKFlat

end CochainComplex

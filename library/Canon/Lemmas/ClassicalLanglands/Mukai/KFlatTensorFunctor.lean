import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Mathlib.CategoryTheory.Products.Basic

/-!
# The tensor product of K-flat complexes as a functor

Tensor products of K-flat complexes of quasi-coherent sheaves are K-flat, so the tensor product
is a functor of two variables on these complexes, and it sends pairs of quasi-isomorphisms to
quasi-isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.kFlatTensor`: the functor.
* `AlgebraicGeometry.Scheme.quasiIso_kFlatTensor_map`: it respects quasi-isomorphisms.
-/

universe u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

variable (X) in
/-- The tensor product of K-flat complexes of quasi-coherent sheaves. -/
def kFlatTensor :
    (isKFlatQuasicoherent X).FullSubcategory × (isKFlatQuasicoherent X).FullSubcategory ⥤
      (isKFlatQuasicoherent X).FullSubcategory where
  obj p := ⟨tensorComplex p.1.obj p.2.obj,
    isKFlatQuasicoherent_tensorComplex p.1.property p.2.property⟩
  map φ := (isKFlatQuasicoherent X).homMk (tensorComplexMap φ.1.hom φ.2.hom)
  map_id p := InducedCategory.hom_ext <| HomologicalComplex.hom_ext _ _ fun n ↦
    mapBifunctor.hom_ext fun i j h ↦ by
      refine (ι_mapBifunctorMap _ _ _ _ i j n h).trans ?_
      simp
  map_comp φ ψ := InducedCategory.hom_ext <| HomologicalComplex.hom_ext _ _ fun n ↦
    mapBifunctor.hom_ext fun i j h ↦ by
      refine (ι_mapBifunctorMap _ _ _ _ i j n h).trans ?_
      change _ = _ ≫ (tensorComplexMap φ.1.hom φ.2.hom).f n ≫
        (tensorComplexMap ψ.1.hom ψ.2.hom).f n
      rw [ι_mapBifunctorMap_assoc, ι_mapBifunctorMap]
      simp [NatTrans.naturality_assoc]

/-- Pairs of quasi-isomorphisms have quasi-isomorphisms as tensor products. -/
theorem quasiIso_kFlatTensor_map
    {p p' : (isKFlatQuasicoherent X).FullSubcategory × (isKFlatQuasicoherent X).FullSubcategory}
    (φ : p ⟶ p') (h₁ : QuasiIso φ.1.hom) (h₂ : QuasiIso φ.2.hom) :
    QuasiIso ((kFlatTensor X).map φ).hom :=
  have := quasiIso_tensorComplexMap p.1.property p'.1.property p.2.property p'.2.property
    φ.1.hom φ.2.hom
  quasiIso_of_arrow_mk_iso (tensorComplexMap φ.1.hom φ.2.hom) ((kFlatTensor X).map φ).hom
    (Iso.refl (Arrow.mk (tensorComplexMap φ.1.hom φ.2.hom)))

end AlgebraicGeometry.Scheme

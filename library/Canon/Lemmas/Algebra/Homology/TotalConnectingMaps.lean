/-
Total complexes and totalisations respect connecting maps.
-/
import Canon.Lemmas.Algebra.Homology.TotalCone
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTermMap

/-!
# Total complexes respect connecting maps

The comparison of the cone of total complexes with the total complex of a cone carries the map to
the quotient of a short sequence of bicomplexes to that of the total complexes, so the total
complex and every totalisation of a complex-valued functor carry connecting maps to connecting
maps.

## Main results

* `HomologicalComplex₂.mapsConnectingMaps_totalFunctor`
* `HomologicalComplex₂.mapsConnectingMaps_totalisation`
-/

universe v u v' u'

open CategoryTheory Limits ComplexShape CochainComplex CochainComplex.HomComplex
  HomologicalComplex₂

noncomputable section

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The comparison of cones carries the map to the quotient to that of the image. -/
theorem totalConeHom_map_descShortComplex
    (S : ShortComplex (CochainComplex (CochainComplex B ℤ) ℤ)) :
    totalConeHom S.f ≫
        (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).map (mappingCone.descShortComplex S) =
      mappingCone.descShortComplex (S.map (totalFunctor B (up ℤ) (up ℤ) (up ℤ))) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine mappingCone.ext_from _ (n + 1) n rfl (total.hom_ext _ fun p q h => ?_)
    (total.hom_ext _ fun p q h => ?_)
  · change p + q = n + 1 at h
    change HomologicalComplex₂.ιTotal S.X₁ (up ℤ) p q (n + 1) h ≫
      (mappingCone.inl (total.map S.f (up ℤ))).v (n + 1) n (by omega) ≫ (totalConeHom S.f).f n ≫
        (total.map (mappingCone.descShortComplex S) (up ℤ)).f n = _
    rw [totalConeHom, mappingCone.inl_v_desc_f_assoc,
      ι_totalConeInl_v_assoc S.f p q (n + 1) n h (by omega) (p - 1) (by omega), ιTotal_map,
      ← HomologicalComplex.comp_f_assoc, mappingCone.inl_v_descShortComplex_f]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (mappingCone.inl_v_descShortComplex_f
      (S.map (totalFunctor B (up ℤ) (up ℤ) (up ℤ))) (n + 1) n (by omega))).symm
    exact zero_comp.trans comp_zero.symm
  · change HomologicalComplex₂.ιTotal S.X₂ (up ℤ) p q n h ≫
      (mappingCone.inr (total.map S.f (up ℤ))).f n ≫
      (totalConeHom S.f).f n ≫ (total.map (mappingCone.descShortComplex S) (up ℤ)).f n = _
    rw [totalConeHom, mappingCone.inr_f_desc_f_assoc, ιTotal_map_assoc, ιTotal_map,
      ← HomologicalComplex.comp_f_assoc, mappingCone.inr_f_descShortComplex_f]
    exact ((congrArg (_ ≫ ·) (mappingCone.inr_f_descShortComplex_f
      (S.map (totalFunctor B (up ℤ) (up ℤ) (up ℤ))) n)).trans
        (ιTotal_map (K := S.X₂) (L := S.X₃) S.g (up ℤ) p q n h)).symm

/-- **Total complexes respect connecting maps.** -/
theorem mapsConnectingMaps_totalFunctor :
    MapsConnectingMaps (totalFunctor B (up ℤ) (up ℤ) (up ℤ)) := fun S => by
  refine ⟨(HomologicalComplex₂.totalConeIso S.f).inv,
    ((Iso.inv_comp_eq _).2 (totalConeHom_map_descShortComplex S).symm).symm, ?_⟩
  refine (Iso.eq_inv_comp _).2 ?_
  have h := (mapTriangleTotalIso S.f).hom.comm₃
  exact h.symm.trans ((congrArg ((mappingCone.triangle _).mor₃ ≫ ·)
    ((CategoryTheory.shiftFunctor (CochainComplex B ℤ) (1 : ℤ)).map_id _)).trans
      (Category.comp_id _))

/-- **Totalisations respect connecting maps.** -/
theorem mapsConnectingMaps_totalisation {A : Type u'} [Category.{v'} A] [Abelian A]
    (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive] : MapsConnectingMaps (totalisation Φ) :=
  (mapsConnectingMaps_mapHomologicalComplex Φ).comp mapsConnectingMaps_totalFunctor

end HomologicalComplex₂

end

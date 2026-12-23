/-
Alternating Čech totalisations respect connecting maps.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Homotopy
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTermMap

/-!
# Alternating Čech totalisations respect connecting maps

The comparison of the total complex of a cone with the cone of total complexes carries the map to
the quotient of a short sequence to that of the image, so the totalisation carries connecting maps
and classes of exact sequences with four terms to those of the images.

## Main results

* `CategoryTheory.AlternatingCech.mapsConnectingMaps_totalOn`
-/

universe w v v' u u'

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Abelian E]
  {A : Type u} [Category.{v} A] [Abelian A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The comparison of cones carries the map to the quotient to that of the image. -/
theorem totalConeIso_inv_map_descShortComplex (S : ShortComplex (CochainComplex E ℤ)) :
    (totalConeIso Φ hU S.f).inv ≫
        (totalOn Φ hU).map (CochainComplex.mappingCone.descShortComplex S) =
      CochainComplex.mappingCone.descShortComplex (S.map (totalOn Φ hU)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · refine Eq.trans ?_ (CochainComplex.mappingCone.inl_v_descShortComplex_f
      (S.map (totalOn Φ hU)) (n + 1) n (by omega)).symm
    rw [HomologicalComplex.comp_f]
    have e₁ : (CochainComplex.mappingCone.inl ((totalOn Φ hU).map S.f)).v (n + 1) n (by omega) ≫
        (totalConeIso Φ hU S.f).inv.f n =
        cochainHom (U := U) (inlFamily ((system Φ).map S.f)) (n + 1) n (by omega) ≫
          mapObj U (systemConeIso Φ S.f).inv n := by
      change _ ≫ ((mappingConeIso _ hU).inv ≫
        (totalFunctor hU).map (systemConeIso Φ S.f).inv).f n = _
      rw [HomologicalComplex.comp_f, ← Category.assoc]
      refine congrArg (· ≫ mapObj U (systemConeIso Φ S.f).inv n) ?_
      dsimp only [mappingConeIso, fromMappingCone]
      exact CochainComplex.mappingCone.inl_v_desc_f _ _ _ _ _ _ _
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans
      ((Category.assoc _ _ _).trans ?_)
    change cochainHom (U := U) (inlFamily ((system Φ).map S.f)) (n + 1) n (by omega) ≫
      mapObj U (systemConeIso Φ S.f).inv n ≫
        mapObj U ((system Φ).map (CochainComplex.mappingCone.descShortComplex S)) n = _
    refine hom_ext fun s _ q _ ↦ ?_
    refine Eq.trans ?_ zero_comp.symm
    simp only [Category.assoc]
    erw [mapObj_proj, mapObj_proj_assoc, ← Category.assoc, cochainHom_proj]
    rw [Preadditive.zsmul_comp]
    simp only [Category.assoc]
    have h : (Φ.map ((CochainComplex.mappingCone.inl S.f).v (q - (-1)) q (by omega))).app s ≫
        (((system Φ).map (CochainComplex.mappingCone.descShortComplex S)).app s).f q = 0 := by
      change (Φ.map _).app s ≫ (Φ.map _).app s = 0
      erw [← NatTrans.comp_app, ← Functor.map_comp,
        CochainComplex.mappingCone.inl_v_descShortComplex_f, Functor.map_zero]
      rfl
    refine (congrArg (fun t ↦ cochainSign (-1) s • (proj _ U (n + 1) s _ ≫ t))
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (inl_v_systemConeIso_inv Φ S.f s _ _ _))).trans h)).trans ?_
    exact (congrArg (cochainSign (-1) s • ·) comp_zero).trans (smul_zero _)
  · refine Eq.trans ?_ (CochainComplex.mappingCone.inr_f_descShortComplex_f
      (S.map (totalOn Φ hU)) n).symm
    rw [← HomologicalComplex.comp_f]
    refine HomologicalComplex.congr_hom ?_ n
    rw [← map_inr_totalConeIso, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      CochainComplex.mappingCone.inr_descShortComplex]
    rfl

/-- **Totalisation respects connecting maps.** -/
theorem mapsConnectingMaps_totalOn : CochainComplex.MapsConnectingMaps (totalOn Φ hU) := fun S ↦
  ⟨(totalConeIso Φ hU S.f).hom,
    (Iso.inv_comp_eq _).1 (totalConeIso_inv_map_descShortComplex Φ hU S),
    map_triangle_mor₃ Φ hU S.f⟩

end CategoryTheory.AlternatingCech

end

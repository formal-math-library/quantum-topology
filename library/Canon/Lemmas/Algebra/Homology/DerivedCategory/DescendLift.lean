import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend

/-!
# Lifting the conditions for descent along a fully faithful functor

A functor of complexes carries cone triangles to cone triangles if its composite with the termwise
application of a fully faithful additive functor does.

## Main results

* `CochainComplex.mapsConeTriangles_of_comp`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
  (J : D ⥤ E) [J.Additive] [J.Full] [J.Faithful]
  [(F ⋙ J.mapHomologicalComplex (ComplexShape.up ℤ)).CommShift ℤ]
  [MapsConeTriangles (F ⋙ J.mapHomologicalComplex (ComplexShape.up ℤ))]

/-- Cone triangles are carried to cone triangles if this holds after a fully faithful functor, for
the induced compatibility with shifts. -/
theorem mapsConeTriangles_of_comp :
    letI := Functor.CommShift.ofComp (Iso.refl (F ⋙ J.mapHomologicalComplex (ComplexShape.up ℤ))) ℤ
    MapsConeTriangles F := by
  let H := F ⋙ J.mapHomologicalComplex (ComplexShape.up ℤ)
  let G := J.mapHomologicalComplex (ComplexShape.up ℤ)
  let iH : H.CommShift ℤ := inferInstance
  have hH : @MapsConeTriangles _ _ _ _ _ _ H iH := inferInstance
  let iF : F.CommShift ℤ := Functor.CommShift.ofComp (Iso.refl H) ℤ
  have hcompat := Functor.CommShift.ofComp_compatibility (Iso.refl H) ℤ
  refine ⟨fun φ => ⟨G.mapTriangle.preimageIso
    ((Functor.mapTriangleCompIso F G).symm.app (mappingCone.triangle φ) ≪≫
      (@Functor.mapTriangleIso _ _ _ _ _ _ (F ⋙ G) H (Iso.refl H)
        (Functor.CommShift.comp F G) iH hcompat).app
        (mappingCone.triangle φ) ≪≫
      (@MapsConeTriangles.nonempty_iso _ _ _ _ _ _ H iH hH _ _ φ).some ≪≫
      (mappingCone.mapTriangleIso (F.map φ) J).symm)⟩⟩

end CochainComplex

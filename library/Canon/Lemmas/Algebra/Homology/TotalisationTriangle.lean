import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.Algebra.Homology.TotalTriangle

/-!
# Totalisations carry cone triangles to cone triangles

The totalisation of an additive complex-valued functor commutes with shifts and carries cone
triangles to cone triangles.

## Main results

* `HomologicalComplex₂.totalisationCommShift`
* `HomologicalComplex₂.mapsConeTriangles_totalisation`
-/

universe v v' u u'

open CategoryTheory Limits ComplexShape

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive]

/-- The totalisation commutes with shifts. -/
@[implicit_reducible]
def totalisationCommShift : (totalisation Φ).CommShift ℤ :=
  Functor.CommShift.comp (Φ.mapHomologicalComplex (up ℤ))
    (totalFunctor B (up ℤ) (up ℤ) (up ℤ))

/-- The totalisation carries cone triangles to cone triangles. -/
theorem mapsConeTriangles_totalisation :
    letI := totalisationCommShift Φ
    CochainComplex.MapsConeTriangles (totalisation Φ) := by
  let := totalisationCommShift Φ
  exact ⟨fun φ => ⟨(Functor.mapTriangleCompIso (Φ.mapHomologicalComplex (up ℤ))
      (totalFunctor B (up ℤ) (up ℤ) (up ℤ))).app _ ≪≫
    (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapTriangle.mapIso
      (CochainComplex.mappingCone.mapTriangleIso φ Φ) ≪≫
    (mapTriangleTotalIso ((Φ.mapHomologicalComplex (up ℤ)).map φ)).symm⟩⟩

end HomologicalComplex₂

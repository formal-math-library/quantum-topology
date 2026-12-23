import Canon.Lemmas.Algebra.Homology.TotalCone
import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Totalisations on derived categories

The totalisation of an additive complex-valued functor commutes with shifts and sends cones to
cones. When it respects quasi-isomorphisms it therefore induces a triangulated functor of derived
categories.

## Main results

* `HomologicalComplex₂.derivedTotalisation`, with its triangulated structure.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated ComplexShape

universe w w' v u v' u'

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive]

/-- The totalisation sends the triangle of a cone to the triangle of the cone. -/
def mapTriangleTotalisationIso {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    (totalisation Φ).mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ≅
      CochainComplex.mappingCone.triangle ((totalisation Φ).map φ) :=
  (Functor.mapTriangleCompIso _ _).app _ ≪≫
    (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapTriangle.mapIso
      (CochainComplex.mappingCone.mapTriangleIso φ Φ) ≪≫
    (mapTriangleTotalIso ((Φ.mapHomologicalComplex (up ℤ)).map φ)).symm

variable [HasDerivedCategory.{w'} A] [HasDerivedCategory.{w} B]
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q))

/-- The functor of derived categories induced by a totalisation respecting quasi-isomorphisms. -/
def derivedTotalisation : DerivedCategory A ⥤ DerivedCategory B :=
  Localization.lift (totalisation Φ ⋙ DerivedCategory.Q) h DerivedCategory.Q

instance : Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
    (totalisation Φ ⋙ DerivedCategory.Q) (derivedTotalisation Φ h) :=
  Localization.liftingLift _ _ _

/-- On complexes, the derived totalisation is the totalisation. -/
def derivedTotalisationFactors :
    DerivedCategory.Q ⋙ derivedTotalisation Φ h ≅ totalisation Φ ⋙ DerivedCategory.Q :=
  Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ))
    (totalisation Φ ⋙ DerivedCategory.Q) (derivedTotalisation Φ h)

instance : (derivedTotalisation Φ h).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Q (HomologicalComplex.quasiIso A (up ℤ)) ℤ
    (totalisation Φ ⋙ DerivedCategory.Q) (derivedTotalisation Φ h)

instance : NatTrans.CommShift (derivedTotalisationFactors Φ h).hom ℤ := by
  unfold derivedTotalisationFactors
  infer_instance

instance : (derivedTotalisation Φ h).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨K, L, φ, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).1 hT
    exact isomorphic_distinguished _
      (DerivedCategory.mappingCone_triangle_distinguished ((totalisation Φ).map φ)) _
      ((derivedTotalisation Φ h).mapTriangle.mapIso e ≪≫
        (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
        (Functor.mapTriangleIso (derivedTotalisationFactors Φ h)).app _ ≪≫
        (Functor.mapTriangleCompIso _ _).app _ ≪≫
        DerivedCategory.Q.mapTriangle.mapIso (mapTriangleTotalisationIso Φ φ))

end HomologicalComplex₂

import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.DerivedGeometry.SchemeFibreSlice
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Derived categories of schemes map to sections over their affine points

In a coCartesian family over schemes and pointed finite sets, transport from a scheme to its
affine points is a symmetric monoidal functor from the simplices over the scheme to the coCartesian
sections over the points.

## Main definitions and results

* `DerivedGeometry.pointsBase`: the family of the affine points of a scheme.
* `DerivedGeometry.exists_toPointsSections`: the functor, with its transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The quasi-compact separated schemes over `k`. -/
abbrev qcsSchemes (k : Type u) [CommRing k] : ObjectProperty (Over (Spec (CommRingCat.of k))) :=
  Scheme.quasicompactSeparated (Spec (CommRingCat.of k))

/-- Spectra of algebras are quasi-compact and separated over the base. -/
theorem quasicompactSeparated_algSpec (R : (CommAlgCat.{u} k)ᵒᵖ) :
    (qcsSchemes k) ((algSpec (CommRingCat.of k)).obj R) := by
  have : IsAffine ((algSpec (CommRingCat.of k)).obj R).left := isAffine_Spec _
  exact ⟨inferInstance, inferInstance⟩

/-- The affine points of a scheme, as schemes in the family, contravariantly. -/
def pointsToAffines (X : (qcsSchemes k).FullSubcategory) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⥤
      (qcsSchemes k).FullSubcategoryᵒᵖ :=
  CategoryOfElements.π _ ⋙
    (ObjectProperty.lift (qcsSchemes k) (algSpec (CommRingCat.of k))
      quasicompactSeparated_algSpec).rightOp

/-- The points of a scheme as a cone on its affine points. -/
def pointsCone (X : (qcsSchemes k).FullSubcategory) :
    (Functor.const _).obj (op X) ⟶ pointsToAffines X where
  app x := (ObjectProperty.homMk x.2).op
  naturality x y f := by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ?_)
    change _ ≫ 𝟙 X.obj = _ ≫ x.2
    rw [Category.comp_id]
    exact f.2.symm

/-- A chain of schemes and one of pointed finite sets make a chain in the product. -/
def operatorPair (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) :
    nerve P.FullSubcategoryᵒᵖ ⊗ NFin.{u + 1} ⟶ Scheme.operatorBase P where
  app _ := ↾fun x => Functor.prod' x.1 x.2
  naturality _ _ _ := rfl

/-- The map to the family of the affine points of a scheme. -/
def pointsBase (X : (qcsSchemes k).FullSubcategory) :
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗ NFin.{u + 1} ⟶
      Scheme.operatorBase (qcsSchemes k) :=
  nerveMap (pointsToAffines X) ▷ NFin.{u + 1} ≫ operatorPair (qcsSchemes k)

/-- The homotopy of the cone of the points, from the constant family at the scheme to the family of
its affine points. -/
def pointsHomotopy (X : (qcsSchemes k).FullSubcategory) :
    (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗ NFin.{u + 1}) ⊗ Δ[1] ⟶
      Scheme.operatorBase (qcsSchemes k) :=
  lift (fst _ _ ▷ Δ[1] ≫ nerveHomotopy (pointsCone X)) (fst _ _ ≫ snd _ _) ≫
    operatorPair (qcsSchemes k)

/-- The cone starts at the scheme. -/
theorem ι₀_pointsHomotopy (X : (qcsSchemes k).FullSubcategory) :
    ι₀ ≫ pointsHomotopy X = snd _ _ ≫ Scheme.operatorSlice X := by
  rw [pointsHomotopy, comp_lift_assoc, ι₀_comp_assoc, ι₀_nerveHomotopy,
    ι₀_fst_assoc]
  ext d x
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- The cone ends at the affine points. -/
theorem ι₁_pointsHomotopy (X : (qcsSchemes k).FullSubcategory) :
    ι₁ ≫ pointsHomotopy X = pointsBase X := by
  rw [pointsHomotopy, pointsBase, comp_lift_assoc, ι₁_comp_assoc, ι₁_nerveHomotopy, ι₁_fst_assoc]
  congr 1

variable {E : SSet.{u + 1}} {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}

/-- **The derived category of a scheme maps to coCartesian sections over its affine points**, as
a symmetric monoidal functor, by transport along its points. -/
theorem exists_toPointsSections (hq : IsCoCartesianFibration q)
    (X : (qcsSchemes k).FullSubcategory) :
    ∃ (F : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
        (coCartesianSections q (pointsBase X) : SSet.{u + 1}))
      (h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
        (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E),
      IsSymMonFunctor (Scheme.schemeFibreProj q X)
        (coCartesianSectionsProj q (pointsBase X)) F ∧
      familyOf F = ι₁ ≫ h ∧ ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q X).ι ∧
      h ≫ q = (_ ◁ Scheme.schemeFibreProj q X) ▷ Δ[1] ≫ pointsHomotopy X ∧
      ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  have sq := Scheme.isPullback_schemeFibreProj q X
  obtain ⟨F, h, hFp, hF, hhq, hh₀, hhe⟩ := exists_toSections (q := q) (g := pointsBase X) hq
    (pointsHomotopy X) (ι₀_pointsHomotopy X) (ι₁_pointsHomotopy X)
    (Scheme.schemeFibre q X).ι (Scheme.schemeFibreProj q X) sq.w
  refine ⟨F, h, ⟨hFp, fun e he => isCoCartesianEdge_toSections hq hF hh₀ hhe e ?_⟩, hF, hh₀, hhq,
    hhe⟩
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq e).2 he

end DerivedGeometry

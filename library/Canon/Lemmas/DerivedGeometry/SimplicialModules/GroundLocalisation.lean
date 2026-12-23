import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Lemmas.DerivedGeometry.DGModule.GroundComplexes
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SemilinearComplexes
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.StructureSheafScalars
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.TuplesUnit

/-!
# Simplicial complexes of semifree modules over the ground ring

Let `A` be a simplicial algebra whose levels are the ground ring.  A functor from the semifree
modules over the ground ring to the complexes of modules over `A` that receives the constant
complexes by a natural total quasi-isomorphism is, after the resolution by tuples, a localisation
at the quasi-isomorphisms.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isLocalizationAt_nerveMap_fibreUnit_of_constantPieces`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential
  CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- Along a map of simplicial algebras with a retraction, a module is its restriction along both. -/
def restrictTwiceIso {φ : A ⟶ B} {ψ : B ⟶ A} (h : φ ≫ ψ = 𝟙 A) :
    𝟭 (PresheafOfModules.{u} (algebraRing A ⋙ forget₂ CommRingCat RingCat)) ≅
      PresheafOfModules.restrictScalars (ringHomOf ψ) ⋙
        PresheafOfModules.restrictScalars (ringHomOf φ) :=
  have hs : ∀ (M : PresheafOfModules.{u} (algebraRing A ⋙ forget₂ CommRingCat RingCat))
      (n : SimplexCategoryᵒᵖ) (r : A.obj n) (x : M.obj n),
      (show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r) • x =
        (show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from
          ψ.app n (φ.app n r)) • x := fun M n r x =>
    congrArg (fun s : A.obj n =>
      (show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from s) • x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h n) r).symm
  NatIso.ofComponents fun M =>
    { hom := PresheafOfModules.homMk (𝟙 M.presheaf) fun n r x => hs M n r x
      inv := PresheafOfModules.homMk (𝟙 M.presheaf) fun n r x => (hs M n r x).symm }

/-- Along a map of simplicial algebras with a retraction, a complex is its restriction along
both. -/
def toRestrictTwice {φ : A ⟶ B} {ψ : B ⟶ A} (h : φ ≫ ψ = 𝟙 A) :
    𝟭 (ModuleComplex (algebraRing A)) ⟶ restrictComplex ψ ⋙ restrictComplex φ where
  app K :=
    { f := fun m => (restrictTwiceIso h).hom.app (K.X m)
      comm' := fun i j _ => ((restrictTwiceIso h).hom.naturality (K.d i j)).symm }
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun m =>
    (restrictTwiceIso h).hom.naturality (f.f m)

/-- This is a total quasi-isomorphism. -/
theorem totalQuasiIsos_toRestrictTwice {φ : A ⟶ B} {ψ : B ⟶ A} (h : φ ≫ ψ = 𝟙 A)
    (K : ModuleComplex (algebraRing A)) :
    totalQuasiIsos (algebraRing A) ((toRestrictTwice h).app K) := by
  have : ∀ m, IsIso (((toRestrictTwice h).app K).f m) := fun m =>
    inferInstanceAs (IsIso ((restrictTwiceIso h).hom.app (K.X m)))
  have := HomologicalComplex.Hom.isIso_of_components ((toRestrictTwice h).app K)
  exact quasiIso_le_totalQuasiIsos _ (inferInstanceAs (QuasiIso ((toRestrictTwice h).app K)))

variable (k) in
/-- The pieces of semifree modules over the ground ring, as constant complexes. -/
abbrev constantPieces : SemifreeModuleCat (groundAlgebra k).obj ⥤
    ModuleComplex (algebraRing (Prestack.point.groundRing k)) :=
  semifreePieces (groundAlgebra k) ⋙ constantComplexes (CommRingCat.of k)

/-- **Functors that receive the constant complexes are localisations**: over a simplicial algebra
whose levels are the ground ring. -/
theorem isLocalizationAt_nerveMap_comp_of_constantPieces (c : Prestack.point.groundRing k ≅ A)
    {D : SSet.{u + 1}} [Quasicategory D] {loc : nerve (ModuleComplex (algebraRing A)) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (totalQuasiIsos (algebraRing A))) loc)
    (G : SemifreeModuleCat (groundAlgebra k).obj ⥤ ModuleComplex (algebraRing A))
    (η : constantPieces k ⟶ G ⋙ restrictComplex c.hom)
    (hη : ∀ M, totalQuasiIsos (algebraRing (Prestack.point.groundRing k)) (η.app M)) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj))
      (nerveMap G ≫ loc) := by
  have h₁ := isLocalizationAt_nerveMap_comp_of_deformation hloc (restrictComplex c.inv)
    (restrictComplex c.hom) (fun _ _ _ hf => totalQuasiIsos_restrictComplex_map c.inv hf)
    (fun _ _ _ hf => totalQuasiIsos_restrictComplex_map c.hom hf)
    (toRestrictTwice c.hom_inv_id) (totalQuasiIsos_toRestrictTwice c.hom_inv_id)
    (toRestrictTwice c.inv_hom_id) (totalQuasiIsos_toRestrictTwice c.inv_hom_id)
  have h₂ := isLocalizationAt_semifreePieces k
    (isLocalizationAt_nerveMap_constantComplexes_comp (CommRingCat.of k) h₁)
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance h₂ ?_
  have h₃ := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1
    (Functor.whiskerRight η (restrictComplex c.inv))
    fun M => totalQuasiIsos_restrictComplex_map c.inv (hη M)
  have h₄ := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1
    (Functor.whiskerLeft G (toRestrictTwice c.inv_hom_id))
    fun M => totalQuasiIsos_toRestrictTwice c.inv_hom_id (G.obj M)
  exact natEquiv_trans h₃ (natEquiv_symm h₄)

/-- **Over the ground ring the simplicial modules are the localisation of the semifree modules**,
along any functor that receives the constant complexes. -/
theorem isLocalizationAt_nerveMap_fibreUnit_of_constantPieces
    (c : Prestack.point.groundRing k ≅ A)
    (G : SemifreeModuleCat (groundAlgebra k).obj ⥤ ModuleComplex (algebraRing A))
    (η : constantPieces k ⟶ G ⋙ restrictComplex c.hom)
    (hη : ∀ M, totalQuasiIsos (algebraRing (Prestack.point.groundRing k)) (η.app M)) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj))
      (nerveMap (G ⋙ fibreResolution A) ≫ fibreUnit A) :=
  have := FurtherTheory.quasicategory_fibreVertex A
  isLocalizationAt_nerveMap_comp_of_constantPieces c
    (isLocalizationAt_nerveMap_fibreResolution_comp A (FurtherTheory.isLocalizationAt_tuplesUnit A))
    G η hη

end DerivedGeometry.SimplicialModuleTuple

end

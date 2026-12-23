import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Mathlib.Algebra.Homology.Single

/-!
# The complex of the free tuple on one point

Over any simplicial algebra the complex of the free tuple on one point is the free module of rank
one in degree zero, and in the fibre of the family the image of that complex is the free tuple.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isIso_unitToFree`.
* `DerivedGeometry.SimplicialModuleTuple.nonempty_iso_fibreResolution_unit`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential
  CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

/-- A multiple of the generator of the free tuple on one point, in degree zero. -/
def freeElement (p : SimplexCategoryᵒᵖ) (r : A.obj p) :
    (degreeTerm (freeObj PUnit.{u + 1} A) 0).obj p :=
  ⟨(Finsupp.single PUnit.unit r : PUnit.{u + 1} →₀ A.obj p),
    (freeModule (A.obj p) PUnit.{u + 1}).single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero r)
      (zero_add _)⟩

/-- The operators of the free tuple act on the coefficient. -/
theorem levelMap_freeElement {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) (r : A.obj p) :
    (freeObj PUnit.{u + 1} A).1.levelMap (onlyPosition (freeObj PUnit.{u + 1} A)) θ
        (freeElement A p r).1 = (freeElement A q (A.map θ r)).1 := by
  let φ : A.obj p ⟶ A.obj q := A.map θ
  refine (MultilinearMap.extend_ofSemilinear (φ := (degreeZeroHom φ).hom)
    (M := fun _ : Fin 1 => (freeModule (A.obj p) PUnit.{u + 1}).toDGModule)
    (N := (freeModule (A.obj q) PUnit.{u + 1}).toDGModule)
    (ModuleTuple.fibre_id.{u} (0 : Fin 1)) (a := (0 : Fin 1)) _ (coefficientMap φ PUnit.{u + 1})
    (fun hx i => (degreeZeroHom φ).hom.map_mem (hx i))
    (fun r x => Finsupp.ext fun i => map_mul φ.hom r
      (DFunLike.coe (F := PUnit →₀ A.obj p) x i))
    (fun x => (congrArg (coefficientMap φ PUnit.{u + 1}) (freeModule_d _ x)).trans
      ((map_zero _).trans (freeModule_d _ _).symm)) _).trans ?_
  exact Finsupp.mapRange_single (hf := map_zero _)

/-- The free module of rank one maps to the degree zero of the free tuple. -/
def unitDegreeZero :
    PresheafOfModules.unit (algebraRing A ⋙ forget₂ CommRingCat RingCat) ⟶
      degreeTerm (freeObj PUnit.{u + 1} A) 0 :=
  PresheafOfModules.homMk
    { app := fun p => AddCommGrpCat.ofHom (AddMonoidHom.mk' (freeElement A p)
        fun r r' => Subtype.ext (Finsupp.single_add PUnit.unit r r'))
      naturality := fun _ _ θ => AddCommGrpCat.ext fun r => Subtype.ext
        (levelMap_freeElement A θ r).symm }
    fun _ r r' => Subtype.ext ((Finsupp.smul_single' r PUnit.unit r').symm)

/-- The free tuple has no elements outside degree zero. -/
theorem isZero_degreeTerm_freeObj {m : ℤ} (hm : m ≠ 0) :
    Limits.IsZero (degreeTerm (freeObj PUnit.{u + 1} A) m) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  exact CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (show m - 0 ≠ 0 by simpa using hm) (x.2 i)

/-- The free module of rank one, in degree zero, maps to the complex of the free tuple. -/
def unitToFree : (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
    (PresheafOfModules.unit (algebraRing A ⋙ forget₂ CommRingCat RingCat)) ⟶
      (fibreComplex A).obj (freeObj PUnit.{u + 1} A) :=
  HomologicalComplex.mkHomFromSingle (unitDegreeZero A) fun j (hj : j + 1 = 0) =>
    (isZero_degreeTerm_freeObj A (by omega)).eq_of_tgt _ _

/-- **The complex of the free tuple is the free module of rank one in degree zero.** -/
instance isIso_unitToFree : IsIso (unitToFree A) := by
  have hz : IsIso (unitDegreeZero A) := by
    have : IsIso ((PresheafOfModules.toPresheaf _).map (unitDegreeZero A)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro p
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun r r' h => ?_, fun x => ⟨(show PUnit.{u + 1} →₀ A.obj p from x.1) PUnit.unit,
        Subtype.ext (Finsupp.ext fun i => ?_)⟩⟩
      · exact Finsupp.single_injective PUnit.unit (congrArg Subtype.val h)
      · exact Finsupp.single_eq_same
    exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf _)
  have : ∀ i, IsIso ((unitToFree A).f i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      rw [show (unitToFree A).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 _).hom ≫ unitDegreeZero A from
          HomologicalComplex.mkHomFromSingle_f _ _]
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 _ ≪≫
        @asIso _ _ _ _ _ hz).isIso_hom
    · exact ⟨0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _,
        (isZero_degreeTerm_freeObj A hi).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **In a localisation of the tuples over an algebra the free module of rank one goes to the
free tuple.** -/
theorem nonempty_iso_fibreResolution_unit {D : SSet.{u + 1}} [Quasicategory D]
    {l : nerve ((base k).Fiber (singleBase A)) ⟶ D}
    (hl : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) l) :
    Nonempty (hoObj ((nerveMap (fibreResolution A) ≫ l).app (op ⦋0⦌) (ComposableArrows.mk₀
        ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
          (PresheafOfModules.unit (algebraRing A ⋙ forget₂ CommRingCat RingCat))))) ≅
      hoObj (l.app (op ⦋0⦌) (freeVertex PUnit.{u + 1} A))) := by
  let G := fibreResolution A
  let f : G.obj ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
        (PresheafOfModules.unit (algebraRing A ⋙ forget₂ CommRingCat RingCat))) ⟶
      freeObj PUnit.{u + 1} A :=
    G.map (unitToFree A) ≫ tupleCounit (freeObj PUnit.{u + 1} A)
  have hf : verticalQuasiIso k f.1 := by
    refine (verticalQuasiIso_iff_fibreComplex f).2 ?_
    rw [(fibreComplex A).map_comp, fibreComplex_map_tupleCounit]
    refine (totalQuasiIsos _).comp_mem _ _ ?_
      (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
    exact (verticalQuasiIso_iff_fibreComplex _).1 (verticalQuasiIso_fibreResolution_map
      (quasiIso_le_totalQuasiIsos _ (MorphismProperty.of_isIso _ _)))
  obtain ⟨c⟩ := nonempty_hoIso_of_edge ((nerve.edgeMk f).map l)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' ((nerve.edgeMk f).map l).edge) rfl
      (isInvertibleEdge_mk' (hl.1 (nerve.edgeMk f).edge hf)))
  exact ⟨eqToIso (congrArg (fun v => hoObj (l.app (op ⦋0⦌) v)) (ComposableArrows.ext₀ rfl :
    (nerveMap G).app (op ⦋0⦌) (ComposableArrows.mk₀ _) = nerveEquiv.symm _)) ≪≫ c⟩

end DerivedGeometry.SimplicialModuleTuple

end

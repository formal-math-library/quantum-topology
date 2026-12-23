import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeTuples
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Single

/-!
# The modules over the constant simplicial algebra are the derived category

The tuples with one position over a simplicial algebra localise at the vertical
quasi-isomorphisms to the fibre of the family.  Over the ground ring, as a constant simplicial
algebra, this makes the fibre a localisation of the complexes of modules, and the free module of
rank one goes to the free tuple on one point.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.isLocalizationAt_fibreUnit`.
* `DerivedGeometry.Prestack.point.pointModules`, with
  `DerivedGeometry.Prestack.point.isLocalizationAt_pointModules` and
  `DerivedGeometry.Prestack.point.nonempty_iso_pointModules_free`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

/-- The fibre of the family over an algebra and one position is a localisation of the tuples
there. -/
theorem isLocalizationAt_fibreUnit :
    IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage
        (Functor.Fiber.fiberInclusion : (base k).Fiber (singleBase A) ⥤ _)))
      (fibreUnit A) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    inferInstanceAs (Quasicategory (simplicialModuleFamily k))
  have hedges : nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) :=
    funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k))
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)) :=
    hedges ▸ isLocalizationAt_relativeLocalization_unit _ _
  let q : simplicialModuleFamily k ⟶
      nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) :=
    simplicialModuleFamilyProj k ≫ inv (nerveBase k)
  have hLq : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫ q = nerveMap (base k) := by
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inv (nerveBase k)) (unit_comp_proj (k := k)))).trans ?_
    rw [← nerveMap_base_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} := singleBase A
  have hloc := isLocalizationAt_fibreLift (fun X {i} f => X.exists_isStronglyCocartesian f)
    (isStableVertical_verticalQuasiIso k) hLq hL i
  have hv : (inv (nerveBase k)).app (op ⦋0⦌) (fibreVertex A) = nerveEquiv.symm i :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (nerveBase k)) (op ⦋0⦌)) _
  let j : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) ⟶
      (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) :=
    Subcomplex.lift (fibre q (nerveEquiv.symm i)).ι (range_le_fibre _ _ _ (by
      refine (cancel_mono (inv (nerveBase k))).1 ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (fibre_ι_comp q (nerveEquiv.symm i)).trans
        ((congrArg SSet.const hv.symm).trans (const_comp _ _).symm)))
  let j' : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ⟶
      (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) :=
    Subcomplex.lift (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι
      (range_le_fibre _ _ _ (by
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [fibre_ι_comp, const_comp]
        exact congrArg SSet.const hv))
  have : IsIso j := ⟨j', (cancel_mono (fibre q (nerveEquiv.symm i)).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Subcomplex.lift_ι _ _).trans (Category.id_comp _).symm))),
    (cancel_mono (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j' ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Subcomplex.lift_ι _ _).trans (Category.id_comp _).symm)))⟩
  have hj : fibreLift hLq i ≫ j = fibreUnit A := by
    refine (cancel_mono (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (fibreLift hLq i ≫ ·)
      (Subcomplex.lift_ι _ _)).trans ((fibreLift_ι hLq i).trans (Subcomplex.lift_ι _ _).symm))
  have : InnerFibration q :=
    (exists_fibre_localization (fun X {i} f => X.exists_isStronglyCocartesian f)
      (isStableVertical_verticalQuasiIso k) hLq hL).1.1
  have : Quasicategory (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) :=
    quasicategory_fibre q (nerveEquiv.symm i)
  exact hj ▸ isLocalizationAt_comp_of_isEquivalence hloc (isEquivalence_of_isIso j)

end DerivedGeometry.SimplicialModuleTuple

namespace DerivedGeometry.Prestack.point

open DerivedGeometry.SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- Complexes of modules as constant complexes of modules over the ground ring. -/
def groundComplexes :
    ChainComplex (ModuleCat.{u} k) ℤ ⥤ ModuleComplex (algebraRing (groundRing k)) :=
  constantComplexes (CommRingCat.of k)

/-- The modules over the ground ring given by the complexes of modules. -/
def pointModules :
    nerve (CochainComplex (ModuleCat.{u} k) ℤ) ⟶
      (fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k)) : SSet.{u + 1}) :=
  nerveMap ((ChainComplex.cochainComplexEquivalence (ModuleCat.{u} k)).inverse ⋙
    groundComplexes k ⋙ fibreResolution (groundRing k)) ≫ fibreUnit (groundRing k)

/-- The modules over the ground ring form an infinity-category. -/
theorem quasicategory_fibre_groundRing :
    Quasicategory
      (fibre (simplicialModuleFamilyProj k) (fibreVertex (groundRing k)) : SSet.{u + 1}) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  exact quasicategory_fibre _ _

omit [CommRing k] in
/-- The nerve of a composite of three functors, before a map. -/
theorem nerveMap_comp_comp {A B C D : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] [Category.{u} D] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) {X : SSet.{u + 1}}
    (t : nerve D ⟶ X) :
    nerveMap (F ⋙ G ⋙ H) ≫ t = nerveMap F ≫ nerveMap G ≫ nerveMap H ≫ t :=
  rfl

/-- **The modules over the ground ring are a localisation of the complexes of modules.** -/
theorem isLocalizationAt_pointModules :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} k)
      (ComplexShape.up ℤ))) (pointModules k) := by
  have := quasicategory_fibre_groundRing k
  have h₁ : IsLocalizationAt (nerveEdges (totalQuasiIsos (constantRing (CommRingCat.of k))))
      (nerveMap (fibreResolution (groundRing k)) ≫ fibreUnit (groundRing k)) :=
    isLocalizationAt_nerveMap_fibreResolution_comp (groundRing k)
      (isLocalizationAt_fibreUnit (groundRing k))
  have h₂ : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} k)
      (ComplexShape.down ℤ))) (nerveMap (groundComplexes k) ≫
        nerveMap (fibreResolution (groundRing k)) ≫ fibreUnit (groundRing k)) :=
    isLocalizationAt_nerveMap_constantComplexes_comp (CommRingCat.of k) h₁
  let E := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} k)
  rw [pointModules, nerveMap_comp_comp]
  refine isLocalizationAt_nerveMap_comp_of_zigzag h₂ E.inverse E.functor
    (fun X Y f (hf : QuasiIso f) => ?_)
    (fun X Y f hf => (quasiIso_cochainComplexEquivalence_functor_map_iff f).2 hf)
    (MA := 𝟭 _) (𝟙 _) E.counitIso.hom
    (fun _ => MorphismProperty.id_mem _ _) (fun K => ?_)
    (MB := 𝟭 _) (𝟙 _) E.unitIso.inv
    (fun _ => MorphismProperty.id_mem _ _) (fun K => ?_)
  · exact (quasiIso_cochainComplexEquivalence_functor_map_iff _).1
      ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (E.counitIso.app X) (E.counitIso.app Y)
        (E.counitIso.hom.naturality f).symm)).2 hf)
  · exact MorphismProperty.of_isIso (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
  · exact MorphismProperty.of_isIso (HomologicalComplex.quasiIso _ (ComplexShape.down ℤ)) _

/-- The free tuple on one point over the ground ring. -/
abbrev freeTuple : (base k).Fiber (singleBase (groundRing k)) :=
  freeObj PUnit.{u + 1} (groundRing k)

/-- The generator of the free tuple, in degree zero. -/
def freeGenerator (p : SimplexCategoryᵒᵖ) (r : k) : (degreeTerm (freeTuple k) 0).obj p :=
  ⟨(Finsupp.single PUnit.unit r : PUnit.{u + 1} →₀ k),
    (freeModule (CommAlgCat.of k k) PUnit.{u + 1}).single_mem
      (CommDGAlgCat.mem_degreeZeroDeg_zero r) (zero_add _)⟩

/-- The operators of the free tuple fix the generator. -/
theorem levelMap_freeTuple {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) (r : k) :
    (freeTuple k).1.levelMap (onlyPosition (freeTuple k)) θ (freeGenerator k p r).1 =
      (freeGenerator k q r).1 := by
  let φ : CommAlgCat.of k k ⟶ CommAlgCat.of k k := (groundRing k).map θ
  refine (MultilinearMap.extend_ofSemilinear (φ := (degreeZeroHom φ).hom)
    (M := fun _ : Fin 1 => (freeModule (CommAlgCat.of k k) PUnit.{u + 1}).toDGModule)
    (N := (freeModule (CommAlgCat.of k k) PUnit.{u + 1}).toDGModule)
    (ModuleTuple.fibre_id.{u} (0 : Fin 1)) (a := (0 : Fin 1)) _ (coefficientMap φ PUnit.{u + 1})
    (fun hx i => (degreeZeroHom φ).hom.map_mem (hx i))
    (fun r x => Finsupp.ext fun i => map_mul φ.hom r (DFunLike.coe (F := PUnit →₀ k) x i))
    (fun x => (congrArg (coefficientMap φ PUnit.{u + 1}) (freeModule_d _ x)).trans
      ((map_zero _).trans (freeModule_d _ _).symm)) _).trans ?_
  exact Finsupp.mapRange_single (hf := map_zero _)

/-- The free module of rank one, as a constant module, maps to the degree zero of the free
tuple. -/
def freeDegreeZero :
    (constantModules (CommRingCat.of k)).obj (ModuleCat.of k k) ⟶ degreeTerm (freeTuple k) 0 :=
  PresheafOfModules.homMk
    { app := fun p => AddCommGrpCat.ofHom (AddMonoidHom.mk' (freeGenerator k p)
        fun r r' => Subtype.ext (Finsupp.single_add PUnit.unit r r'))
      naturality := fun _ _ θ => AddCommGrpCat.ext fun r => Subtype.ext
        (levelMap_freeTuple k θ r).symm }
    fun _ r r' => Subtype.ext ((Finsupp.smul_single' r PUnit.unit r').symm)

/-- The free tuple has no elements outside degree zero. -/
theorem isZero_degreeTerm_freeTuple {m : ℤ} (hm : m ≠ 0) :
    Limits.IsZero (degreeTerm (freeTuple k) m) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  exact CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (show m - 0 ≠ 0 by simpa using hm) (x.2 i)

/-- A map from a complex in one degree that is invertible there is invertible when the target
vanishes elsewhere. -/
theorem isIso_mkHomFromSingle {V : Type*} [Category* V] [Limits.HasZeroMorphisms V]
    [Limits.HasZeroObject V] {ι : Type*} [DecidableEq ι] {c : ComplexShape ι}
    {K : HomologicalComplex V c} {j : ι} {A : V} (φ : A ⟶ K.X j) [IsIso φ]
    (hφ : ∀ i, c.Rel j i → φ ≫ K.d j i = 0) (hK : ∀ i, i ≠ j → Limits.IsZero (K.X i)) :
    IsIso (HomologicalComplex.mkHomFromSingle φ hφ) := by
  have : ∀ i, IsIso ((HomologicalComplex.mkHomFromSingle φ hφ).f i) := fun i => by
    by_cases hi : i = j
    · subst hi
      rw [HomologicalComplex.mkHomFromSingle_f]
      infer_instance
    · exact ⟨0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _,
        (hK i hi).eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The free module of rank one goes to a complex isomorphic to that of the free tuple. -/
theorem nonempty_iso_fibreComplex_freeTuple :
    Nonempty ((groundComplexes k).obj
        ((HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.down ℤ) 0).obj
          (ModuleCat.of k k)) ≅
      (fibreComplex (groundRing k)).obj (freeTuple k)) := by
  have : (constantModules (CommRingCat.of k)).Additive := additive_constantModules _
  let e := (HomologicalComplex.singleMapHomologicalComplex (constantModules (CommRingCat.of k))
    (ComplexShape.down ℤ) 0).app (ModuleCat.of (CommRingCat.of k) (CommRingCat.of k))
  let K := (fibreComplex (groundRing k)).obj (freeTuple k)
  have hz : IsIso (freeDegreeZero k) := by
    have : IsIso ((PresheafOfModules.toPresheaf _).map (freeDegreeZero k)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro p
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun r r' h => ?_, fun x => ⟨(show PUnit.{u + 1} →₀ k from x.1) PUnit.unit,
        Subtype.ext (Finsupp.ext fun i => ?_)⟩⟩
      · exact Finsupp.single_injective PUnit.unit (congrArg Subtype.val h)
      · exact Finsupp.single_eq_same
    exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf _)
  let φ : (HomologicalComplex.single
      (PresheafOfModules.{u} (algebraRing (groundRing k) ⋙ forget₂ CommRingCat RingCat))
      (ComplexShape.down ℤ) 0).obj
      ((constantModules (CommRingCat.of k)).obj (ModuleCat.of k k)) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (freeDegreeZero k) fun j (hj : j + 1 = 0) =>
      (isZero_degreeTerm_freeTuple k (by omega)).eq_of_tgt _ _
  exact ⟨e ≪≫ @asIso _ _ _ _ φ
    (@isIso_mkHomFromSingle _ _ _ _ _ _ _ _ _ _ _ hz _ fun m hm =>
      isZero_degreeTerm_freeTuple k hm)⟩

/-- **The free module of rank one goes to the free tuple on one point.** -/
theorem nonempty_iso_pointModules_free :
    Nonempty (hoObj ((pointModules k).app (op ⦋0⦌) (ComposableArrows.mk₀
        ((CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)))) ≅
      hoObj ((fibreUnit (groundRing k)).app (op ⦋0⦌) (nerveEquiv.symm (freeTuple k)))) := by
  have := quasicategory_fibre_groundRing k
  obtain ⟨e⟩ := nonempty_iso_fibreComplex_freeTuple k
  let E := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} k)
  let S := (CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
  let e' : E.inverse.obj S ≅
      (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of k k) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => if hn : n = 0 then
          eqToIso (by subst hn; rfl) ≪≫ (HomologicalComplex.singleObjXIsoOfEq
            (ComplexShape.down ℤ) 0 (ModuleCat.of k k) n hn).symm
        else Limits.IsZero.iso
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (-n) (by omega))
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 _ n hn))
      fun i j _ => by
        rw [HomologicalComplex.single_obj_d, Limits.comp_zero]
        exact (Limits.zero_comp).symm
  let G := fibreResolution (groundRing k)
  let f : G.obj ((groundComplexes k).obj (E.inverse.obj S)) ⟶ freeTuple k :=
    G.map ((groundComplexes k).map e'.hom ≫ e.hom) ≫ tupleCounit (freeTuple k)
  have hf : verticalQuasiIso k f.1 := by
    refine (verticalQuasiIso_iff_fibreComplex f).2 ?_
    rw [(fibreComplex (groundRing k)).map_comp, fibreComplex_map_tupleCounit]
    refine (totalQuasiIsos _).comp_mem _ _ ?_
      (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
    exact (verticalQuasiIso_iff_fibreComplex _).1 (verticalQuasiIso_fibreResolution_map
      (quasiIso_le_totalQuasiIsos _ (MorphismProperty.of_isIso _ _)))
  let d : Edge ((fibreUnit (groundRing k)).app (op ⦋0⦌) (nerveEquiv.symm
      (G.obj ((groundComplexes k).obj (E.inverse.obj S)))))
      ((fibreUnit (groundRing k)).app (op ⦋0⦌) (nerveEquiv.symm (freeTuple k))) :=
    (nerve.edgeMk f).map (fibreUnit (groundRing k))
  have : IsIso (Truncated.HomotopyCategory.homMk d.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk d).1
      ((isLocalizationAt_fibreUnit (groundRing k)).1 _ hf)
  let b : hoObj ((fibreUnit (groundRing k)).app (op ⦋0⦌) (nerveEquiv.symm
      (G.obj ((groundComplexes k).obj (E.inverse.obj S))))) ≅
      hoObj ((fibreUnit (groundRing k)).app (op ⦋0⦌) (nerveEquiv.symm (freeTuple k))) :=
    @asIso _ _ _ _ _ this
  have h : (pointModules k).app (op ⦋0⦌) (ComposableArrows.mk₀ S) =
      (fibreUnit (groundRing k)).app (op ⦋0⦌) (nerveEquiv.symm
        (G.obj ((groundComplexes k).obj (E.inverse.obj S)))) :=
    congrArg ((fibreUnit (groundRing k)).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  exact ⟨eqToIso (congrArg hoObj h) ≪≫ b⟩

end DerivedGeometry.Prestack.point

end

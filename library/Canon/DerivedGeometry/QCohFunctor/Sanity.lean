import Canon.DerivedGeometry.DGCategory.Continuous.Sanity
import Canon.DerivedGeometry.QCohFunctor
import Canon.DerivedGeometry.SheafModule.Sanity
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Equivalence
import Canon.Lemmas.DerivedGeometry.QCohUnderlying
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.CoherentNerveOpEdge

/-!
# Tests for the functor of quasi-coherent sheaves

* The objects of the DG category of a prestack are the sheaves on it, and a complex acts on them by
  the tensor product with its pullback.  On an affine prestack they are the modules over its
  algebra, and on a prestack without points the DG category is zero.
* The functor sends a prestack to this DG category and a map to the pullback along it.  So it
  inverts a map exactly when pullback is an equivalence.
* With the action of the complexes forgotten it is, up to natural equivalence, the functor that
  sends a prestack `Y` to `QCoh(Y)` and a map `f` to the pullback `f^*`.  This carries colimits of
  prestacks to limits.
-/

namespace DerivedGeometry.QCohFunctorSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SimplicialCategory (sHom homEquiv')

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-! ### The DG category of sheaves -/

/-- An object of the DG category over `{1, …, n}` as a family of sheaves: the pullbacks of `n`
complexes and, as the last one, the sheaf on which they act. -/
noncomputable abbrev family (Y : Prestack k) (n : ℕ) :
    (fibre (Prestack.sheafCategory Y).toBase (NMarked.pt n) : SSet.{u + 1}) ⟶
      fibre (Prestack.qcohProj Y) (NFin.pt (n + 1)) :=
  SheafModuleSanity.sheaves Y n

/-- The infinity-category underlying the DG category of sheaves on `Y` is `QCoh(Y)`. -/
theorem isEquivalence_family (Y : Prestack k) :
    IsEquivalence (family Y 0 :
      (Prestack.sheafCategory Y).underlying.carrier ⟶ (Prestack.QCoh Y : SSet.{u + 1})) :=
  SheafModuleSanity.isEquivalence_sheaves Y

/-- **A complex acts on a sheaf** by the tensor product with its pullback. -/
theorem action_eq_tensor (Y : Prestack k)
    {A : (fibre (Prestack.sheafCategory Y).toBase (NMarked.pt 1) : SSet.{u + 1}) ⟶
      fibre (Prestack.sheafCategory Y).toBase (NMarked.pt 0)}
    (hA : IsAssociatedFunctor (Prestack.sheafCategory Y).toBase (nerve.edgeMk
      (fun _ => .marked () : MarkedFin.of.{u + 1} (ι := Unit) 1 ⟶ MarkedFin.of 0)) A)
    {T : (fibre (Prestack.qcohProj Y) (NFin.pt 2) : SSet.{u + 1}) ⟶
      fibre (Prestack.qcohProj Y) (NFin.pt 1)}
    (hT : IsAssociatedFunctor (Prestack.qcohProj Y) (NFin.fold 2) T) :
    AreNaturallyEquivalent (A ≫ family Y 0) (family Y 1 ≫ T) :=
  SheafModuleSanity.action_eq_tensor Y hA hT

/-- **The sheaves on an affine prestack** are the modules over its dg algebra. -/
theorem isEquivalence_modules (R : (DGAlgebra k) _⦋0⦌) :
    IsEquivalence (family (Prestack.Spec ((toAnimated k).app _ R)) 0 ≫
      Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint R)) :=
  SheafModuleSanity.isEquivalence_modules R

/-- On a prestack without points the DG category of sheaves is zero. -/
theorem isEquivalence_toPoint_of_isEmpty {Y : Prestack k} (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    IsEquivalence
      (stdSimplex.isTerminalObj₀.from (Prestack.sheafCategory Y).underlying.carrier) := by
  have : IsIso (stdSimplex.isTerminalObj₀.from (Prestack.QCoh Y : SSet.{u + 1})) :=
    ⟨SSet.const (Prestack.zeroSheaf Y),
      SSet.hom_eq_of_subsingleton (Prestack.subsingleton_qcoh_of_isEmpty hY) _ _,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := (LinearSheaves.isStableCategory_qcoh Y).quasicategory
  exact (congrArg IsEquivalence (stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
    ((LinearSheaves.isEquivalence_functorModuleFamily Y).comp
      (isEquivalence_of_isIso (stdSimplex.isTerminalObj₀.from (Prestack.QCoh Y : SSet.{u + 1}))))

/-! ### The functor to DG categories -/

/-- A prestack, as an object of the opposite of the infinity-category of prestacks. -/
noncomputable abbrev object (Y : Prestack k) : (prestacks k).op _⦋0⦌ :=
  opObjEquiv.symm (CoherentNerve.objVertex Y)

/-- A map `X ⟶ Y` of prestacks, as an edge from `Y` to `X`. -/
noncomputable abbrev arrow {X Y : Prestack k} (f : X ⟶ Y) : (prestacks k).op _⦋1⦌ :=
  opObjEquiv.symm (CoherentNerve.nerveEdge f).edge

/-- The value of `QCoh` at `Y` is the DG category of sheaves on `Y`. -/
theorem obj_qcohFunctor (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}))
    (Y : Prestack k) :
    (qcohFunctor h).app _ (object Y) =
      CoherentNerve.objVertex (C := (CocompleteDGCategory.subcategory k).Obj)
        (Prestack.sheafCategory Y) :=
  (congrArg ((CoherentNerve.mapOfEnriched (sheafFunctor k)).app _)
    (show (CoherentNerve.opNerveIso (Prestack k)).inv.app _ (object Y) =
      CoherentNerve.objVertex (op Y) from rfl)).trans
    (CoherentNerve.map_app_objVertex (sheafFunctor k) (op Y))

/-- Pullback along a map of prestacks, as a linear functor. -/
noncomputable def linearPullback {X Y : Prestack k} (f : X ⟶ Y) :
    (Prestack.sheafCategory Y).total ⟶ (Prestack.sheafCategory X).total :=
  functorModule.map
    (Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
    (LinearSheaves.pullback_toPoint_comp f)

/-- It preserves small colimits. -/
theorem isMap_linearPullback {X Y : Prestack k} (f : X ⟶ Y) :
    DGCatContSanity.IsMap (C := Prestack.sheafCategory Y) (D := Prestack.sheafCategory X)
      (linearPullback f) := by
  have h := Prestack.range_sheafMaps_le X Y _ ⟨homEquiv' X Y f, rfl⟩
  rw [Prestack.sheafMaps_homEquiv'] at h
  exact (CocompleteDGCategory.homEquiv'_mem_mappingSpace_iff _).1 h

/-- `QCoh` sends a map `f` of prestacks to the pullback along it. -/
theorem edge_qcohFunctor (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1}))
    {X Y : Prestack k} (f : X ⟶ Y) :
    (qcohFunctor h).app _ (arrow f) =
      (DGCatContSanity.morphism (isMap_linearPullback f)).edge := by
  have e : (CoherentNerve.underlying (sheafFunctor k)).map f.op =
      DGCatContSanity.toHom (isMap_linearPullback f) :=
    (homEquiv' (C := (CocompleteDGCategory.subcategory k).Obj) _ _).injective
      ((CoherentNerve.map_app_homEquiv' (sheafFunctor k) f.op).symm.trans
        (Subtype.ext (Prestack.sheafMaps_homEquiv' f)))
  exact (CoherentNerve.opNerveIso_inv_mapOfEnriched_nerveEdge (sheafFunctor k) f).trans
    (congrArg (fun g => (CoherentNerve.nerveEdge g).edge) e)

/-- **`QCoh` inverts a map of prestacks** exactly when pullback along it is an equivalence. -/
theorem isInvertibleEdge_iff
    (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1})) {X Y : Prestack k}
    (f : X ⟶ Y) :
    IsInvertibleEdge ((Edge.mk' (arrow f)).map (qcohFunctor h)) ↔
      IsEquivalence (Prestack.underlyingPullback f) := by
  have e : ((Edge.mk' (arrow f)).map (qcohFunctor h)).edge =
      (DGCatContSanity.morphism (isMap_linearPullback f)).edge := edge_qcohFunctor h f
  exact (Iff.intro (isInvertibleEdge_of_edge_eq e) (isInvertibleEdge_of_edge_eq e.symm)).trans
    ((DGCatContSanity.isInvertibleEdge_morphism_iff (isMap_linearPullback f)).trans
      (LinearSheaves.isEquivalence_fibreMap_map_iff f))

/-! ### The underlying functor to infinity-categories -/

/-- The functor of sheaves and pullback, without reference to DG categories. -/
noncomputable def sheaves (k : Type u) [CommRing k] [Algebra ℚ k] :
    (prestacks k).op ⟶ CatInfty.{u + 1} :=
  (CoherentNerve.opNerveIso (Prestack k)).inv ≫ CoherentNerve.mapOfEnriched (sheavesFunctor k)

/-- It sends a prestack to its sheaves. -/
theorem obj_sheaves (Y : Prestack k) :
    (CatInfty.obj ((sheaves k).app _ (object Y))).obj = (Prestack.QCoh Y : SSet.{u + 1}) :=
  rfl

/-- On a map of prestacks, precomposition of sheaves is pullback. -/
theorem map_sheavesFunctor {X Y : Prestack k} (f : X ⟶ Y) :
    (((sheavesFunctor k).map (op Y) (op X)).app _ (homEquiv' X Y f)).1 =
      homEquiv' (Prestack.QCoh Y : SSet.{u + 1}) (Prestack.QCoh X : SSet.{u + 1})
        (Prestack.underlyingPullback f) := by
  apply Functor.functorHom_ext
  intro m g
  ext s
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.functorHom_ext
  intro m' g'
  ext y
  exact (pre_app_app (Prestack.dgPointsMap f) s.1.1.1 g' y).symm

/-- It sends a map `f` of prestacks to the pullback `f^*`. -/
theorem mapOf_sheaves {X Y : Prestack k} (f : X ⟶ Y) :
    ((CatInfty.mapOf ((sheaves k).app _ (arrow f))).hom :
        (Prestack.QCoh Y : SSet.{u + 1}) ⟶ (Prestack.QCoh X : SSet.{u + 1})) =
      Prestack.underlyingPullback f := by
  refine Eq.trans ?_ ((homEquiv' _ _).symm_apply_eq.2 (map_sheavesFunctor f))
  congr 1

/-- **`QCoh` without the action of the complexes** is the functor of sheaves and pullback. -/
theorem areNaturallyEquivalent_sheaves
    (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1})) :
    AreNaturallyEquivalent (qcohFunctor h ≫ DGCatCont.underlying k) (sheaves k) :=
  areNaturallyEquivalent_qcohFunctor_underlying h

/-- **It carries colimits of prestacks to limits of infinity-categories.** -/
theorem preservesSmallLimits_underlying
    (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1})) :
    InfinityCat.PreservesSmallLimits.{u + 1} (qcohFunctor h ≫ DGCatCont.underlying k) :=
  preservesSmallLimits_qcohFunctor_underlying h

end DerivedGeometry.QCohFunctorSanity

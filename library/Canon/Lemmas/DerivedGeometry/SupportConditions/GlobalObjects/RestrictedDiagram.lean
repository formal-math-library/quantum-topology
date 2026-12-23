import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges

/-!
# Diagrams of modules restricted to semifree models of their algebras

A diagram of modules over varying algebras restricts along maps to its algebras from a diagram of
semifree algebras.  A map of the pairs so obtained resolves to a derived base change when it lies
over a flat map and is a base change on homology.

## Main definitions and results

* `DerivedGeometry.DGModulePair.restrictDiagram`, with `restrictDiagram_toAlgebra`;
* `DerivedGeometry.DGModulePair.quasiIsomorphisms_baseChangeLift_resolution`.
-/

universe u v w

open CategoryTheory

namespace DerivedGeometry.DGModulePair

variable {k : Type u} [CommRing k]

section Diagram

variable {J : Type v} [Category.{w} J] (R : J ⥤ SemifreeAlgebraMaps k)
  (F : J ⥤ DGModuleOver.{u} k) (η : ∀ j, (R.obj j).1.obj ⟶ (F.obj j).alg)
  (hη : ∀ {a b : J} (f : a ⟶ b), (R.map f).hom.hom ≫ η b = η a ≫ (F.map f).algHom)

/-- **The diagram of pairs** with the modules restricted along the maps of algebras. -/
def restrictDiagram : J ⥤ DGModulePair k where
  obj j := ⟨R.obj j, (F.obj j).module.restrictScalars (η j)⟩
  map {a b} f := DGModuleOver.homMk (R.map f).hom.hom
    (AddMonoidHom.mk' (F.map f).apply (F.map f).apply_add)
    (fun r x => ((F.map f).apply_smul ((η a).toAlgHom r) x).trans (congrArg (· • (F.map f).apply x)
      (congrArg (fun φ : (R.obj a).1.obj ⟶ (F.obj b).alg => φ.toAlgHom r) (hη f).symm)))
    (fun hx => (F.map f).apply_mem hx) (F.map f).apply_d
  map_id j := DGModuleOver.hom_ext
    (congrArg (fun φ : R.obj j ⟶ R.obj j => φ.hom.hom) (R.map_id j))
    fun x => congrArg (fun φ : F.obj j ⟶ F.obj j => φ.apply x) (F.map_id j)
  map_comp {a _ c} f g := DGModuleOver.hom_ext
    (congrArg (fun φ : R.obj a ⟶ R.obj c => φ.hom.hom) (R.map_comp f g))
    fun x => congrArg (fun φ : F.obj a ⟶ F.obj c => φ.apply x) (F.map_comp f g)

/-- The diagram lies over the semifree algebras. -/
theorem restrictDiagram_toAlgebra : restrictDiagram R F η hη ⋙ toAlgebra k = R :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The map of modules of the diagram is that of the given one. -/
theorem restrictDiagram_map_apply {a b : J} (f : a ⟶ b) (x : (F.obj a).module.carrier) :
    DGModuleOver.Hom.apply ((restrictDiagram R F η hη).map f) x = (F.map f).apply x :=
  rfl

end Diagram

variable [Algebra ℚ k] {X Y : DGModulePair k}

set_option synthInstance.maxHeartbeats 100000 in
/-- **A map over a flat map of algebras which is a base change on homology resolves to a derived
base change.** -/
theorem quasiIsomorphisms_baseChangeLift_resolution (f : X ⟶ Y)
    (hf : CommDGAlgCat.IsFlatMap
      (InducedCategory.homMk (DGModuleOver.Hom.algHom f) : X.alg.1 ⟶ Y.alg.1))
    (h : ∀ n, (DGModule.homologyMapAlong (M := X.module) (N := Y.module)
      (InducedCategory.homMk (DGModuleOver.Hom.algHom f) : X.alg.1 ⟶ Y.alg.1)
      (DGModuleOver.Hom.map f) n).IsSemilinearBaseChange) :
    DGModule.quasiIsomorphisms _ (DGModule.baseChangeLift _ ((resolution k).map f).map) := by
  let φ : X.alg.1 ⟶ Y.alg.1 := InducedCategory.homMk (DGModuleOver.Hom.algHom f)
  let F := (resolution k).map f
  refine (SemifreePair.isCoCartesianEdge_edge_proj_iff F).1
    ((SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange F hf).2 fun n => ?_)
  let rX : (DGModule.Resolution.total X.module).toDGModule ⟶ X.module :=
    DGModule.ofRestrictId (DGModuleOver.resolutionMap X.toDGModuleOver).map
  let rY : (DGModule.Resolution.total Y.module).toDGModule ⟶ Y.module :=
    DGModule.ofRestrictId (DGModuleOver.resolutionMap Y.toDGModuleOver).map
  have hbX := (DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree rX).1
    (DGModuleOver.isAcyclicSurjection_resolutionMap X.toDGModuleOver).quasiIsomorphisms n
  have hbY := (DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree rY).1
    (DGModuleOver.isAcyclicSurjection_resolutionMap Y.toDGModuleOver).quasiIsomorphisms n
  let μX := AddEquiv.ofBijective (DGModule.homologyMapDegree rX n).toAddMonoidHom hbX
  let μY := AddEquiv.ofBijective (DGModule.homologyMapDegree rY n).toAddMonoidHom hbY
  have hnat : ∀ c, DGModule.homologyMapDegree rY n
      (DGModule.homologyMapAlong φ (DGModuleOver.Hom.map F) n c) =
        DGModule.homologyMapAlong φ (DGModuleOver.Hom.map f) n
          (DGModule.homologyMapDegree rX n c) := fun c => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg
      (fun g : ((DGModuleOver.resolution k).obj X.toDGModuleOver).toDGModuleOver ⟶
        Y.toDGModuleOver => g.apply x.1) (DGModuleOver.resolutionMap_naturality f)))
  refine (h n).of_equiv _ (RingHom.id _) (RingHom.id _) μX.symm.toAddMonoidHom
    μY.symm.toAddMonoidHom Function.surjective_id μX.symm.surjective μY.symm.bijective
    (fun _ => rfl) (fun r m => ?_) (fun s y => ?_) fun m => ?_
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨c, rfl⟩ := μX.surjective m
    refine μX.symm_apply_eq.2 ?_
    refine Eq.trans ?_ (congrArg (fun z => μX (CommDGAlgCat.toZeroHomology X.alg.1 a • z))
      (μX.symm_apply_apply c).symm)
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (rX.toLinearMap.map_smul a.1 z.1).symm)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨c, rfl⟩ := μY.surjective y
    refine μY.symm_apply_eq.2 ?_
    refine Eq.trans ?_ (congrArg (fun z => μY (CommDGAlgCat.toZeroHomology Y.alg.1 a • z))
      (μY.symm_apply_apply c).symm)
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (rY.toLinearMap.map_smul a.1 z.1).symm)
  · refine μY.injective ((μY.apply_symm_apply _).trans ?_)
    exact (congrArg _ (μX.apply_symm_apply m).symm).trans (hnat (μX.symm m)).symm

end DerivedGeometry.DGModulePair

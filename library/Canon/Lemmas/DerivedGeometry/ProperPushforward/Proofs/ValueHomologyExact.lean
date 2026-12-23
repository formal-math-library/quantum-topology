import Canon.Bridge.Proofs.DerivedGeometry.ModuleHomologyShift
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.ProperPushforward.ValueHomology
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits

/-!
# Homology of sheaves at a point and homology of their values

The modules of homology in degree zero at a dg point are those of the values there, naturally in
the sheaf.  So they are a homological functor whenever the value keeps zero objects and pushouts.

## Main results

* `DerivedGeometry.Prestack.valueHomologyIso`: the comparison;
* `DerivedGeometry.Prestack.isHomological_valueHomology`: the homology at a point is homological;
* `DerivedGeometry.Prestack.isZero_valueHomology_shift_iff`: its values at shifts.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityFoundations CategoryTheory.Pretriangulated

noncomputable section

namespace DerivedGeometry

namespace SemifreePair

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The homology of a pair over a given algebra, over its ring. -/
def pairHomologyIso {P : SemifreePair k} {M : SemifreeModule R.1.obj} (h : P = ⟨R, M⟩)
    (hr : CommAlgCat.of k R.1.zeroHomology = P.ringHomology.ring) :
    (ModuleCat.restrictScalars (eqToHom hr).hom.toRingHom).obj P.ringHomology.module ≅
      ModuleCat.of R.1.zeroHomology (M.toDGModule.homology 0) := by
  subst h
  exact LinearEquiv.toModuleIso
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The comparison of the homology of pairs turns maps over the identity into their action on
homology. -/
theorem pairHomologyIso_naturality {P Q : SemifreePair k} {M N : SemifreeModule R.1.obj}
    (h : P = ⟨R, M⟩) (h' : Q = ⟨R, N⟩) (hr : CommAlgCat.of k R.1.zeroHomology = P.ringHomology.ring)
    (hr' : CommAlgCat.of k R.1.zeroHomology = Q.ringHomology.ring) (f : P ⟶ Q)
    (g : M.toDGModule ⟶ N.toDGModule) (hfg : Arrow.mk f = Arrow.mk (ofHom g))
    (m : P.ringHomology.module) :
    (pairHomologyIso h' hr').hom ((ringHomologyMap f).map m) =
      DGModule.homologyMap g ((pairHomologyIso h hr).hom m) := by
  subst h h'
  obtain rfl : f = ofHom g := Arrow.mk_injective _ _ hfg
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective m
  rfl

/-- The comparison of the homology of pairs turns a map under the ring of a given algebra into its
action on homology. -/
theorem restrictModule_map_pairHomologyIso {P Q : SemifreePair k} {M N : SemifreeModule R.1.obj}
    (h : P = ⟨R, M⟩) (h' : Q = ⟨R, N⟩) (hr : CommAlgCat.of k R.1.zeroHomology = P.ringHomology.ring)
    (hr' : CommAlgCat.of k R.1.zeroHomology = Q.ringHomology.ring) (f : P ⟶ Q)
    (g : M.toDGModule ⟶ N.toDGModule) (hfg : Arrow.mk f = Arrow.mk (ofHom g))
    {E E' : RingModule k} {a : CommAlgCat.of k R.1.zeroHomology ⟶ E.ring}
    {a' : CommAlgCat.of k R.1.zeroHomology ⟶ E'.ring} {u : E ⟶ E'} (w : a ≫ u.ring = a')
    (hE : E = P.ringHomology) (hE' : E' = Q.ringHomology) (hu : HEq u (ringHomologyMap f))
    (ha : HEq a (eqToHom hr)) (ha' : HEq a' (eqToHom hr'))
    {i : (RingModule.restrictModule _).obj (StructuredArrow.mk (T := RingModule.ringFunctor) a) ≅
      ModuleCat.of R.1.zeroHomology (M.toDGModule.homology 0)}
    {j : (RingModule.restrictModule _).obj (StructuredArrow.mk (T := RingModule.ringFunctor) a') ≅
      ModuleCat.of R.1.zeroHomology (N.toDGModule.homology 0)}
    (hi : HEq i (pairHomologyIso h hr)) (hj : HEq j (pairHomologyIso h' hr')) :
    (RingModule.restrictModule _).map (StructuredArrow.homMk u w) ≫ j.hom =
      i.hom ≫ ModuleCat.ofHom (DGModule.homologyMap g) := by
  subst hE hE'
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq ha'
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hj
  exact ModuleCat.hom_ext (LinearMap.ext (pairHomologyIso_naturality h h' hr hr' f g hfg))

/-- The vertex of a pair is that of its module. -/
theorem toSingle_val_eq_moduleObject (M : SemifreeModule R.1.obj) :
    ((toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨R, M⟩ : SemifreePair k))).1 =
      (moduleCategoryIncl R).app _ (moduleObject R M) := by
  let e := chainMapEdge (R := R) (DGModule.homCycleOfHom (𝟙 M.toDGModule))
  refine (congrArg Subtype.val (δ_one_edgeOne (ofHom (𝟙 M.toDGModule)))).symm.trans ?_
  refine Eq.trans ?_ (congrArg ((moduleCategoryIncl R).app _) e.src_eq)
  refine Eq.trans ?_ (SSet.δ_naturality_apply (moduleCategoryIncl R) (n := 0) 1 e.edge).symm
  exact congrArg ((moduleFamily k).δ 1) (edge_ofHom (𝟙 M.toDGModule))

end SemifreePair

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- The value as single module of a sheaf at a point is the pair of its module. -/
theorem ofVertex_qcohSingle (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    SemifreePair.ofVertex ((qcohSingle Y).app _ (y, v)) =
      ⟨R, moduleOf R ((pointValue hR).app _ v)⟩ := by
  refine SemifreePair.toSingle_vertex_injective ((SemifreePair.toSingle_ofVertex _).trans
    (Subtype.ext ?_))
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hR).app _ v)
  have h := congrArg (fun g => g.app (op ⦋0⦌) v) (pointValue_incl hR)
  change (moduleCategoryIncl R).app _ ((pointValue hR).app _ v) =
    (qcohFamily Y).app _ ((SSet.const y : (QCoh Y : SSet.{u + 1}) ⟶ _).app _ v, v) at h
  rw [const_app_zero, hM] at h
  rw [hM, moduleOf_moduleObject, SemifreePair.toSingle_val_eq_moduleObject]
  exact h.symm

/-- The comparison at a sheaf: the homology at the point and that of the module of the value. -/
def valueHomologyObjIso (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (valueHomology hR).obj (HomotopyCategory.mk v) ≅
      ModuleCat.of R.1.zeroHomology
        ((moduleOf R ((pointValue hR).app _ v)).toDGModule.homology 0) :=
  SemifreePair.pairHomologyIso (ofVertex_qcohSingle hR v)
    (sheafHomology_ring hR (HomotopyCategory.mk v)).symm

/-- The homology of the module of a value is its homology on the homotopy category. -/
theorem moduleHomologyHo_obj_mk (x : (moduleCategory R) _⦋0⦌) :
    (moduleHomologyHo R).obj (SSet.hoObj x) =
      ModuleCat.of R.1.zeroHomology ((moduleOf R x).toDGModule.homology 0) := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨h₀, -, -⟩ := exists_homEquiv_eq
    ((chainMapEdge (R := R) (DGModule.homCycleOfHom (𝟙 M.toDGModule))).map (moduleHomology R))
    (moduleHomology_chainMapEdge (DGModule.homCycleOfHom (𝟙 M.toDGModule)))
  rw [moduleOf_moduleObject]
  exact h₀

/-- The class of an edge between modules acts on homology by its chain map. -/
theorem moduleHomologyHo_map_homMk {a b : (moduleCategory R) _⦋0⦌} (e : SSet.Edge a b) :
    ∃ g : (moduleOf R a).toDGModule ⟶ (moduleOf R b).toDGModule,
      (moduleCategoryIncl R).app _ e.edge = SemifreePair.edge (SemifreePair.ofHom g) ∧
      (moduleHomologyHo R).map (HomotopyCategory.homMk e.toTruncated) ≫
          eqToHom (moduleHomologyHo_obj_mk b) =
        eqToHom (moduleHomologyHo_obj_mk a) ≫ ModuleCat.ofHom (DGModule.homologyMap g) := by
  obtain ⟨P, hP, rfl⟩ : ∃ P, moduleOf R a = P ∧ a = moduleObject R P := by
    obtain ⟨P, rfl⟩ := exists_eq_moduleObject a
    exact ⟨P, moduleOf_moduleObject P, rfl⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q, moduleOf R b = Q ∧ b = moduleObject R Q := by
    obtain ⟨Q, rfl⟩ := exists_eq_moduleObject b
    exact ⟨Q, moduleOf_moduleObject Q, rfl⟩
  obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq e
  obtain ⟨g₀, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨hx, hy, hmap⟩ := exists_homEquiv_eq
    ((chainMapEdge (R := R) (DGModule.homCycleOfHom g₀)).map (moduleHomology R))
    (moduleHomology_chainMapEdge (DGModule.homCycleOfHom g₀))
  have key : ∀ (P' Q' : SemifreeModule R.1.obj), P' = P → Q' = Q →
      ∀ (ha : (moduleHomologyHo R).obj (SSet.hoObj (moduleObject R P)) =
          ModuleCat.of R.1.zeroHomology (P'.toDGModule.homology 0))
        (hb : (moduleHomologyHo R).obj (SSet.hoObj (moduleObject R Q)) =
          ModuleCat.of R.1.zeroHomology (Q'.toDGModule.homology 0)),
      ∃ g : P'.toDGModule ⟶ Q'.toDGModule,
        (moduleCategoryIncl R).app _ (chainMapEdge (R := R) (DGModule.homCycleOfHom g₀)).edge =
            SemifreePair.edge (SemifreePair.ofHom g) ∧
          (moduleHomologyHo R).map (HomotopyCategory.homMk
              (chainMapEdge (R := R) (DGModule.homCycleOfHom g₀)).toTruncated) ≫ eqToHom hb =
            eqToHom ha ≫ ModuleCat.ofHom (DGModule.homologyMap g) := by
    rintro P' Q' rfl rfl ha hb
    exact ⟨g₀, (SemifreePair.edge_ofHom g₀).symm, hmap⟩
  exact key _ _ hP hQ _ _

/-- The value of an edge of sheaves at a point is the edge of the values as modules. -/
theorem qcohSingle_app_edge {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    ((qcohSingle Y).app _ ((SSet.Edge.id y).edge, e.edge)).1 =
      (moduleCategoryIncl R).app _ (e.map (pointValue hR)).edge := by
  refine Eq.trans ?_ (congrArg (fun g => g.app (op ⦋1⦌) e.edge) (pointValue_incl hR)).symm
  refine congrArg ((qcohFamily Y).app _) (Prod.ext ?_ rfl)
  exact (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (dgPoints Y : SSet.{u + 1}).map r.op y)
    (Subsingleton.elim _ _))

/-- The class of an edge of sheaves acts on the homology at a point by the chain map of its value.
-/
theorem valueHomology_map_homMk {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (g : (moduleOf R ((Prestack.pointValue hR).app _ v)).toDGModule ⟶
      (moduleOf R ((Prestack.pointValue hR).app _ w)).toDGModule)
    (hg : (moduleCategoryIncl R).app _ (e.map (Prestack.pointValue hR)).edge =
      SemifreePair.edge (SemifreePair.ofHom g)) :
    (valueHomology hR).map (HomotopyCategory.homMk e.toTruncated) ≫
        (valueHomologyObjIso hR w).hom =
      (valueHomologyObjIso hR v).hom ≫ ModuleCat.ofHom (DGModule.homologyMap g) := by
  let t : SSet.Edge ((qcohSingle Y).app _ (y, v)) ((qcohSingle Y).app _ (y, w)) :=
    SSet.Edge.mk ((qcohSingle Y).app _ ((SSet.Edge.id y).edge, e.edge))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext (SSet.Edge.id y).src_eq e.src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext (SSet.Edge.id y).tgt_eq e.tgt_eq)))
  have hfg := SemifreePair.arrowMk_edgeMap t (SemifreePair.ofHom g)
    (hg.symm.trans (qcohSingle_app_edge hR e).symm)
  have hm : (homologyAt Y y).map (HomotopyCategory.homMk e.toTruncated) =
      SemifreePair.ringHomologyMap (SemifreePair.edgeMap t) := by
    refine Eq.trans ?_ (sheafHomology_map_homMk Y (SSet.Edge.id y) e t rfl)
    exact congrArg
      (fun c => (sheafHomology Y).map (Prod.mkHom c (HomotopyCategory.homMk e.toTruncated)))
      (HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})) y).symm
  exact SemifreePair.restrictModule_map_pairHomologyIso (ofVertex_qcohSingle hR v)
    (ofVertex_qcohSingle hR w) (sheafHomology_ring hR (HomotopyCategory.mk v)).symm
    (sheafHomology_ring hR (HomotopyCategory.mk w)).symm (SemifreePair.edgeMap t) g hfg
    (E := (homologyAt Y y).obj (HomotopyCategory.mk v))
    (E' := (homologyAt Y y).obj (HomotopyCategory.mk w))
    (homologyAt_map_ring hR (HomotopyCategory.homMk e.toTruncated)) rfl rfl (heq_of_eq hm)
    HEq.rfl HEq.rfl (i := valueHomologyObjIso hR v) (j := valueHomologyObjIso hR w) HEq.rfl HEq.rfl

/-- The comparison with the homology of the values commutes with edges of sheaves. -/
theorem valueHomologyObjIso_naturality {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    (valueHomology hR).map (HomotopyCategory.homMk e.toTruncated) ≫
        (valueHomologyObjIso hR w).hom ≫
          eqToHom (moduleHomologyHo_obj_mk ((pointValue hR).app _ w)).symm =
      ((valueHomologyObjIso hR v).hom ≫
          eqToHom (moduleHomologyHo_obj_mk ((pointValue hR).app _ v)).symm) ≫
        (moduleHomologyHo R).map (HomotopyCategory.homMk (e.map (pointValue hR)).toTruncated) := by
  obtain ⟨g, hg, hmap⟩ := moduleHomologyHo_map_homMk (e.map (pointValue hR))
  rw [← Category.assoc, valueHomology_map_homMk hR e g hg, Category.assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (eqToHom (moduleHomologyHo_obj_mk ((pointValue hR).app _ v))),
    ← Category.assoc, ← hmap]
  simp

/-- The class of the image of an edge is the image of its class. -/
theorem mapHomotopyCategory_pointValue_homMk {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge v w) :
    (SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map (pointValue hR))).map
        (HomotopyCategory.homMk e.toTruncated) =
      HomotopyCategory.homMk (e.map (pointValue hR)).toTruncated :=
  SSet.Truncated.mapHomotopyCategory_homMk _ _

/-- The homology at a point is that of the values, as a natural isomorphism. -/
def valueHomologyIso :
    valueHomology hR ≅
      SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map (pointValue hR)) ⋙
        moduleHomologyHo R :=
  HomotopyCategory.mkNatIso
    (fun v => valueHomologyObjIso hR v ≪≫
      eqToIso (moduleHomologyHo_obj_mk ((pointValue hR).app _ v)).symm)
    (fun v w e => by
      have h := (valueHomologyObjIso_naturality hR
        (SSet.Edge.ofTruncated (X := (QCoh Y : SSet.{u + 1})) e)).trans
        (congrArg (fun z => ((valueHomologyObjIso hR v).hom ≫
            eqToHom (moduleHomologyHo_obj_mk ((pointValue hR).app _ v)).symm) ≫
            (moduleHomologyHo R).map z)
          (mapHomotopyCategory_pointValue_homMk hR
            (SSet.Edge.ofTruncated (X := (QCoh Y : SSet.{u + 1})) e)).symm)
      exact h)

/-- The value at a point keeps small colimits. -/
theorem preservesSmallColimits_pointValue : SSet.PreservesSmallColimits.{u} (pointValue hR) := by
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (e : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj v)),
      e ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = pointValue hR ≫ moduleCategoryIncl R →
        SSet.PreservesSmallColimits.{u} e → SSet.PreservesSmallColimits.{u} (pointValue hR) := by
    rintro v rfl e he hi
    exact (cancel_mono (moduleCategoryIncl R)).1 he ▸ hi
  refine key _ hR _ ?_ (preservesSmallColimits_underlyingEvaluation Y y)
  rw [pointValue_incl, underlyingEvaluation, SSet.Subcomplex.lift_ι_assoc, Category.assoc]
  refine (congrArg ((QCoh Y).ι ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  ext d z
  rfl

section Homological

variable [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]

/-- The homology at a point, as additive groups. -/
abbrev valueHomologyGroup :
    SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ AddCommGrpCat.{u} :=
  valueHomology hR ⋙ forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u}

/-- The homology at a point as additive groups is that of the values. -/
def valueHomologyGroupIso :
    ((SSet.hoFunctor.map (pointValue hR)).toFunctor ⋙ moduleHomologyHo R) ⋙
        forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u} ≅ valueHomologyGroup hR :=
  Functor.isoWhiskerRight (valueHomologyIso hR).symm
    (forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u})

/-- The homology at a point is a homological functor. -/
theorem isHomological_valueHomology
    [Limits.HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
    [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    (φ : InfinityFoundations.SuspensionIso (QCoh Y : SSet.{u + 1})
      (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
    (hC : SSet.IsStableCategory (QCoh Y : SSet.{u + 1}))
    (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
      T ∈ distTriang _ ↔ InfinityFoundations.IsCofiberTriangle φ T) :
    (valueHomologyGroup hR).IsHomological := by
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  have hM := isStableCategory_moduleCategory R
  have hG := preservesSmallColimits_pointValue hR
  have := isHomological_moduleHomologyHo hdist (pointValue hR)
    ((preservesSmallColimits_iff _).1 hG _ fun _ => inferInstance)
    (fun v hv => isZeroVertex_app_of_preservesSmallColimits hG hM.exists_zero hv) hC.exists_zero
  exact Functor.IsHomological.of_iso (valueHomologyGroupIso hR)

/-- The homology at a point of a shift vanishes exactly when the value has none in the opposite
degree. -/
theorem isZero_valueHomology_shift_iff
    (φ : InfinityFoundations.SuspensionIso (QCoh Y : SSet.{u + 1})
      (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
    (hC : SSet.IsStableCategory (QCoh Y : SSet.{u + 1}))
    (X : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (n : ℤ) :
    Limits.IsZero ((valueHomologyGroup hR).obj (X⟦n⟧)) ↔
      (moduleOf R ((pointValue hR).app _ X.as.as)).toDGModule.HomologyVanishes (-n) := by
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  have hG := preservesSmallColimits_pointValue hR
  refine Iff.trans ?_ (isZero_moduleHomologyHo_shift_iff φ hC (pointValue hR)
    ((preservesSmallColimits_iff _).1 hG _ fun _ => inferInstance)
    (fun v hv => isZeroVertex_app_of_preservesSmallColimits hG
      (isStableCategory_moduleCategory R).exists_zero hv) X n)
  exact ((valueHomologyGroupIso hR).app (X⟦n⟧)).symm.isZero_iff

end Homological

end Prestack

end DerivedGeometry

end

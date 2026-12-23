import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges

/-!
# Homology in degree zero at a dg point, as modules

At a dg point over a semifree algebra `R` the values of sheaves have as homology in degree zero
modules over `H₀(R)`, and a map of sheaves acts on it linearly.

## Main definitions and results

* `DerivedGeometry.RingModule.restrictModule A`: restriction along given maps from `A`;
* `DerivedGeometry.Prestack.sheafHomology_ring`: the ring at a point is that of its algebra;
* `DerivedGeometry.Prestack.valueHomology`: the functor of modules at a point.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace RingModule

/-- Algebras with modules under `A`, as modules over `A`. -/
def restrictModule (A : CommAlgCat.{u} k) :
    StructuredArrow A (ringFunctor (k := k)) ⥤ ModuleCat.{u} A where
  obj P := (ModuleCat.restrictScalars P.hom.hom.toRingHom).obj P.right.module
  map {P Q} f := ModuleCat.ofHom
    (X := ((ModuleCat.restrictScalars P.hom.hom.toRingHom).obj P.right.module : ModuleCat A))
    (Y := ((ModuleCat.restrictScalars Q.hom.hom.toRingHom).obj Q.right.module : ModuleCat A))
    { toFun := fun m => f.right.map m
      map_add' := fun _ _ => map_add f.right.map _ _
      map_smul' := fun a m => (f.right.map_smul (P.hom.hom a) m).trans
        (congrArg (fun b => b • f.right.map m)
          (congrArg (fun g : A ⟶ Q.right.ring => g.hom a) (StructuredArrow.w f))) }
  map_id _ := rfl
  map_comp _ _ := rfl

end RingModule

namespace SemifreePair

/-- The algebra of the vertex of a pair. -/
theorem moduleFamilyToAlgebra_toSingle (X : SemifreePair k) :
    (moduleFamilyToAlgebra k).app _ ((toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ X)).1 =
      algebraVertex X.alg := by
  have h : (singleModules k : SSet.{u + 1}).δ 1 (edgeOne (𝟙 X)) =
      (toSingle k).app (op ⦋0⦌) (ComposableArrows.mk₀ X) := δ_one_edgeOne _
  rw [← h]
  exact (SSet.δ_naturality_apply (moduleFamilyToAlgebra k) (n := 0) 1 _).trans
    ((congrArg _ (Prestack.moduleFamilyToAlgebra_edge (𝟙 X))).trans (algebraEdge _).src_eq)

/-- The algebra of the pair of a vertex. -/
theorem alg_ofVertex {v : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : (moduleFamilyToAlgebra k).app _ v.1 = algebraVertex R) : (ofVertex v).alg = R :=
  congrArg (fun s : (DGAlgebra k) _⦋0⦌ => simplexAlgebra s (0 : Fin 1))
    ((moduleFamilyToAlgebra_toSingle (ofVertex v)).symm.trans
      ((congrArg (fun w : (singleModules k : SSet.{u + 1}) _⦋0⦌ =>
        (moduleFamilyToAlgebra k).app _ w.1) (toSingle_ofVertex v)).trans h))

/-- An edge over a degenerate edge of algebras is the identity on the rings. -/
theorem ring_ringHomologyMap_edgeMap {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge a b) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (he : (moduleFamilyToAlgebra k).app _ e.edge.1 = (DGAlgebra k).σ 0 (algebraVertex R))
    (ha : (ofVertex a).alg = R) (hb : (ofVertex b).alg = R) :
    (ringHomologyMap (edgeMap e)).ring =
      eqToHom (show (ofVertex a).ringHomology.ring = (ofVertex b).ringHomology.ring by
        show CommAlgCat.of k _ = CommAlgCat.of k _
        rw [ha, hb]) := by
  have hid : (ringHomologyMap (edgeMap (SSet.Edge.id a))).ring = 𝟙 _ :=
    congrArg RingModule.Hom.ring (ringHomologyMap_edgeMap_id a)
  have hid' : (moduleFamilyToAlgebra k).app _ (edge (edgeMap (SSet.Edge.id a))) =
      (DGAlgebra k).σ 0 (algebraVertex R) := by
    rw [edge_edgeMap]
    refine (SSet.σ_naturality_apply (moduleFamilyToAlgebra k) 0 a.1).trans (congrArg _ ?_)
    rw [← ha]
    exact (congrArg (fun w : (singleModules k : SSet.{u + 1}) _⦋0⦌ =>
      (moduleFamilyToAlgebra k).app _ w.1) (toSingle_ofVertex a)).symm.trans
        (moduleFamilyToAlgebra_toSingle _)
  revert ha hb he hid hid'
  generalize edgeMap e = f, edge_edgeMap e = hf
  generalize edgeMap (SSet.Edge.id a) = g
  revert hf
  generalize ofVertex a = P at f g ⊢
  generalize ofVertex b = Q at f ⊢
  rintro hf he ha hb hid hid'
  obtain ⟨A, M⟩ := P
  obtain ⟨B, N⟩ := Q
  change A = R at ha
  subst ha
  change B = A at hb
  subst hb
  have h : (algebraEdge (algMap f)).edge = (algebraEdge (algMap g)).edge :=
    (Prestack.moduleFamilyToAlgebra_edge f).symm.trans
      ((congrArg (fun w => (moduleFamilyToAlgebra k).app _ w) hf).trans
        (he.trans (hid'.symm.trans (Prestack.moduleFamilyToAlgebra_edge g))))
  have h' : algMap f = algMap g := by
    rw [← simplexMap_algebraEdge (algMap f), ← simplexMap_algebraEdge (algMap g)]
    congr 1
  exact (congrArg (fun φ => CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ)) h').trans hid

end SemifreePair

namespace Prestack

variable [Algebra ℚ k]

/-- The values at a point have its algebra. -/
theorem qcohSingle_algebra (Y : Prestack k) :
    qcohSingle Y ≫ (singleModules k).ι ≫ moduleFamilyToAlgebra k =
      fst _ _ ≫ dgPoints.algebra Y := by
  rw [qcohSingle_ι_assoc]
  have h : qcohFamily Y ≫ moduleFamilyProj k =
      fst _ _ ≫ MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :=
    MarkedPair.sectionFamily_comp
  have h' := h =≫ fst _ _
  rw [Category.assoc, moduleFamilyProj, lift_fst] at h'
  refine h'.trans ?_
  simp [MarkedPair.baseAt]

variable {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The functor of the homology at a dg point. -/
abbrev homologyAt (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  Prod.sectR (HomotopyCategory.mk y) _ ⋙ sheafHomology Y

variable (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

include hR in
/-- The ring of the homology at a point is `H₀` of its algebra. -/
theorem sheafHomology_ring (F : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory) :
    ((homologyAt Y y).obj F).ring = CommAlgCat.of k R.1.zeroHomology := by
  obtain ⟨F, rfl⟩ := HomotopyCategory.mk_surjective F
  show CommAlgCat.of k (SemifreePair.ofVertex ((qcohSingle Y).app _ (y, F))).alg.1.zeroHomology = _
  exact congrArg (fun A : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k A.1.zeroHomology)
    (SemifreePair.alg_ofVertex (((congrArg (fun g => g.app (op ⦋0⦌) (y, F))
      (qcohSingle_algebra Y))).trans hR))

include hR in
/-- A map of sheaves acts as the identity on the ring at a point. -/
theorem homologyAt_map_ring {F F' : ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
    (φ : F ⟶ F') :
    eqToHom (sheafHomology_ring hR F).symm ≫ ((homologyAt Y y).map φ).ring =
      eqToHom (sheafHomology_ring hR F').symm := by
  let η : (Functor.const _).obj (CommAlgCat.of k R.1.zeroHomology) ⟶
      homologyAt Y y ⋙ RingModule.ringFunctor :=
    HomotopyCategory.mkNatTrans (fun F => eqToHom (sheafHomology_ring hR (.mk F)).symm)
      (fun a b e => by
        let e' : SSet.Edge (X := (QCoh Y : SSet.{u + 1})) a b :=
          SSet.Edge.ofTruncated (X := (QCoh Y : SSet.{u + 1})) e
        let t : SSet.Edge ((qcohSingle Y).app _ (y, a)) ((qcohSingle Y).app _ (y, b)) :=
          SSet.Edge.mk ((qcohSingle Y).app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y, e'.edge))
            ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
              (congrArg _ (Prod.ext (SSet.Edge.id y).src_eq e'.src_eq)))
            ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 0 _).symm.trans
              (congrArg _ (Prod.ext (SSet.Edge.id y).tgt_eq e'.tgt_eq)))
        have h : (moduleFamilyToAlgebra k).app _ t.edge.1 =
            (DGAlgebra k).σ 0 (algebraVertex R) :=
          (congrArg (fun g => g.app (op ⦋1⦌) ((dgPoints Y : SSet.{u + 1}).σ 0 y, e'.edge))
            (qcohSingle_algebra Y)).trans
              ((SSet.σ_naturality_apply (dgPoints.algebra Y) 0 y).trans (congrArg _ hR))
        have hring := SemifreePair.ring_ringHomologyMap_edgeMap t h
          (SemifreePair.alg_ofVertex ((congrArg (fun g => g.app (op ⦋0⦌) (y, a))
            (qcohSingle_algebra Y)).trans hR))
          (SemifreePair.alg_ofVertex ((congrArg (fun g => g.app (op ⦋0⦌) (y, b))
            (qcohSingle_algebra Y)).trans hR))
        have hm : (homologyAt Y y).map (HomotopyCategory.homMk e) =
            SemifreePair.ringHomologyMap (SemifreePair.edgeMap t) := by
          refine Eq.trans ?_ (sheafHomology_map_homMk Y (SSet.Edge.id y) e' t rfl)
          exact congrArg (fun c => (sheafHomology Y).map (Prod.mkHom c (HomotopyCategory.homMk e)))
            (HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj
              (dgPoints Y : SSet.{u + 1})) y).symm
        refine (Category.id_comp _).trans (Eq.symm ?_)
        change _ ≫ ((homologyAt Y y).map (HomotopyCategory.homMk e)).ring = _
        rw [hm, hring]
        exact eqToHom_trans _ _)
  obtain ⟨F, rfl⟩ := HomotopyCategory.mk_surjective F
  obtain ⟨F', rfl⟩ := HomotopyCategory.mk_surjective F'
  exact ((η.naturality φ).symm.trans (Category.id_comp _))

/-- The homology at a point as algebras with modules under `H₀` of its algebra. -/
def homologyUnder :
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory ⥤
      StructuredArrow (CommAlgCat.of k R.1.zeroHomology) (RingModule.ringFunctor (k := k)) :=
  (homologyAt Y y).toStructuredArrow _ _ (fun F => eqToHom (sheafHomology_ring hR F).symm) fun φ => homologyAt_map_ring hR φ

/-- **Homology in degree zero at a dg point**, as modules. -/
def valueHomology :
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory ⥤
      ModuleCat.{u} R.1.zeroHomology :=
  homologyUnder hR ⋙ RingModule.restrictModule _

end Prestack

end DerivedGeometry

end

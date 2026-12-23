import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafHomology
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Homology of the structure sheaf, as the homology of the algebras

At a dg point over a semifree algebra `R` the structure sheaf is `R` as a module over itself, so
its homology in degree `n` is `Hₙ(R)`, and along an edge of dg points over the edge of a map of
algebras it is the map induced by that map.

## Main definitions and results

* `DerivedGeometry.SemifreePair.unitPairMap φ`: a map of algebras as a map of pairs;
* `DerivedGeometry.SemifreePair.edge_unitPairMap`: its edge is that of the unit section;
* `DerivedGeometry.SemifreeModule.unitClass`: homology of the unit module, natural;
* `DerivedGeometry.Prestack.structureHomology`, `DerivedGeometry.Prestack.structureHomology_map`:
  homology of the structure sheaf at a point, natural in the point.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeModule

/-- The coefficient of the generator, as a map to the algebra as a module over itself. -/
def unitCoefficient (A : CommDGAlgCat.{u} k) :
    (unit A.obj).toDGModule ⟶ DGModule.self A.obj where
  toLinearMap :=
    { toFun := fun x => DFunLike.coe (F := PUnit.{u + 1} →₀ A.obj.carrier) x PUnit.unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_mem hx := mem_deg_unit_iff.1 hx
  map_d x := by
    change PUnit.{u + 1} →₀ A.obj.carrier at x
    have e : x = Finsupp.single PUnit.unit (x PUnit.unit) := Finsupp.unique_single x
    exact congrArg (fun y : PUnit.{u + 1} →₀ A.obj.carrier => y PUnit.unit)
      ((congrArg _ e).trans (unit_d_single _)) |>.trans Finsupp.single_eq_same

/-- Homology in degree `n` of the unit module is that of the algebra. -/
def unitClass (A : CommDGAlgCat.{u} k) (n : ℤ) :
    (unit A.obj).toDGModule.homology n →+ A.homologyModule n :=
  (CommDGAlgCat.selfClass A n).comp
    (DGModule.homologyMapDegree (unitCoefficient A) n).toAddMonoidHom

/-- The comparison is bijective. -/
theorem unitClass_bijective (A : CommDGAlgCat.{u} k) (n : ℤ) :
    Function.Bijective (unitClass A n) := by
  refine (CommDGAlgCat.selfClass_bijective n).comp ?_
  refine ⟨(injective_iff_map_eq_zero (DGModule.homologyMapDegree (unitCoefficient A) n)).2
    fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy, hd⟩ := (DGModule.mk_eq_zero_iff _).1 hc
    refine (DGModule.mk_eq_zero_iff x).2
      ⟨Finsupp.single PUnit.unit y, single_mem_deg_unit hy, ?_⟩
    refine (unit_d_single y).trans ((congrArg _ hd).trans ?_)
    exact (Finsupp.unique_single (α := PUnit.{u + 1}) _).symm
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨QuotientAddGroup.mk ⟨Finsupp.single PUnit.unit z.1, single_mem_deg_unit z.2.1,
      (unit_d_single _).trans ((congrArg _ z.2.2).trans (Finsupp.single_zero _))⟩, ?_⟩
    exact congrArg QuotientAddGroup.mk (Subtype.ext
      (Finsupp.single_eq_same (a := PUnit.unit) (b := (z.1 : A.obj.carrier))))

end SemifreeModule

namespace SemifreePair

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The pair of an algebra and itself. -/
abbrev unitPair (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreePair k :=
  ⟨R, SemifreeModule.unit R.1.obj⟩

/-- A map of algebras as a map of the pairs of the algebras and themselves. -/
def unitPairMap (φ : R.1 ⟶ S.1) : unitPair R ⟶ unitPair S :=
  DGModuleOver.homMk φ.hom
    (Finsupp.mapRange.addMonoidHom φ.hom.toAlgHom.toRingHom.toAddMonoidHom)
    (fun a x => Finsupp.ext fun i => map_mul φ.hom.toAlgHom a _)
    (fun hx i => φ.hom.map_mem (hx i))
    (fun x => by
      change PUnit.{u + 1} →₀ R.1.obj.carrier at x
      rw [Finsupp.unique_single x]
      refine (congrArg _ (SemifreeModule.unit_d_single _)).trans ?_
      refine (Finsupp.mapRange_single (hf := map_zero _)).trans ?_
      refine Eq.trans ?_ (congrArg _ (Finsupp.mapRange_single (hf := map_zero _))).symm
      refine Eq.trans ?_ (SemifreeModule.unit_d_single _).symm
      exact congrArg (Finsupp.single PUnit.unit) (φ.hom.map_d _))

/-- The edge of the map of pairs of a map of algebras is that of the section of unit modules. -/
theorem edge_unitPairMap (φ : R.1 ⟶ S.1) :
    edge (unitPairMap φ) = (unitSection k).app (op ⦋1⦌) (algebraEdge φ).edge := by
  refine Eq.trans ?_ (CoherentNerve.eq_ofOrderFunctor_mk₁ _).symm
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := (algebraEdge φ).edge
  have hmap : ∀ {X Y : SimplicialThickening (ULift.{u} (Fin 2))} (p : X ⟶ Y),
      (CoherentNerve.underlying (EnrichedFunctor.comp SSet T (unitFunctor k))).map p =
        (CoherentNerve.underlying (unitFunctor k)).map ((CoherentNerve.underlying T).map p) := by
    intro X Y p
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (SimplicialCategory.homEquiv' _ _).symm
      (((unitFunctor k).map _ _).app _ z)) (Equiv.apply_symm_apply _ _)).symm
  have h : (CoherentNerve.underlying T).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        algebraMapHom φ := CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  refine Eq.trans ?_ ((congrArg (CoherentNerve.underlying (unitFunctor k)).map h).symm.trans
    (hmap _).symm)
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  refine Eq.trans ?_ (underlying_unitFunctor_app k (algebraMapHom φ) d).symm
  show tupleExtension (tupleHom (unitPairMap φ)) d = unitLevelHom (formsMap φ d)
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom _ d)
    (tupleExtension_indexHom _ d) ?_
  refine (constants_tupleExtension _ d).trans (ModuleTuple.Hom.ext ?_ rfl fun a x => ?_)
  · exact (constIncl_formsMap φ d).symm
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
    (X := (unitPair R).tuple) (unitLevelHom (formsMap φ d)) a x).symm
  show ((Koszul.crossing _ _ _).negOnePow : ℤ) • (SemifreeModule.unit S.1.obj).toBaseChange
      ((constIncl S.1).app d).hom (DGModuleOver.Hom.apply (unitPairMap φ) (x a).val) =
    sectionUnitMap ((constIncl R.1).app d).hom ((constIncl S.1).app d).hom (formsMap φ d).hom
      ((SemifreeModule.unit R.1.obj).toBaseChange ((constIncl R.1).app d).hom (x a).val)
  rw [show Koszul.crossing (tupleHom (unitPairMap φ)).indexHom _ _ = 0 from
    Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine Finsupp.ext fun i => ?_
  exact congrArg (fun g : R.1 ⟶ (tensorForms S.1).obj d => g.hom.toAlgHom
    (DFunLike.coe (F := PUnit.{u + 1} →₀ R.1.obj.carrier) (x a).val i))
      (constIncl_formsMap φ d).symm

/-- The maps on homology of a map of algebras as a map of pairs are the maps on homology of the
algebras. -/
theorem unitClass_ringHomologyMapIn (φ : R.1 ⟶ S.1) (n : ℤ)
    (c : ((unitPair R).ringHomologyIn n).module) :
    SemifreeModule.unitClass S.1 n ((ringHomologyMapIn n (unitPairMap φ)).map c) =
      CommDGAlgCat.homologyModuleMap φ n (SemifreeModule.unitClass R.1 n c) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine Subtype.ext ?_
  refine congrArg (RingCon.mkₐ k S.1.obj.homologyIdeal.ringCon) (Subtype.ext ?_)
  exact Finsupp.mapRange_apply (hf := map_zero φ.hom.toAlgHom)

/-- Homology in degree `n` of a pair equal to that of `R` and itself, against `Hₙ(R)`. -/
def unitClassEquiv (n : ℤ) {P : SemifreePair k} (h : P = unitPair R) :
    (P.ringHomologyIn n).module ≃+ R.1.homologyModule n :=
  h.symm ▸ AddEquiv.ofBijective (SemifreeModule.unitClass R.1 n)
    (SemifreeModule.unitClass_bijective R.1 n)

/-- The comparisons commute with the maps of a map of algebras. -/
theorem unitClassEquiv_map (n : ℤ) {P Q : SemifreePair k} (hP : P = unitPair R)
    (hQ : Q = unitPair S) (φ : R.1 ⟶ S.1) (g : P ⟶ Q)
    (hg : Arrow.mk g = Arrow.mk (unitPairMap φ)) (m : (P.ringHomologyIn n).module) :
    unitClassEquiv n hQ ((ringHomologyMapIn n g).map m) =
      CommDGAlgCat.homologyModuleMap φ n (unitClassEquiv n hP m) := by
  subst hP hQ
  obtain rfl := Arrow.mk_injective _ _ hg
  exact unitClass_ringHomologyMapIn φ n m

end SemifreePair

namespace Prestack

variable [Algebra ℚ k] (Y : Prestack k)

/-- The family of the structure sheaf is the section of unit modules. -/
theorem lift_structureSheaf_qcohFamily :
    lift (𝟙 (dgPoints Y : SSet.{u + 1})) (SSet.const (structureSheaf Y)) ≫ qcohFamily Y =
      dgPoints.algebra Y ≫ unitSection k := by
  refine (InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
  exact Equiv.symm_apply_apply _ _

/-- The value of the structure sheaf along an edge over the edge of a map of algebras is the edge
of that map as a map of pairs. -/
theorem qcohSingle_structureSheaf {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge y y') {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (hc : (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge) :
    (qcohSingle Y).app _ (c.edge, (SSet.Edge.id (structureSheaf Y)).edge) =
      SemifreePair.edgeOne (SemifreePair.unitPairMap φ) := by
  refine Subtype.ext ?_
  rw [SemifreePair.edgeOne_val, SemifreePair.edge_unitPairMap, ← hc]
  refine (congrArg (fun g => g.app (op ⦋1⦌) (c.edge, (SSet.Edge.id (structureSheaf Y)).edge))
    (qcohSingle_ι Y)).trans ?_
  refine Eq.trans ?_ (congrArg (fun g => g.app (op ⦋1⦌) c.edge) (lift_structureSheaf_qcohFamily Y))
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine congrArg ((qcohFamily Y).app _) (Prod.ext rfl ?_)
  exact ((SSet.Edge.id_edge _).trans (SSet.const_app_one_eq_σ _ c.edge).symm)

variable {Y}

/-- The pair of the structure sheaf at a point is the algebra and itself. -/
theorem ofVertex_structureSheaf {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    SemifreePair.ofVertex ((qcohSingle Y).app _ (y, structureSheaf Y)) =
      SemifreePair.unitPair R := by
  refine SemifreePair.toSingle_vertex_injective
    ((SemifreePair.toSingle_ofVertex _).trans ?_)
  let e : SSet.Edge (algebraVertex R) (algebraVertex R) :=
    (SSet.Edge.id y).map (dgPoints.algebra Y) |>.ofEq hR hR
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq e
  have h := qcohSingle_structureSheaf Y (SSet.Edge.id y) φ hφ.symm
  refine Eq.trans ?_ (SemifreePair.δ_one_edgeOne (SemifreePair.unitPairMap φ))
  rw [← h]
  exact Eq.symm ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
    (congrArg _ (Prod.ext (SSet.Edge.id y).src_eq (SSet.Edge.id (structureSheaf Y)).src_eq)))

/-- Homology of the structure sheaf in degree `n` at a point over `R`, against `Hₙ(R)`. -/
def structureHomology (n : ℤ) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ((sheafHomologyIn n Y).obj
      (HomotopyCategory.mk y, HomotopyCategory.mk (structureSheaf Y))).module ≃+
        R.1.homologyModule n :=
  SemifreePair.unitClassEquiv n (ofVertex_structureSheaf hR)

/-- **The homology of the structure sheaf is natural in the points**: along an edge over the edge
of a map of algebras it is the map of the homology of the algebras. -/
theorem structureHomology_map (n : ℤ) {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge y y') {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hS : (dgPoints.algebra Y).app _ y' = algebraVertex S)
    (hc : (dgPoints.algebra Y).app _ c.edge = (algebraEdge φ).edge) (m) :
    structureHomology n hS (((sheafHomologyIn n Y).map
        (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
          (𝟙 (HomotopyCategory.mk (structureSheaf Y))))).map m) =
      CommDGAlgCat.homologyModuleMap φ n (structureHomology n hR m) := by
  let O := structureSheaf Y
  let t : SSet.Edge ((qcohSingle Y).app _ (y, O)) ((qcohSingle Y).app _ (y', O)) :=
    SSet.Edge.mk ((qcohSingle Y).app _ (c.edge, (SSet.Edge.id O).edge))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext c.src_eq (SSet.Edge.id O).src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext c.tgt_eq (SSet.Edge.id O).tgt_eq)))
  have h := sheafHomology_map_homMk (n := n) Y c (SSet.Edge.id O) t rfl
  have i : HomotopyCategory.homMk (SSet.Edge.id O).toTruncated = 𝟙 _ :=
    HomotopyCategory.homMk_id _
  rw [i] at h
  erw [h]
  exact SemifreePair.unitClassEquiv_map n (ofVertex_structureSheaf hR) (ofVertex_structureSheaf hS)
    φ _ (SemifreePair.arrowMk_edgeMap t _
      (congrArg Subtype.val (qcohSingle_structureSheaf Y c φ hc)).symm) m

end Prestack

end DerivedGeometry

end

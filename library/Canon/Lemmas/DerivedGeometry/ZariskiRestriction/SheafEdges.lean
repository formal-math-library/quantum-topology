import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# The values of a sheaf along a map of dg points

A quasi-coherent sheaf sends a map of dg points to a coCartesian edge of the family of single
modules, so to a semilinear map of semifree modules; along a flat map of algebras this exhibits
the homology at the end as the base change of that at the start.

## Main results

* `DerivedGeometry.Prestack.tupleOf_sectionMap`: the section of a sheaf gives its values.
* `DerivedGeometry.Prestack.exists_homology_baseChange`: the homology along a flat map.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

omit [Algebra ℚ k] in
/-- The edge of a map of pairs lies over its map of algebras. -/
theorem moduleFamilyToAlgebra_edge {P Q : SemifreePair k} (f : P ⟶ Q) :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (SemifreePair.edge f) =
      (algebraEdge (SemifreePair.algMap f)).edge := by
  let g := (SemifreePair.toTuples k ⋙ tupleConstantForms k).map f
  have h : SemifreePair.edge f =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋1⦌))
      (ComposableArrows.mk₁ g)).trans ?_
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine (Subtype.ext (NatTrans.ext (funext fun n => tupleExtension_algHom _ n)) :
    (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map g =
        algebraMapHom (SemifreePair.algMap f)).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem sectionMap_eq : sectionMap Y F = lift (𝟙 _) (SSet.const F.1) ≫
    MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _) :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry ((QCohTensor Y).ι ≫ fst _ _) F.1

/-- The section of a sheaf at a dg point is its value there. -/
theorem tupleOf_sectionMap (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    tupleOf ((sectionMap Y F).app _ y) = valueTuple Y F y := by
  rw [sectionMap_eq]
  refine congrArg tupleOf ?_
  change (MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app _
      (y, (SSet.const F.1 : (dgPoints Y : SSet.{u + 1}) ⟶ _).app _ y) =
    (MonoidalClosed.uncurry ((QCohTensor Y).ι ≫ fst _ _)).app _
      ((SSet.const y : (QCohTensor Y : SSet.{u + 1}) ⟶ _).app _ F.1, F.1)
  exact congrArg _ (Prod.ext (const_app_zero y _).symm (const_app_zero F.1 y))

/-- The section of a sheaf lies over the algebras of the points, at one position. -/
theorem sectionMap_proj :
    sectionMap Y F ≫ moduleFamilyProj k =
      lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) := by
  have hF : (qcohProj Y).app _ F.1 = NFin.pt.{u + 1} 1 :=
    (vertex_mem_fibre_iff (qcohProj Y) _ F.1).1 F.2
  have h : ((QCohTensor Y).ι ≫ fst _ _) ≫ (ihom _).map (moduleFamilyProj k) =
      qcohProj Y ≫ MonoidalClosed.curry (dgPoints.algebra Y ▷ NFin.{u + 1}) :=
    (Category.assoc _ _ _).trans (coCartesianSectionsFamily_comp _ _)
  rw [sectionMap_eq, Category.assoc, ← MonoidalClosed.uncurry_natural_right, h,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, lift_whiskerLeft_assoc,
    SSet.const_comp, hF, lift_whiskerRight, Category.id_comp]

/-- The section of a sheaf sends maps of points to coCartesian edges. -/
theorem isCoCartesianEdge_sectionMap (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((sectionMap Y F).app _ e) :=
  (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2 e

/-- The value of a sheaf at a dg point over `R` is one semifree module over `R`. -/
theorem exists_valueTuple_eq {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ∃ M : SemifreeModule R.1.obj, valueTuple Y F y = oneTuple R M := by
  suffices h : ∀ {v : (DGAlgebra k) _⦋0⦌} (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
      v = algebraVertex R → ∃ M : SemifreeModule R.1.obj, tupleOf x.1.1 = oneTuple R M from
    h ((underlyingEvaluation Y y).app _ F) hy
  rintro v x rfl
  exact ⟨_, tupleOf_moduleCategoryIncl R x⟩

/-- Along a map of dg points over a flat map of algebras, the homology of the value of a sheaf at
the end is the base change of that at the start. -/
theorem exists_homology_baseChange {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge y y') {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
    (hφ : CommDGAlgCat.IsFlatMap φ)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) :
    ∃ (M : SemifreeModule R.1.obj) (N : SemifreeModule S.1.obj),
      valueTuple Y F y = oneTuple R M ∧ valueTuple Y F y' = oneTuple S N ∧
      ∀ n, ∃ g : M.toDGModule.homology n →ₛₗ[(CommDGAlgCat.zeroHomologyMap φ).toRingHom]
        N.toDGModule.homology n, g.IsSemilinearBaseChange := by
  have hproj := congrArg (fun a => a.app (op ⦋1⦌) e.edge) (sectionMap_proj F)
  let v : (singleModules k : SSet.{u + 1}) _⦋1⦌ := ⟨(sectionMap Y F).app _ e.edge, by
    have h := congrArg Prod.snd hproj
    exact (mem_ofSimplex_vertex_iff _ _).2 (h.trans rfl)⟩
  obtain ⟨P, Q, f, hf⟩ := SemifreePair.exists_edge_eq v
  have halg : (algebraEdge (SemifreePair.algMap f)).edge = (algebraEdge φ).edge := by
    exact (moduleFamilyToAlgebra_edge f).symm.trans
      ((congrArg (fun w => (moduleFamilyToAlgebra k).app _ w) hf).trans
        ((congrArg Prod.fst hproj).trans he))
  have h₀ : P.alg = R := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (0 : Fin 2)) halg
  have h₁ : Q.alg = S := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (1 : Fin 2)) halg
  obtain ⟨_, M⟩ := P
  obtain ⟨_, N⟩ := Q
  subst h₀ h₁
  obtain rfl : SemifreePair.algMap f = φ := by
    rw [← simplexMap_algebraEdge φ, ← simplexMap_algebraEdge (SemifreePair.algMap f)]
    congr 1
  refine ⟨M, N, ?_, ?_, fun n => ⟨_, (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange
    f hφ).1 (hf ▸ isCoCartesianEdge_sectionMap F e.edge) n⟩⟩
  · rw [← tupleOf_sectionMap, ← e.src_eq, SSet.δ_naturality_apply]
    rw [show (sectionMap Y F).app _ e.edge = SemifreePair.edge f from hf.symm]
    rfl
  · rw [← tupleOf_sectionMap, ← e.tgt_eq, SSet.δ_naturality_apply]
    rw [show (sectionMap Y F).app _ e.edge = SemifreePair.edge f from hf.symm]
    rfl

end DerivedGeometry.Prestack

end

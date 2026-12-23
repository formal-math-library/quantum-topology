import Canon.Lemmas.DerivedGeometry.DG.Proofs.UnitPairs
import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairCycles
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteModuleClasses

/-!
# The models resolve the rings, strictly naturally

The resolution of a ring in degree zero has a generator over one, which the resolved maps keep.
So the models, as modules over themselves, map strictly naturally to the resolved rings, by
quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.IndexedModule.ringSection`: the rings, as indexed modules.
* `DerivedGeometry.IndexedModule.unitTransformation`: the transformation.
* `DerivedGeometry.IndexedModule.quasiIsomorphisms_unitToResolved`: quasi-isomorphisms.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.IndexedModule

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)

variable (r) in
/-- The rings, as indexed modules over themselves. -/
def ringSection : J ⥤ IndexedModule r where
  obj j := (ofModuleAt j).obj (ModuleCat.of (r.obj j) (r.obj j))
  map θ := ringMap θ
  map_id j := hom_ext rfl fun m => congrArg (fun φ : r.obj j ⟶ r.obj j => φ.hom m) (r.map_id j)
  map_comp {i _ l} θ θ' := hom_ext rfl fun m =>
    congrArg (fun φ : r.obj i ⟶ r.obj l => φ.hom m) (r.map_comp θ θ')

/-- One, as a cycle of the pair of a ring. -/
def oneCycle (j : J) : {z : ((toPair π).obj ((ringSection r).obj j)).module.Homog //
    ((toPair π).obj ((ringSection r).obj j)).module.d z.val = 0} :=
  ⟨⟨0, (1 : r.obj j), DGModule.mem_zeroDeg_zero _ _⟩, rfl⟩

/-- The map from the model, as a module over itself, to the resolved ring. -/
def unitToResolved (j : J) : (SemifreeModule.unit (F.obj j).1.obj).toDGModule ⟶
    (resolvedModule π j (ModuleCat.of (r.obj j) (r.obj j))).toDGModule :=
  (SemifreeModule.unit (F.obj j).1.obj).lift
    (N := (resolvedModule π j (ModuleCat.of (r.obj j) (r.obj j))).toDGModule)
    (fun _ => DGModulePair.cycleGen _ (oneCycle π j))
    (fun _ => (DGModule.Resolution.total ((toPair π).obj ((ringSection r).obj j)).module).gen_mem
      (.inl (.inl (oneCycle π j))))
    fun i => ((DGModule.Resolution.total ((toPair π).obj ((ringSection r).obj j)).module).d_gen
      (.inl (.inl (oneCycle π j)))).trans (by
      rw [show (SemifreeModule.unit (F.obj j).1.obj).differential i = 0 from rfl]
      exact (Finsupp.mapDomain_zero (f := DGModule.Resolution.incl
          ((toPair π).obj ((ringSection r).obj j)).module 0)).trans
        (LinearMap.map_zero (Finsupp.linearCombination (F.obj j).1.obj.carrier
          fun _ : PUnit.{u + 1} => show
            (resolvedModule π j (ModuleCat.of (r.obj j) (r.obj j))).toDGModule.carrier from
              DGModulePair.cycleGen _ (oneCycle π j))).symm)

/-- Its value on the generator. -/
theorem unitToResolved_gen (j : J) :
    (unitToResolved π j).toLinearMap ((SemifreeModule.unit (F.obj j).1.obj).gen PUnit.unit).val =
      DGModulePair.cycleGen _ (oneCycle π j) := by
  unfold unitToResolved
  exact (SemifreeModule.unit (F.obj j).1.obj).lift_gen _ _ _ _

/-- The models map naturally to the resolved rings. -/
def unitTransformation :
    F ⋙ SemifreePair.unitPairs k ⟶ ringSection r ⋙ toPair π ⋙ DGModulePair.resolution k where
  app j := SemifreePair.ofHom (R := F.obj j) (unitToResolved π j)
  naturality i j θ := DGModuleOver.hom_ext_gen
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun l => by
    cases l
    refine (congrArg (unitToResolved π j).toLinearMap
      ((Finsupp.mapRange_single (hf := map_zero _)).trans
        (congrArg _ (map_one (F.map θ).hom.hom.toAlgHom)))).trans ?_
    refine (unitToResolved_gen π j).trans ?_
    refine Eq.trans ?_ (congrArg (DGModuleOver.Hom.apply
      ((DGModulePair.resolution k).map ((toPair π).map (ringMap θ))))
        (unitToResolved_gen π i)).symm
    refine Eq.trans ?_ (DGModulePair.apply_cycleGen _ (oneCycle π i)).symm
    exact congrArg (DGModulePair.cycleGen _)
      (Subtype.ext (DGModule.Homog.ext rfl (map_one (r.map θ).hom).symm))

variable (hπ : ∀ j, IsHomologyBijective (π.app j))

include hπ in
/-- **The model resolves the ring.** -/
theorem quasiIsomorphisms_unitToResolved (j : J) :
    DGModule.quasiIsomorphisms _ (unitToResolved π j) := by
  classical
  let R := (F.obj j).1
  let x := (ringSection r).obj j
  let M : DGModule (F.obj j).1.obj :=
    (DGModule.ofModule (ModuleCat.of (r.obj j) (r.obj j))).restrictScalars (modelHom π x).hom
  let t : (resolvedModule π j (ModuleCat.of (r.obj j) (r.obj j))).toDGModule ⟶ M :=
    DGModule.Resolution.totalMap M
  let f := unitToResolved π j ≫ t
  have hval : ∀ v, f.toLinearMap v = (show (r.obj j : Type u) from (π.app j).hom.toAlgHom
      (DFunLike.coe (F := PUnit.{u + 1} →₀ R.obj.carrier) v PUnit.unit)) := by
    intro v
    change PUnit.{u + 1} →₀ R.obj.carrier at v
    have hv : v = v PUnit.unit • (show PUnit.{u + 1} →₀ R.obj.carrier from
        Finsupp.single PUnit.unit 1) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.unique_single v
    refine (congrArg f.toLinearMap hv).trans ((f.toLinearMap.map_smul _ _).trans ?_)
    refine (congrArg (fun y => v PUnit.unit • y) ((congrArg t.toLinearMap
      (unitToResolved_gen π j)).trans (DGModulePair.totalMap_cycleGen _))).trans ?_
    exact mul_one (M := (r.obj j : Type u)) _
  have hq : DGModule.quasiIsomorphisms _ f := fun n => by
    refine ⟨fun y hy => ?_, fun v hv hb => ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn
      · obtain ⟨c, hc⟩ := (bijective_modelRingHom π hπ x).2 y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨Finsupp.single PUnit.unit a.1, ⟨SemifreeModule.single_mem_deg_unit a.2.1, ?_⟩, ?_⟩
        · exact (SemifreeModule.unit_d_single a.1).trans
            ((congrArg _ a.2.2).trans (Finsupp.single_zero _))
        · rw [show f.toLinearMap (Finsupp.single PUnit.unit a.1) = y from
            (hval _).trans ((congrArg (fun b => (show (r.obj j : Type u) from
              (π.app j).hom.toAlgHom b))
                (Finsupp.single_eq_same (a := PUnit.unit) (b := a.1))).trans hc), sub_self]
          exact zero_mem _
      · refine ⟨0, zero_mem _, ?_⟩
        rw [show y = (0 : M.carrier) from DGModule.eq_zero_of_mem_zeroDeg x.value.module hn hy.1,
          map_zero, sub_self]
        exact zero_mem _
    · change PUnit.{u + 1} →₀ R.obj.carrier at v
      have hvs : v = Finsupp.single PUnit.unit (v PUnit.unit) := Finsupp.unique_single v
      obtain ⟨b, -, hb⟩ := AddSubgroup.mem_map.1 hb
      have h0 : (π.app j).hom.toAlgHom (v PUnit.unit) = 0 := (hval v).symm.trans hb.symm
      have hd : R.obj.d (v PUnit.unit) = 0 := Finsupp.single_injective PUnit.unit
        ((SemifreeModule.unit_d_single _).symm.trans ((congrArg _ hvs.symm).trans
          (hv.2.trans (Finsupp.single_zero _).symm)))
      have hdeg : v PUnit.unit ∈ R.obj.deg n := SemifreeModule.mem_deg_unit_iff.1 hv.1
      obtain ⟨w, hw⟩ := (hπ j).2 (v PUnit.unit) hd ⟨0, (map_zero _).trans h0.symm⟩
      refine AddSubgroup.mem_map.2 ⟨Finsupp.single PUnit.unit
        (DirectSum.decompose R.obj.deg w (n + 1)).1,
        SemifreeModule.single_mem_deg_unit (DirectSum.decompose R.obj.deg w (n + 1)).2,
        (SemifreeModule.unit_d_single _).trans ((congrArg _ ?_).trans hvs.symm)⟩
      refine (CommDGAlgCat.d_decompose (A := R) w (n + 1)).trans ?_
      rw [show R.obj.d w = v PUnit.unit from hw, add_sub_cancel_right]
      exact DirectSum.decompose_of_mem_same R.obj.deg hdeg
  exact MorphismProperty.of_postcomp _ (unitToResolved π j) t
    (DGModule.Resolution.isAcyclicSurjection_totalMap _).quasiIsomorphisms hq

end DerivedGeometry.IndexedModule

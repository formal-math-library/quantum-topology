import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModels

/-!
# Cycles give strict maps to the resolutions of a family of modules

The semifree resolution of a module has a generator over every cycle, and maps of resolutions
carry it to the generator over the image cycle.  So cycles of a functor to modules over semifree
algebras under the ground, compatible along the maps, give a natural transformation from the base
changes of a free module to the resolutions, strictly and over the identity of the algebras.

## Main definitions and results

* `DerivedGeometry.DGModulePair.cycleGen`: the generator over a cycle;
* `DerivedGeometry.DGModulePair.cyclesHom`: the map from a free module given by cycles;
* `DerivedGeometry.StrictModels.cyclesTransformation`: the natural transformation;
* `DerivedGeometry.DGModulePair.cyclesHom_gen`: its values.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace DGModulePair

open DGModule.Resolution

/-- The generator of the resolution over a cycle. -/
def cycleGen (X : DGModulePair k) (z : {z : X.module.Homog // X.module.d z.val = 0}) :
    (total X.module).toDGModule.carrier :=
  ((total X.module).gen (.inl (.inl z))).val

variable {X Y : DGModulePair k} (f : X ⟶ Y)

/-- The image of a cycle. -/
def mapCycle (z : {z : X.module.Homog // X.module.d z.val = 0}) :
    {z : Y.module.Homog // Y.module.d z.val = 0} :=
  ⟨DGModuleOver.mapHomog f z.1, (DGModuleOver.Hom.apply_d f z.1.val).symm.trans
    ((congrArg (DGModuleOver.Hom.apply f) z.2).trans (DGModuleOver.apply_zero f))⟩

/-- Maps of resolutions carry the generators over cycles to those over their images. -/
theorem apply_cycleGen (z : {z : X.module.Homog // X.module.d z.val = 0}) :
    DGModuleOver.Hom.apply ((resolution k).map f) (cycleGen X z) = cycleGen Y (mapCycle f z) :=
  DGModuleOver.resolutionHom_gen f (.inl (.inl z))

/-- The generator over a cycle lies over it. -/
theorem totalMap_cycleGen (z : {z : X.module.Homog // X.module.d z.val = 0}) :
    (totalMap X.module).toLinearMap (cycleGen X z) = z.1.val :=
  (total X.module).lift_gen _ _ _ _

variable (X) {R : DGAlgCat.{u} k} (ψ : R ⟶ X.alg.1.obj) {ι : Type u} {deg : ι → ℤ}
  (v : ι → {z : X.module.Homog // X.module.d z.val = 0}) (hv : ∀ i, (v i).1.degree = deg i)

/-- The map from a free module to the resolution given by cycles. -/
def cyclesHom : ((SemifreeModule.free R deg).baseChange ψ).toDGModule ⟶
    (total X.module).toDGModule :=
  ((SemifreeModule.free R deg).baseChange ψ).lift
    (N := (total X.module).toDGModule) (fun i => cycleGen X (v i))
    (fun i => Eq.mp (congrArg (fun n => cycleGen X (v i) ∈
      (total X.module).toDGModule.deg n) (hv i))
      ((total X.module).gen_mem (.inl (.inl (v i)))))
    fun i => ((total X.module).d_gen (.inl (.inl (v i)))).trans (by
      rw [show ((SemifreeModule.free R deg).baseChange ψ).differential i = 0 from
        Finsupp.ext fun _ => map_zero ψ.toAlgHom]
      exact (Finsupp.mapDomain_zero (f := incl X.module 0)).trans
        (LinearMap.map_zero (Finsupp.linearCombination _ fun i => cycleGen X (v i))).symm)

/-- The values on the generators. -/
theorem cyclesHom_gen (i : ι) :
    (cyclesHom X ψ v hv).toLinearMap
      (((SemifreeModule.free R deg).baseChange ψ).gen i).val = cycleGen X (v i) := by
  unfold cyclesHom
  exact ((SemifreeModule.free R deg).baseChange ψ).lift_gen _ _ _ i

end DGModulePair

namespace StrictModels

variable {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {P : J ⥤ DGModulePair k}
  (φ : (Functor.const J).obj R ⟶ (P ⋙ DGModulePair.toAlgebra k) ⋙ inducedFunctor _)
  {ι : Type u} {deg : ι → ℤ}

/-- The base changes of a module along the algebras of the family, as pairs. -/
def strictPairs (M : SemifreeModule R.obj) : J ⥤ SemifreePair k where
  obj j := ⟨(P.obj j).alg, moduleAt φ M j⟩
  map {i j} g := DGModuleOver.homMk (X := ⟨_, (moduleAt φ M i).toDGModule⟩)
    (Y := ⟨_, (moduleAt φ M j).toDGModule⟩)
    (DGModulePair.toAlgebra k |>.map (P.map g)).hom.hom
    (M.baseChangeMap (φ.app i).hom (φ.app j).hom
      (DGModulePair.toAlgebra k |>.map (P.map g)).hom.hom)
    (M.baseChangeMap_smul _) (fun h => M.baseChangeMap_mem _ h)
    (M.baseChangeMap_d _ (congrArg InducedCategory.Hom.hom (app_comp_map φ g)))
  map_id j := DGModuleOver.hom_ext (congrArg
    (fun f : (P ⋙ DGModulePair.toAlgebra k).obj j ⟶ (P ⋙ DGModulePair.toAlgebra k).obj j =>
      f.hom.hom)
    ((P ⋙ DGModulePair.toAlgebra k).map_id j)) fun x => by
      change M.baseChangeMap _ _ (DGModuleOver.Hom.algHom (P.map (𝟙 j))) x = x
      rw [P.map_id]
      exact M.baseChangeMap_id x
  map_comp {i j l} g h := DGModuleOver.hom_ext
    (congrArg
    (fun f : (P ⋙ DGModulePair.toAlgebra k).obj i ⟶ (P ⋙ DGModulePair.toAlgebra k).obj l =>
      f.hom.hom)
      ((P ⋙ DGModulePair.toAlgebra k).map_comp g h)) fun x => by
      change M.baseChangeMap _ _ (DGModuleOver.Hom.algHom (P.map (g ≫ h))) x = _
      rw [P.map_comp]
      exact M.baseChangeMap_comp _ _ _ x

/-- As tuples they are the strict family. -/
theorem strictPairs_toTuples (M : SemifreeModule R.obj) :
    strictPairs φ M ⋙ SemifreePair.toTuples k = strictFamily φ M :=
  rfl

variable (v : ∀ j : J, ι → {z : (P.obj j).module.Homog // (P.obj j).module.d z.val = 0})
  (hv : ∀ j i, (v j i).1.degree = deg i)
  (hnat : ∀ {j j' : J} (g : j ⟶ j') (i : ι),
    DGModuleOver.Hom.apply (P.map g) (v j i).1.val = (v j' i).1.val)

/-- The natural map from the base changes of a free module to the resolutions given by
compatible cycles. -/
def cyclesPairs : strictPairs φ (SemifreeModule.free R.obj deg) ⟶
    P ⋙ DGModulePair.resolution k where
  app j := DGModuleOver.homMk
    (X := ⟨_, (moduleAt φ (SemifreeModule.free R.obj deg) j).toDGModule⟩)
    (Y := ⟨_, (DGModule.Resolution.total (P.obj j).module).toDGModule⟩) (𝟙 _)
    (AddMonoidHom.mk' (fun x =>
        (DGModulePair.cyclesHom (P.obj j) (φ.app j).hom (v j) (hv j)).toLinearMap x)
      fun x y =>
        (DGModulePair.cyclesHom (P.obj j) (φ.app j).hom (v j) (hv j)).toLinearMap.map_add x y)
    (fun a x =>
      (DGModulePair.cyclesHom (P.obj j) (φ.app j).hom (v j) (hv j)).toLinearMap.map_smul a x)
    (fun h => (DGModulePair.cyclesHom (P.obj j) (φ.app j).hom (v j) (hv j)).map_mem h)
    (fun x => (DGModulePair.cyclesHom (P.obj j) (φ.app j).hom (v j) (hv j)).map_d x)
  naturality {j j'} g := DGModuleOver.hom_ext_gen
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun i => by
      have e : DGModuleOver.Hom.apply ((strictPairs φ (SemifreeModule.free R.obj deg)).map g)
          ((moduleAt φ (SemifreeModule.free R.obj deg) j).gen i).val =
            ((moduleAt φ (SemifreeModule.free R.obj deg) j').gen i).val :=
        (Finsupp.mapRange_single (hf := map_zero _)).trans
          (congrArg _ (map_one (DGModuleOver.Hom.algHom (P.map g)).toAlgHom))
      refine (congrArg
        (DGModulePair.cyclesHom (P.obj j') (φ.app j').hom (v j') (hv j')).toLinearMap e).trans ((DGModulePair.cyclesHom_gen _ _ _ (hv j') i).trans ?_)
      refine Eq.trans ?_ (congrArg (DGModuleOver.Hom.apply ((DGModulePair.resolution k).map
        (P.map g))) (DGModulePair.cyclesHom_gen _ _ _ (hv j) i)).symm
      refine (congrArg (DGModulePair.cycleGen _) ?_).trans
        (DGModulePair.apply_cycleGen (P.map g) (v j i)).symm
      exact Subtype.ext (DGModule.Homog.ext ((hv j' i).trans (hv j i).symm) (hnat g i).symm)

/-- The natural transformation of tuples given by compatible cycles. -/
def cyclesTransformation : strictFamily φ (SemifreeModule.free R.obj deg) ⟶
    P ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k :=
  Functor.whiskerRight (cyclesPairs φ v hv hnat) (SemifreePair.toTuples k)

/-- It lies over the identities of the algebras. -/
theorem cyclesTransformation_algHom (j : J) :
    ((cyclesTransformation φ v hv hnat).app j).hom.algHom = 𝟙 (P.obj j).alg.1 :=
  rfl

/-- It is the identity on positions. -/
theorem cyclesTransformation_indexHom (j : J) :
    ((cyclesTransformation φ v hv hnat).app j).hom.indexHom = 𝟙 _ :=
  rfl

end StrictModels

end DerivedGeometry

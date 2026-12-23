import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DGModule.OfModule
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartIndexedModules
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictSection

/-!
# Ordinary modules over models of a diagram of rings

Let semifree algebras `F` map naturally to the algebras in degree zero of a diagram of rings `r`.
Then a module over a value of `r` is a dg module over the model, in degree zero, functorially in
the indexed modules over `r`.  Along a flat map of models with bijective homology in degree zero
over `r`, a base change of modules goes to a coCartesian edge.

## Main definitions and results

* `DerivedGeometry.IndexedModule.toPair`: the functor to pairs.
* `DerivedGeometry.IndexedModule.isCoCartesianEdge_sectionMap_toPair`: base changes.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace IndexedModule

variable {J : Type (u + 1)} [SmallCategory J] {r : J ⥤ CommAlgCat.{u} k}
  {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)

/-- The model at the index, mapped to the algebra of an indexed module. -/
def modelHom (x : IndexedModule r) :
    (F.obj x.base).1 ⟶ CommDGAlgCat.ofAlgebra k x.value.ring :=
  π.app x.base ≫ (degreeZeroAlgebras k).map x.iso.hom

/-- These maps are natural. -/
theorem map_modelHom {x y : IndexedModule r} (f : x ⟶ y) (a : (F.obj x.base).1.obj.carrier) :
    (modelHom π y).hom.toAlgHom ((F.map f.base).hom.hom.toAlgHom a) =
      f.map.ring.hom ((modelHom π x).hom.toAlgHom a) := by
  have h₁ : (π.app y.base).hom.toAlgHom
      ((F.map f.base).hom.hom.toAlgHom a) =
        (r.map f.base).hom ((π.app x.base).hom.toAlgHom a) :=
    congrArg (fun φ => φ.hom.toAlgHom a) (π.naturality f.base)
  change y.iso.hom.hom ((π.app y.base).hom.toAlgHom
    ((F.map f.base).hom.hom.toAlgHom a)) = _
  rw [h₁]
  exact congrArg (fun φ : r.obj x.base ⟶ y.value.ring => φ.hom ((π.app x.base).hom.toAlgHom a))
    f.comm

/-- The pair of an indexed module. -/
def pairObj (x : IndexedModule r) : DGModulePair k :=
  ⟨F.obj x.base, (DGModule.ofModule x.value.module).restrictScalars (modelHom π x).hom⟩

/-- The map of pairs of a map of indexed modules. -/
def pairMap {x y : IndexedModule r} (f : x ⟶ y) :
    DGModuleOver.Hom (pairObj π x).toDGModuleOver (pairObj π y).toDGModuleOver where
  algHom := (F.map f.base).hom.hom
  map :=
    { toLinearMap :=
        { toFun := f.map.map
          map_add' := map_add f.map.map
          map_smul' := fun a v => (f.map.map_smul _ v).trans
            (congrArg (fun s : y.value.ring => s • f.map.map v) (map_modelHom π f a).symm) }
      map_mem := fun {n v} hv => by
        change f.map.map v ∈ DGModule.zeroDeg y.value.module n
        rcases eq_or_ne n 0 with rfl | hn
        · exact DGModule.mem_zeroDeg_zero _ _
        · rw [DGModule.eq_zero_of_mem_zeroDeg x.value.module hn hv]
          exact (map_zero f.map.map).symm ▸ zero_mem _
      map_d := fun _ => map_zero f.map.map }

/-- Indexed modules, as semifree algebras with dg modules in degree zero. -/
def toPair : IndexedModule r ⥤ DGModulePair k where
  obj := pairObj π
  map := pairMap π
  map_id x := DGModuleOver.Hom.ext
    (congrArg (fun φ : F.obj x.base ⟶ F.obj x.base => φ.hom.hom) (F.map_id x.base)) fun _ => rfl
  map_comp {x _ z} f g := DGModuleOver.Hom.ext
    (congrArg (fun φ : F.obj x.base ⟶ F.obj z.base => φ.hom.hom) (F.map_comp f.base g.base)) fun _ => rfl

/-- The algebras of the pairs are the models at the indices. -/
theorem toPair_toAlgebra : toPair π ⋙ DGModulePair.toAlgebra k = proj r ⋙ F :=
  rfl

variable (hπ : ∀ j, IsHomologyBijective (π.app j))

/-- The semifree resolution of the pair of an indexed module. -/
abbrev resolved (x : IndexedModule r) : SemifreePair k :=
  (DGModulePair.resolution k).obj ((toPair π).obj x)

/-- The resolved map of a map of indexed modules. -/
abbrev resolvedMap {x y : IndexedModule r} (f : x ⟶ y) : resolved π x ⟶ resolved π y :=
  (DGModulePair.resolution k).map ((toPair π).map f)

/-- Homology in degree zero of the model goes to the algebra of an indexed module. -/
def modelRingHom (x : IndexedModule r) :
    (resolved π x).alg.1.zeroHomology →+* x.value.ring :=
  Ideal.Quotient.lift _ ((modelHom π x).hom.toAlgHom.toRingHom.comp
    (CommDGAlgCat.zeroCycles (F.obj x.base).1).val.toRingHom) fun _ ⟨y, _, hy⟩ =>
      (congrArg (modelHom π x).hom.toAlgHom hy).symm.trans ((modelHom π x).hom.map_d y)

include hπ in
/-- It is bijective. -/
theorem bijective_modelRingHom (x : IndexedModule r) :
    Function.Bijective (modelRingHom π x) := by
  let R := (F.obj x.base).1
  have hneg : ∀ m : ℤ, m < 0 → R.obj.deg m = ⊥ := IsSemifree.deg_eq_bot (F.obj x.base).2
  let A := (r.obj x.base : Type u)
  have hne : ∀ {n : ℤ}, n ≠ 0 → ∀ {a : R.obj.carrier}, a ∈ R.obj.deg n →
      (π.app x.base).hom.toAlgHom a = 0 := fun {n} hn {a} ha =>
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := A) hn
      ((π.app x.base).hom.map_mem ha)
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    have ha : (π.app x.base).hom.toAlgHom a.1 = 0 :=
      (ConcreteCategory.bijective_of_isIso x.iso.hom).1 (hc.trans (map_zero x.iso.hom.hom).symm)
    obtain ⟨b, hb⟩ := (hπ x.base).2 a.1 a.2.2 ⟨0, (map_zero _).trans ha.symm⟩
    classical
    refine ⟨_, (DirectSum.decompose R.obj.deg b 1).2, ?_⟩
    rw [← hb]
    refine (CommDGAlgCat.d_decompose (A := R) b 1).trans ?_
    exact DirectSum.decompose_of_mem_same R.obj.deg (i := 1 - 1) (by
      rw [show R.obj.d b = a.1 from hb, sub_self]
      exact a.2.1)
  · obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso x.iso.hom).2 a
    obtain ⟨b, c, hb, hbc⟩ := (hπ x.base).1 w rfl
    classical
    have hb₀ : R.obj.d (DirectSum.decompose R.obj.deg b 0).1 = 0 :=
      (Submodule.mem_bot k).1
        (hneg (0 - 1) (by norm_num) ▸ R.obj.d_mem (DirectSum.decompose R.obj.deg b 0).2)
    refine ⟨Ideal.Quotient.mk _ ⟨_, (DirectSum.decompose R.obj.deg b 0).2, hb₀⟩, ?_⟩
    change x.iso.hom.hom ((π.app x.base).hom.toAlgHom _) = x.iso.hom.hom w
    refine congrArg _ (Eq.trans ?_ ((add_zero _).symm.trans hbc))
    conv_rhs => rw [← DirectSum.sum_support_decompose R.obj.deg b, map_sum]
    refine (Finset.sum_eq_single 0 (fun n _ hn => hne hn (SetLike.coe_mem _)) fun h => ?_).symm
    rw [DFinsupp.notMem_support_iff.1 h]
    exact map_zero _

/-- The identification, as an equivalence. -/
def modelRingEquiv (x : IndexedModule r) :
    (resolved π x).alg.1.zeroHomology ≃+* x.value.ring :=
  RingEquiv.ofBijective (modelRingHom π x) (bijective_modelRingHom π hπ x)

/-- A cycle of degree zero of the resolved pair maps to the module. -/
def resolvedValue (x : IndexedModule r) :
    (resolved π x).module.toDGModule.homology 0 →+
      x.value.module :=
  let q := (DGModuleOver.resolutionMap (pairObj π x).toDGModuleOver).map
  QuotientAddGroup.lift _ (q.toLinearMap.toAddMonoidHom.comp (AddSubgroup.subtype _))
    fun z hz => by
      obtain ⟨w, -, hw⟩ := AddSubgroup.mem_map.1 hz
      show q.toLinearMap z.1 = 0
      exact (congrArg q.toLinearMap hw).symm.trans (q.map_d w)

/-- The values are the homology in degree zero, and the others vanish. -/
theorem bijective_resolvedValue (x : IndexedModule r) :
    Function.Bijective (resolvedValue π x) ∧ ∀ n : ℤ, n ≠ 0 →
      (resolved π x).module.toDGModule.HomologyVanishes n := by
  let q := (DGModuleOver.resolutionMap (pairObj π x).toDGModuleOver).map
  have hq := (DGModuleOver.isAcyclicSurjection_resolutionMap
    (pairObj π x).toDGModuleOver).quasiIsomorphisms
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun v => ?_⟩, fun n hn z hz => ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine (QuotientAddGroup.eq_zero_iff _).2 ((hq 0).2 z.1 z.2 ?_)
    rw [show q.toLinearMap z.1 = 0 from hc]
    exact zero_mem _
  · obtain ⟨z, hz, hd⟩ := (hq 0).1 v ⟨DGModule.mem_zeroDeg_zero x.value.module v, rfl⟩
    obtain ⟨w, -, hw⟩ := AddSubgroup.mem_map.1 hd
    exact ⟨QuotientAddGroup.mk ⟨z, hz⟩, sub_eq_zero.1 hw.symm⟩
  · refine (hq n).2 z hz ?_
    rw [show q.toLinearMap z = 0 from
      DGModule.eq_zero_of_mem_zeroDeg x.value.module hn (q.map_mem hz.1)]
    exact zero_mem _

/-- The values respect the scalars. -/
theorem resolvedValue_smul (x : IndexedModule r)
    (c : (resolved π x).alg.1.zeroHomology)
    (m : (resolved π x).module.toDGModule.homology 0) :
    resolvedValue π x (c • m) = modelRingHom π x c • resolvedValue π x m := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective m
  exact (DGModuleOver.resolutionMap (pairObj π x).toDGModuleOver).map.toLinearMap.map_smul a.1 v.1

/-- The values are natural. -/
theorem resolvedValue_map {x y : IndexedModule r} (f : x ⟶ y)
    (m : (resolved π x).module.toDGModule.homology 0) :
    resolvedValue π y (DGModule.homologyMapAlong (SemifreePair.algMap (resolvedMap π f))
      (DGModuleOver.Hom.map (resolvedMap π f)) 0 m) = f.map.map (resolvedValue π x m) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective m
  have h : (DGModuleOver.resolutionMap ((toPair π).obj y).toDGModuleOver).apply
      (DGModuleOver.Hom.apply ((DGModuleOver.resolution k).map ((toPair π).map f)) v.1) =
      DGModuleOver.Hom.apply ((toPair π).map f)
        ((DGModuleOver.resolutionMap ((toPair π).obj x).toDGModuleOver).apply v.1) :=
    congrFun (congrArg DGModuleOver.Hom.apply
      (DGModuleOver.resolutionMap_naturality ((toPair π).map f))) v.1
  exact h

/-- The identifications of the rings are natural. -/
theorem modelRingHom_map {x y : IndexedModule r} (f : x ⟶ y)
    (c : (resolved π x).alg.1.zeroHomology) :
    modelRingHom π y (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (resolvedMap π f)) c) =
      f.map.ring.hom (modelRingHom π x c) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact map_modelHom π f a.1

include hπ in
/-- A base change of modules gives one of homology in degree zero of the resolved pairs. -/
theorem isSemilinearBaseChange_resolvedMap {x y : IndexedModule r} (f : x ⟶ y)
    (hf : f.map.semilinear.IsSemilinearBaseChange) :
    (DGModule.homologyMapAlong (SemifreePair.algMap (resolvedMap π f))
      (DGModuleOver.Hom.map (resolvedMap π f)) 0).IsSemilinearBaseChange := by
  let ex := AddEquiv.ofBijective (resolvedValue π x) (bijective_resolvedValue π x).1
  let ey := AddEquiv.ofBijective (resolvedValue π y) (bijective_resolvedValue π y).1
  let rx := modelRingEquiv π hπ x
  let ry := modelRingEquiv π hπ y
  refine hf.of_equiv _ rx.symm.toRingHom ry.symm.toRingHom ex.symm.toAddMonoidHom
    ey.symm.toAddMonoidHom ry.symm.surjective ex.symm.surjective ey.symm.bijective
    (fun c => ?_) (fun c m => ?_) (fun c m => ?_) fun m => ?_
  · refine ry.injective ((ry.apply_symm_apply _).trans ?_)
    exact ((modelRingHom_map π f (rx.symm c)).trans
      (congrArg f.map.ring.hom (rx.apply_symm_apply c))).symm
  · refine ex.injective ((ex.apply_symm_apply _).trans ?_)
    exact ((resolvedValue_smul π x (rx.symm c) (ex.symm m)).trans
      (congrArg₂ (· • ·) (rx.apply_symm_apply c) (ex.apply_symm_apply m))).symm
  · refine ey.injective ((ey.apply_symm_apply _).trans ?_)
    exact ((resolvedValue_smul π y (ry.symm c) (ey.symm m)).trans
      (congrArg₂ (· • ·) (ry.apply_symm_apply c) (ey.apply_symm_apply m))).symm
  · refine ey.injective ((ey.apply_symm_apply _).trans ?_)
    exact ((resolvedValue_map π f (ex.symm m)).trans
      (congrArg f.map.map (ex.apply_symm_apply m))).symm

/-- The homology of a resolved pair is zero outside degree zero. -/
theorem subsingleton_homology_resolved (x : IndexedModule r) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((resolved π x).module.toDGModule.homology n) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2
      ((bijective_resolvedValue π x).2 n hn (add_mem (neg_mem a.2) b.2))⟩

/-- **Base changes of modules along flat maps of models go to coCartesian edges.** -/
theorem isCoCartesianEdge_sectionMap_toPair {k : Type u} [Field k] [CharZero k]
    {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
    (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)
    (hπ : ∀ j, IsHomologyBijective (π.app j)) {x y : IndexedModule r} (f : x ⟶ y)
    (hflat : CommDGAlgCat.IsFlatMap (F.map f.base).hom)
    (hf : f.map.semilinear.IsSemilinearBaseChange) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((DGModulePair.sectionMap (toPair π)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have he : SemifreePair.edge (resolvedMap π f) =
      (DGModulePair.sectionMap (toPair π)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
    rw [DGModulePair.sectionMap_app_one]
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine he ▸ (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange
    (resolvedMap π f) hflat).2 fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact isSemilinearBaseChange_resolvedMap π hπ f hf
  · have := subsingleton_homology_resolved π x hn
    have := subsingleton_homology_resolved π y hn
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _

end IndexedModule

end DerivedGeometry

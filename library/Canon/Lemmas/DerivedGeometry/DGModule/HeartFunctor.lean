import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars

/-!
# Modules over the homology in degree zero as dg modules

Every module over the homology in degree zero of a semifree algebra is the homology of a dg module
without homology in other degrees.  This is a functor to the homotopy category of dg modules, and
the maps from the algebra to such a dg module are the elements of the module.

## Main definitions and results

* `DerivedGeometry.heartFunctor`: the functor.
* `DerivedGeometry.heartElements`: elements as maps, natural (`heartElements_comp_map`) and linear
  (`heartElements_scalarEnd_comp`).
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A semifree module with a given homology in degree zero alone. -/
def heartModule (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) : SemifreeModule R.1.obj :=
  (exists_semifree_of_zeroHomologyModule R.2.deg_eq_bot V).choose

omit [Algebra ℚ k] in
/-- It has no homology in the other degrees. -/
theorem homologyVanishes_heartModule (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) {i : ℤ}
    (hi : i ≠ 0) : (heartModule R V).toDGModule.HomologyVanishes i :=
  (exists_semifree_of_zeroHomologyModule R.2.deg_eq_bot V).choose_spec.1 i hi

/-- Its homology in degree zero. -/
def heartModuleEquiv (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) :
    (heartModule R V).toDGModule.homology 0 ≃ₗ[CommDGAlgCat.zeroHomology R.1] V :=
  (exists_semifree_of_zeroHomologyModule R.2.deg_eq_bot V).choose_spec.2.some

variable {R}

omit [Algebra ℚ k] in
/-- Composites of classes act by composites on homology. -/
theorem homologyZeroMap_homComp {M N P : DGModule R.1.obj} (y : homHomology N P 0)
    (x : homHomology M N 0) :
    homologyZeroMap (homComp (add_zero 0) y x) = homologyZeroMap y ∘ₗ homologyZeroMap x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    induction y using QuotientAddGroup.induction_on with
    | H d =>
      refine LinearMap.ext fun z => ?_
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
      rfl

omit [Algebra ℚ k] in
/-- The identity acts by the identity. -/
theorem homologyZeroMap_homId (M : DGModule R.1.obj) :
    homologyZeroMap (homId M) = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  rfl

variable (R)

/-- Maps between modules with homology in degree zero alone. -/
def heartHomEquiv (V W : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) :
    homHomology (heartModule R V).toDGModule (heartModule R W).toDGModule 0 ≃
      (V →ₗ[CommDGAlgCat.zeroHomology R.1] W) :=
  (Equiv.ofBijective _ (SemifreeModule.homologyZeroMap_bijective R.2.deg_eq_bot
    (fun _ hm => homologyVanishes_heartModule R V hm.ne)
    fun _ hm => homologyVanishes_heartModule R W hm.ne')).trans
      (LinearEquiv.arrowCongr (heartModuleEquiv R V) (heartModuleEquiv R W)).toEquiv

omit [Algebra ℚ k] in
/-- The map on homology of a map. -/
theorem heartHomEquiv_apply (V W : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1))
    (y : homHomology (heartModule R V).toDGModule (heartModule R W).toDGModule 0) :
    heartHomEquiv R V W y = (heartModuleEquiv R W).toLinearMap ∘ₗ homologyZeroMap y ∘ₗ
      (heartModuleEquiv R V).symm.toLinearMap :=
  rfl

/-- **The modules over homology in degree zero as dg modules**, up to homotopy. -/
def heartFunctor : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) ⥤
    SSet.hoFunctor.obj (moduleCategory R) where
  obj V := SSet.hoObj (moduleObject R (heartModule R V))
  map {V W} f := hoClass ((heartHomEquiv R V W).symm f.hom)
  map_id V := by
    rw [← hoClass_homId]
    refine congrArg hoClass ((heartHomEquiv R V V).symm_apply_eq.2 ?_)
    rw [heartHomEquiv_apply, homologyZeroMap_homId]
    ext x
    simp
  map_comp {V W X} f g := by
    rw [← hoClass_homComp]
    refine congrArg hoClass ((heartHomEquiv R V X).symm_apply_eq.2 ?_)
    obtain ⟨y, hy⟩ := (heartHomEquiv R V W).surjective f.hom
    obtain ⟨z, hz⟩ := (heartHomEquiv R W X).surjective g.hom
    rw [← hy, ← hz, Equiv.symm_apply_apply, Equiv.symm_apply_apply, heartHomEquiv_apply,
      homologyZeroMap_homComp, ModuleCat.hom_comp, ← hy, ← hz, heartHomEquiv_apply,
      heartHomEquiv_apply]
    ext x
    simp

section Elements

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]

/-- The elements of a module as maps from the algebra. -/
def heartElements (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) :
    ((SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶ (heartFunctor R).obj V) ≃+ V :=
  letI := moduleCategoryLinear R
  ((hoUnitHomologyEquiv (R := R) 0 (heartModule R V)).trans (heartModuleEquiv R V)).toAddEquiv

variable {R}

/-- The element of the class of a map of dg modules. -/
theorem heartElements_hoClass (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1))
    (x : homHomology ((SemifreeModule.unit R.1.obj).shift 0).toDGModule
      (heartModule R V).toDGModule 0) :
    heartElements R V (hoClass x) = heartModuleEquiv R V (unitEvaluation R 0 _ x) :=
  congrArg (fun y => heartModuleEquiv R V (unitEvaluation R 0 _ y)) (hoHomEquiv.symm_apply_apply x)

/-- The elements are natural. -/
theorem heartElements_comp_map {V W : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)} (f : V ⟶ W)
    (a : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶ (heartFunctor R).obj V) :
    heartElements R W (a ≫ (heartFunctor R).map f) = f (heartElements R V a) := by
  obtain ⟨x, rfl⟩ := hoClass_bijective.2 a
  obtain ⟨y, hy⟩ := (heartHomEquiv R V W).surjective f.hom
  have h : (heartFunctor R).map f = hoClass y :=
    congrArg hoClass ((heartHomEquiv R V W).symm_apply_eq.2 hy.symm)
  have h0 : hoClass x ≫ (heartFunctor R).map f = hoClass (homComp (add_zero 0) y x) :=
    (congrArg (hoClass x ≫ ·) h).trans (hoClass_homComp y x).symm
  refine (congrArg (heartElements R W) h0).trans ?_
  rw [heartElements_hoClass, heartElements_hoClass]
  have h1 : unitEvaluation R 0 _ (homComp (add_zero 0) y x) =
      homologyZeroMap y (unitEvaluation R 0 _ x) := by
    induction x using QuotientAddGroup.induction_on with
    | H c =>
      induction y using QuotientAddGroup.induction_on with
      | H d => rfl
  have h2 : f (heartModuleEquiv R V (unitEvaluation R 0 _ x)) =
      heartHomEquiv R V W y (heartModuleEquiv R V (unitEvaluation R 0 _ x)) :=
    congrArg (fun g => g (heartModuleEquiv R V (unitEvaluation R 0 _ x))) hy.symm
  rw [h1, h2, heartHomEquiv_apply]
  simp

/-- Scalars act on elements. -/
theorem heartElements_scalarEnd_comp (V : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1))
    (t : CommDGAlgCat.zeroHomology R.1)
    (a : (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶ (heartFunctor R).obj V) :
    heartElements R V (scalarEnd t _ ≫ a) = t • heartElements R V a :=
  letI := moduleCategoryLinear R
  ((hoUnitHomologyEquiv (R := R) 0 (heartModule R V)).trans (heartModuleEquiv R V)).map_smul t a

omit [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))] in
instance : (heartFunctor R).PreservesZeroMorphisms where
  map_zero V W := by
    have h : (heartHomEquiv R V W).symm 0 = 0 := (heartHomEquiv R V W).symm_apply_eq.2 (by
      rw [heartHomEquiv_apply, map_zero, LinearMap.zero_comp, LinearMap.comp_zero])
    exact (congrArg hoClass h).trans hoClass_zero

end Elements

end DerivedGeometry

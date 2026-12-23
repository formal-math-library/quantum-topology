import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.UniversalClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.PairClasses

/-!
# Classes of degree zero of the crystal of a module

The crystal of a module `N` over the differential operators of `R`, in degree zero, is at each
classical point with algebra `A` a dg module whose classes of degree zero map to `A ⊗ N`. The maps
are natural, for transport along maps of points, and bijective at the universal point.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.modulePairs`: the modules at the points.
* `DerivedGeometry.SmoothCrystals.PointModels.moduleValue`: the map to `A ⊗ N`.
* `DerivedGeometry.SmoothCrystals.PointModels.moduleValue_map`: it is natural.
* `DerivedGeometry.SmoothCrystals.PointModels.bijective_moduleClass_universal`: it is bijective at
  the universal point.
* `DerivedGeometry.SmoothCrystals.PointModels.homVertexEquiv_crystalSections`: the modules are the
  values of the crystal.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DirectSum InfinityCat

namespace DerivedGeometry.DGModule

/-- The differential of a complex on the sum of its terms, in degree zero. -/
theorem sumDifferential_apply_zero {A : Type u} [CommRing A]
    (L : CochainComplex (ModuleCat.{u} A) ℤ) (y : ⨁ n : ℤ, L.X (-n)) :
    (sumDifferential L y) 0 = (L.d (-1) (-0)).hom (y 1) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, DirectSum.add_apply, hy, hy']
  | of n y =>
    rw [sumDifferential_of]
    by_cases hn : n = 1
    · subst hn
      exact (DirectSum.of_eq_same (β := fun n : ℤ => L.X (-n)) 0 _).trans
        (congrArg (L.d (-1) (-0)).hom (DirectSum.of_eq_same (β := fun n : ℤ => L.X (-n)) 1 y).symm)
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn),
        map_zero]

end DerivedGeometry.DGModule

namespace DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  (N : ModuleCat.{u} (differentialOperators k R))

/-- A module over the operators, as a complex in degree zero. -/
abbrev singleComplex : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N

/-- The semifree resolution of a module over the operators. -/
abbrev singleResolution : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj (singleComplex N)

/-- The crystal of a module in degree zero at the classical points. -/
def modulePairs : ClassicalPoint k R ⥤ SemifreePair k :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj (singleComplex N)) ⋙
    (𝟭 (ClassicalPoint k R)).prod
      (CochainComplex.SemifreeResolution.functor (differentialOperators k R)) ⋙
        Q.crystal ⋙ DGModulePair.resolution k

/-- The resolution of a module, in degree zero, maps to the module. -/
def resolutionToModule : (singleResolution N).X (-0) ⟶ N :=
  ((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
      (singleComplex N)).f (-0) ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom

/-- The value in `A ⊗ N` of an element of the crystal of `N`. -/
def moduleValue (z : ClassicalPoint k R) :
    ((Q.modulePairs N).obj z).module.toDGModule.carrier →+ z.alg ⊗[R] N :=
  ((fibreHom (𝟙 z) (resolutionToModule N)).toAddMonoidHom.comp
    (DirectSum.component z.alg ℤ
      (fun n : ℤ => (fibreComplex z (singleResolution N)).X (-n)) 0).toAddMonoidHom).comp
    (DGModuleOver.resolutionMap
      (Q.crystalObj (z, singleResolution N)).toDGModuleOver).map.toLinearMap.toAddMonoidHom

variable {Q N} {z w : ClassicalPoint k R}

/-- Maps of modules at one point. -/
theorem fibreHom_id_tmul {M M' : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ M')
    (a : z.alg) (m : M) : fibreHom (𝟙 z) u (a ⊗ₜ[R] m) = a ⊗ₜ[R] u.hom m :=
  congrArg (LinearMap.lTensor z.alg (functionsMap u))
    (transport_refl M (mulOperator_smul _) (A := z.alg) algebraMap_mem_operators _)

/-- The map from the resolution kills the image of the differential. -/
theorem fibreHom_fibreDifferential (y : z.alg ⊗[R] (singleResolution N).X (-1)) :
    fibreHom (𝟙 z) (resolutionToModule N) (fibreDifferential z _ (-1) (-0) y) = 0 := by
  let f := fibreHom (𝟙 z) (resolutionToModule N)
  let D := fibreDifferential z (singleResolution N) (-1) (-0)
  change f (D y) = 0
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]
  | tmul a m =>
    refine (fibreHom_id_tmul _ _ _).trans ((congrArg (a ⊗ₜ[R] ·) ?_).trans (tmul_zero _ a))
    let π := (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
      (singleComplex N)
    have h : π.f (-1) ≫ (singleComplex N).d (-1) (-0) = _ ≫ π.f (-0) := π.comm _ _
    rw [HomologicalComplex.single_obj_d, Limits.comp_zero] at h
    exact (congrArg (fun g => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom.hom
      (g.hom m)) h.symm).trans (map_zero _)

/-- **The values are natural** for transport along maps of points. -/
theorem moduleValue_map (f : z ⟶ w) (x : ((Q.modulePairs N).obj z).module.toDGModule.carrier) :
    Q.moduleValue N w (DGModuleOver.Hom.apply ((Q.modulePairs N).map f) x) =
      fibreHom f (𝟙 N) (Q.moduleValue N z x) := by
  let K := singleResolution N
  let φ : K ⟶ K := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).map (𝟙 _)
  have h := congrArg (fun g => DGModuleOver.Hom.apply g x) (DGModuleOver.resolutionMap_naturality
    (Q.crystalMap (p := (z, K)) (q := (w, K)) (f, φ)))
  refine (congrArg (fun y : ⨁ n : ℤ, (fibreComplex w K).X (-n) =>
    fibreHom (𝟙 w) (resolutionToModule N) (y 0)) h).trans ?_
  let y : ⨁ n : ℤ, (fibreComplex z K).X (-n) :=
    (DGModuleOver.resolutionMap (Q.crystalObj (z, K)).toDGModuleOver).apply x
  have hy : (DGModule.sumMap f.toAlgHom (fibreMap f φ) y) 0 = fibreMap f φ (-0) (y 0) :=
    DirectSum.map_apply _ 0 y
  refine (congrArg (fibreHom (𝟙 w) (resolutionToModule N)) hy).trans ?_
  refine (fibreHom_comp f (𝟙 w) (φ.f (-0)) (resolutionToModule N) (y 0)).symm.trans
    (Eq.trans ?_ (fibreHom_comp (𝟙 z) f (resolutionToModule N) (𝟙 N) (y 0)))
  refine congrArg₂ (fun (g : z ⟶ w) (u : K.X (-0) ⟶ N) => fibreHom g u (y 0))
    ((Category.comp_id f).trans (Category.id_comp f).symm) ?_
  rw [show φ = 𝟙 K from CategoryTheory.Functor.map_id _ _]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The values are semilinear. -/
theorem moduleValue_smul (a : ((Q.modulePairs N).obj z).alg.1.obj.carrier)
    (x : ((Q.modulePairs N).obj z).module.toDGModule.carrier) :
    Q.moduleValue N z (a • x) = (Q.aug z).toAlgHom a • Q.moduleValue N z x := by
  let K := singleResolution N
  let ρ := (DGModuleOver.resolutionMap (Q.crystalObj (z, K)).toDGModuleOver).map.toLinearMap
  have h : (ρ (a • x) : ⨁ n : ℤ, (fibreComplex z K).X (-n)) =
      (show z.alg from (Q.aug z).toAlgHom a) •
        (show ⨁ n : ℤ, (fibreComplex z K).X (-n) from ρ x) :=
    ρ.map_smul a x
  refine (congrArg (fun y : ⨁ n : ℤ, (fibreComplex z K).X (-n) =>
    fibreHom (𝟙 z) (resolutionToModule N) (y 0)) h).trans ?_
  exact (fibreHom (𝟙 z) (resolutionToModule N)).map_smulₛₗ _ _

/-- The values of boundaries are zero. -/
theorem moduleValue_d (x : ((Q.modulePairs N).obj z).module.toDGModule.carrier) :
    Q.moduleValue N z (((Q.modulePairs N).obj z).module.toDGModule.d x) = 0 := by
  let K := singleResolution N
  let ρ := DGModuleOver.resolutionMap (Q.crystalObj (z, K)).toDGModuleOver
  have h : (ρ.map.toLinearMap (((Q.modulePairs N).obj z).module.toDGModule.d x) :
      ⨁ n : ℤ, (fibreComplex z K).X (-n)) =
        DGModule.sumDifferential (fibreComplex z K) (ρ.map.toLinearMap x) :=
    ρ.map.map_d x
  refine (congrArg (fun y : ⨁ n : ℤ, (fibreComplex z K).X (-n) =>
    fibreHom (𝟙 z) (resolutionToModule N) (y 0)) h).trans ?_
  exact (congrArg (fibreHom (𝟙 z) (resolutionToModule N))
    (DGModule.sumDifferential_apply_zero (fibreComplex z K) _)).trans (fibreHom_fibreDifferential _)

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
variable (Q) in
/-- The classes of degree zero of the model of a point, to its algebra. -/
def homologyAug (z : ClassicalPoint k R) : (Q.alg.obj z).1.zeroHomology →ₐ[k] z.alg :=
  Ideal.Quotient.liftₐ (CommDGAlgCat.zeroBoundaries (Q.alg.obj z).1)
    ((Q.aug z).toAlgHom.comp (CommDGAlgCat.zeroCycles (Q.alg.obj z).1).val) fun x hx => by
      obtain ⟨c, -, hc⟩ := hx
      exact (congrArg (Q.aug z).toAlgHom hc.symm).trans ((Q.aug z).map_d c)

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- **For resolved models** these classes are the algebra of the point. -/
theorem bijective_homologyAug (hQ : Q.IsResolved) (z : ClassicalPoint k R) :
    Function.Bijective (Q.homologyAug z) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun r => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, -, hdc⟩ := hQ.acyclic_kernel z 1 y.1 (by simpa using y.2.1) hx y.2.2
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨c, hc, hdc⟩
  · obtain ⟨a, ha, e⟩ := hQ.surjective z 0 r
      (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) (A := z.alg) r)
    have hd : (Q.alg.obj z).1.obj.d a = 0 := by
      have h := (Q.alg.obj z).1.obj.d_mem ha
      rwa [(Q.alg.obj z).2.deg_eq_bot _ (by omega), Submodule.mem_bot] at h
    exact ⟨Ideal.Quotient.mk _ ⟨a, ha, hd⟩, e⟩

variable (Q N) in
/-- **The classes of degree zero of the crystal of a module** have values in `A ⊗ N`. -/
def moduleClass (z : ClassicalPoint k R) :
    ((Q.modulePairs N).obj z).module.toDGModule.homology 0 →+ z.alg ⊗[R] N :=
  QuotientAddGroup.lift _ ((Q.moduleValue N z).comp
    (((Q.modulePairs N).obj z).module.toDGModule.cycles 0).subtype) fun x hx => by
      obtain ⟨y, -, hy⟩ := AddSubgroup.mem_map.1 hx
      exact (congrArg (Q.moduleValue N z) hy.symm).trans (moduleValue_d y)

/-- The values are semilinear. -/
theorem moduleClass_smul (c : ((Q.modulePairs N).obj z).alg.1.zeroHomology)
    (v : ((Q.modulePairs N).obj z).module.toDGModule.homology 0) :
    Q.moduleClass N z (c • v) = Q.homologyAug z c • Q.moduleClass N z v := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  exact moduleValue_smul a.1 x.1

/-- The values are natural for transport. -/
theorem moduleClass_map (f : z ⟶ w) (v : ((Q.modulePairs N).obj z).module.toDGModule.homology 0) :
    Q.moduleClass N w (SemifreePair.pushClass ((Q.modulePairs N).map f) v) =
      fibreHom f (𝟙 N) (Q.moduleClass N z v) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
  exact (congrArg (Q.moduleClass N w) (SemifreePair.pushClass_mk _ x)).trans (moduleValue_map f x.1)

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- Multiples in the fibre at a point. -/
theorem algebraMap_smul_one_tmul (r : R) (m : N) :
    algebraMap R z.alg r • ((1 : z.alg) ⊗ₜ[R] m) =
      1 ⊗ₜ[R] ((mulOperator r : differentialOperators k R) • m) := by
  refine (TensorProduct.smul_tmul' (algebraMap R z.alg r) (1 : z.alg) m).trans ?_
  rw [smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]
  rfl

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The fibre at the universal point is the module. -/
theorem bijective_one_tmul (M : ModuleCat.{u} (differentialOperators k R)) :
    Function.Bijective fun m : M => (1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R] m := by
  refine (Function.Bijective.of_comp_iff' (bijective_lid M) _).1 ?_
  exact (congrArg Function.Bijective (funext fun m : M =>
    (TensorProduct.lid_tmul m (1 : R)).trans (one_smul R m))).mpr Function.bijective_id

/-- At the universal point the value is that of the map to the sum of the restricted complex. -/
theorem moduleValue_universal (x : ((Q.modulePairs N).obj
    (ClassicalPoint.universal k R)).module.toDGModule.carrier) :
    Q.moduleValue N (ClassicalPoint.universal k R) x = 1 ⊗ₜ[R]
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom.hom
        (show (singleComplex N).X 0 from (show ⨁ n : ℤ, (Q.restrictedComplex.obj
          (singleComplex N)).X n from (Q.toRestrictedSum (singleComplex N)).toLinearMap x) 0) := by
  let K := singleResolution N
  let y : ⨁ n : ℤ, (fibreComplex (ClassicalPoint.universal k R) K).X (-n) :=
    (DGModuleOver.resolutionMap
      (Q.crystalObj (ClassicalPoint.universal k R, K)).toDGModuleOver).apply x
  obtain ⟨m, hm⟩ : ∃ m : K.X (-0), y 0 = 1 ⊗ₜ[R] m :=
    ((bijective_one_tmul (K.X (-0))).2 (y 0)).imp fun _ h => h.symm
  refine (congrArg (fibreHom (𝟙 _) (resolutionToModule N)) hm).trans
    ((fibreHom_id_tmul _ _ _).trans (congrArg (1 ⊗ₜ[R] ·) ?_))
  let π := (CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
    (singleComplex N)
  have h₁ : (Q.fibreSumHom K y) 0 = m :=
    (DirectSum.map_apply _ 0 y).trans ((congrArg (fun c => TensorProduct.lid R (K.X (-0)) c)
      hm).trans ((TensorProduct.lid_tmul m (1 : R)).trans (one_smul R m)))
  refine congrArg (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom.hom
    (Eq.trans (congrArg (π.f (-0)).hom h₁.symm) ?_)
  exact (DirectSum.lmap_apply (fun n => ((Q.restrictedComplex.map π).f n).hom)
    (Q.fibreSumHom K y) 0).symm

/-- **At the universal point the classes of degree zero are the module.** -/
theorem bijective_moduleClass_universal :
    Function.Bijective (Q.moduleClass N (ClassicalPoint.universal k R)) := by
  let M := Q.restrictedComplex.obj (singleComplex N)
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N
  let T := Q.toRestrictedSum (singleComplex N)
  obtain ⟨hs, hi⟩ := quasiIsomorphisms_toRestrictedSum (Q := Q) (singleComplex N) 0
  have hS : ∀ j : ℤ, j ≠ 0 → ∀ e : (singleComplex N).X j, e = 0 := fun j hj e =>
    (ModuleCat.isZero_iff_subsingleton.1 (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) 0 N j hj)).elim _ _
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (hi x.1 x.2 ?_))
    obtain ⟨c, (hc : inSum M 0 c = T.toLinearMap x.1)⟩ := T.map_mem x.2.1
    have h : (1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R]
        i.hom.hom (show (singleComplex N).X 0 from (inSum M 0 c) 0) = 0 :=
      (congrArg (fun t : ⨁ n : ℤ, M.X n => (1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R]
        i.hom.hom (show (singleComplex N).X 0 from t 0)) hc).trans
          ((moduleValue_universal x.1).symm.trans hv)
    have h' : i.hom.hom (show (singleComplex N).X 0 from c) = 0 := by
      refine (congrArg i.hom.hom (DirectSum.of_eq_same (β := fun n => M.X n) 0 c).symm).trans ?_
      refine Eq.trans ?_ ((congrArg (TensorProduct.lid R N) h).trans (map_zero _))
      exact ((TensorProduct.lid_tmul _ (1 : R)).trans (one_smul R _)).symm
    have h'' : c = 0 := (ConcreteCategory.congr_hom i.hom_inv_id c).symm.trans
      ((congrArg i.inv.hom h').trans (map_zero _))
    rw [← hc, h'', map_zero]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := (bijective_one_tmul N).2 c
    let e : M.X 0 := show (singleComplex N).X 0 from i.inv.hom n
    obtain ⟨x, hx, _, ⟨b, rfl⟩, hy⟩ := hs (inSum M 0 e) ⟨⟨e, rfl⟩, (sumD_inSum _ 0 _).trans
      ((congrArg (inSum M (0 - 1)) (hS _ (by norm_num) _)).trans (map_zero _))⟩
    have hb : b = 0 := hS _ (by norm_num) b
    refine ⟨QuotientAddGroup.mk ⟨x, hx⟩, (moduleValue_universal x).trans
      (congrArg (1 ⊗ₜ[R] ·) ?_)⟩
    have hT : T.toLinearMap x = inSum M 0 e := by
      refine sub_eq_zero.1 (hy.symm.trans ?_)
      exact (congrArg (fun b => (Q.restrictedSum.obj (singleComplex N)).d (inSum M (0 + 1) b))
        hb).trans ((congrArg (Q.restrictedSum.obj (singleComplex N)).d (map_zero _)).trans
          (map_zero _))
    refine (congrArg (fun t : ⨁ n : ℤ, M.X n => i.hom.hom (show (singleComplex N).X 0 from t 0))
      hT).trans ((congrArg i.hom.hom (DirectSum.of_eq_same (β := fun n => M.X n) 0 e)).trans ?_)
    exact ConcreteCategory.congr_hom i.inv_hom_id n

end DerivedGeometry.SmoothCrystals.PointModels

namespace DerivedGeometry.SmoothCrystals.PointModels

open Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory

attribute [local instance] functionsModule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {Q : PointModels k R}
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  (N : ModuleCat.{u} (differentialOperators k R))

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The crystal of one complex at the points. -/
theorem lift_const_pointPairs (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ L)) ≫ pointPairs =
      nerveMap (Functor.prod' (𝟭 (ClassicalPoint k R)) ((Functor.const _).obj L)) := by
  ext d x
  rfl

/-- The crystal of a module in degree zero is the family of its modules. -/
theorem lift_const_resolvedComparison :
    CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (ComposableArrows.mk₀ (singleComplex N))) ≫ pointPairs ≫
        Q.resolvedComparison =
      nerveMap (Q.modulePairs N) ≫ SemifreePair.toFamily k := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.resolvedComparison)
    (lift_const_pointPairs _)).trans ?_)
  rfl

variable [Algebra ℚ k]

/-- **The values of the crystal of a module in degree zero.** -/
theorem homVertexEquiv_crystalSections (hQ : Q.IsResolved) :
    (homVertexEquiv _ _).symm ((crystalSections hQ).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (singleComplex N))).1.1.1 =
      nerveMap (Q.modulePairs N) ≫ SemifreePair.toFamily k := by
  let y : (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)) _⦋0⦌ :=
    ComposableArrows.mk₀ (singleComplex N)
  obtain ⟨h, hh⟩ : ∃ h, h = (exists_crystalTuples hQ).choose := ⟨_, rfl⟩
  have h₁ : MonoidalClosed.uncurry (h ≫ (coCartesianSections (moduleFamilyProj k)
      (Q.pointAlgebras ▷ NFin.{u + 1})).ι ≫ fst _ _) = pointPairs ≫ Q.resolvedComparison :=
    hh ▸ (exists_crystalTuples hQ).choose_spec.1
  have e₀ : crystalSections hQ ≫ (underlying _).ι = h :=
    (Subcomplex.lift_ι _ _).trans hh.symm
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app e₀ (op ⦋0⦌)) y
  rw [NatTrans.comp_app_apply] at e
  have e₂ := homVertexEquiv_symm_app_eq_lift_comp_uncurry (h ≫
    (coCartesianSections (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})).ι ≫ fst _ _) y
  rw [h₁] at e₂
  refine Eq.trans ?_ (e₂.trans (lift_const_resolvedComparison N))
  exact congrArg (fun t => (homVertexEquiv _ _).symm t.1.1) e

end DerivedGeometry.SmoothCrystals.PointModels

end

import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.ResolutionFunctor

/-!
# Semifree modules and complexes over homology in degree zero

For a commutative dg algebra `R` without negative degrees whose homology is that in degree zero,
base change to `H₀(R)` from semifree modules to complexes and the resolution of restriction back
are inverse up to natural quasi-isomorphisms.

## Main definitions

* `DerivedGeometry.zeroBaseChange hA`: semifree modules to complexes;
* `DerivedGeometry.zeroResolution hA`: complexes to semifree modules;
* `DerivedGeometry.zeroResolutionCounit`, `DerivedGeometry.toResolvedBaseChange`,
  `DerivedGeometry.resolvedCounit`: the natural quasi-isomorphisms.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

namespace DGModule

variable {k : Type u} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B)

/-- A map, restricted along a map of algebras. -/
def restrictHom {M N : DGModule B} (f : M ⟶ N) :
    M.restrictScalars φ ⟶ N.restrictScalars φ where
  toLinearMap :=
    { toFun := fun x => f.toLinearMap x
      map_add' := f.toLinearMap.map_add
      map_smul' := fun a x => f.toLinearMap.map_smul (φ.toAlgHom a) x }
  map_mem := f.map_mem
  map_d := f.map_d

/-- Restriction of scalars, as a functor. -/
def restrictFunctor : DGModule B ⥤ DGModule A where
  obj := restrictScalars φ
  map f := restrictHom φ f

theorem quasiIsomorphisms_restrictHom {M N : DGModule B} {f : M ⟶ N}
    (hf : quasiIsomorphisms B f) : quasiIsomorphisms A (restrictHom φ f) :=
  hf

theorem of_quasiIsomorphisms_restrictHom {M N : DGModule B} {f : M ⟶ N}
    (hf : quasiIsomorphisms A (restrictHom φ f)) : quasiIsomorphisms B f :=
  hf

/-- The map out of a base change that extends a map into a restriction. -/
noncomputable def baseChangeLift {M : SemifreeModule A} {P : DGModule B}
    (f : M.toDGModule ⟶ P.restrictScalars φ) : (M.baseChange φ).toDGModule ⟶ P :=
  (M.baseChange φ).lift (fun i => f.toLinearMap (M.gen i).val)
    (fun i => f.map_mem (M.gen_mem i))
    (fun i => (M.d_apply_gen f i).trans
      (M.map_extend φ (P := P.restrictScalars φ) (Q := P) (AddMonoidHom.id P.carrier)
        (fun _ _ => rfl) _ _))

/-- It is the map on the generators. -/
theorem baseChangeLift_gen {M : SemifreeModule A} {P : DGModule B}
    (f : M.toDGModule ⟶ P.restrictScalars φ) (i : M.basis) :
    (baseChangeLift φ f).toLinearMap ((M.baseChange φ).gen i).val = f.toLinearMap (M.gen i).val :=
  (M.baseChange φ).lift_gen _ _ _ i

/-- It extends the map. -/
theorem toBaseChangeHom_baseChangeLift {M : SemifreeModule A} {P : DGModule B}
    (f : M.toDGModule ⟶ P.restrictScalars φ) :
    toBaseChangeHom φ M ≫ restrictHom φ (baseChangeLift φ f) = f := by
  refine M.hom_ext fun i => ?_
  exact (congrArg (baseChangeLift φ f).toLinearMap (M.toBaseChange_gen φ i)).trans
    (baseChangeLift_gen φ f i)

/-- `m ↦ 1 ⊗ m` is natural. -/
theorem toBaseChangeHom_naturality {M N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule) :
    f ≫ toBaseChangeHom φ N =
      toBaseChangeHom φ M ≫ restrictHom φ (SemifreeModule.baseChangeHom φ f) :=
  DGModule.hom_ext fun x => (SemifreeModule.baseChangeHom_toBaseChange φ f x).symm

/-- The extensions are natural. -/
theorem baseChangeLift_naturality {M N : SemifreeModule A} {P Q : DGModule B}
    (f : M.toDGModule ⟶ N.toDGModule) (g : P ⟶ Q)
    (p : M.toDGModule ⟶ P.restrictScalars φ) (q : N.toDGModule ⟶ Q.restrictScalars φ)
    (h : f ≫ q = p ≫ restrictHom φ g) :
    SemifreeModule.baseChangeHom φ f ≫ baseChangeLift φ q = baseChangeLift φ p ≫ g := by
  refine (M.baseChange φ).hom_ext fun i => ?_
  refine (congrArg (baseChangeLift φ q).toLinearMap
    (SemifreeModule.baseChangeHom_gen φ f i)).trans ?_
  refine Eq.trans ?_ (congrArg g.toLinearMap (baseChangeLift_gen φ p i)).symm
  refine Eq.trans ?_ (congrArg (fun e => e.toLinearMap (M.gen i).val) h)
  exact congrArg (fun e => e.toLinearMap (f.toLinearMap (M.gen i).val))
    (toBaseChangeHom_baseChangeLift φ q)

/-- The extension of a quasi-isomorphism is one, if `m ↦ 1 ⊗ m` is. -/
theorem quasiIsomorphisms_baseChangeLift {M : SemifreeModule A} {P : DGModule B}
    {f : M.toDGModule ⟶ P.restrictScalars φ}
    (hM : quasiIsomorphisms A (toBaseChangeHom φ M)) (hf : quasiIsomorphisms A f) :
    quasiIsomorphisms B (baseChangeLift φ f) :=
  of_quasiIsomorphisms_restrictHom φ <| (quasiIsomorphisms A).of_precomp _ _ hM
    (by rwa [toBaseChangeHom_baseChangeLift])

end DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (hA : ∀ m < 0, R.obj.deg m = ⊥)

/-- Base change of semifree modules to dg modules over `H₀(R)`. -/
noncomputable def zeroBaseChangeModule :
    SemifreeModuleCat R.obj ⥤ DGModule (zeroHomologyAlgebra R) where
  obj M := (M.baseChange (toZeroHomologyHom hA)).toDGModule
  map f := SemifreeModule.baseChangeHom (toZeroHomologyHom hA) f.hom
  map_id _ := SemifreeModule.baseChangeHom_id _
  map_comp f g := SemifreeModule.baseChangeHom_comp _ f.hom g.hom

/-- Base change of semifree modules to complexes of `H₀(R)`-modules. -/
noncomputable def zeroBaseChange :
    SemifreeModuleCat R.obj ⥤
      ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ :=
  zeroBaseChangeModule hA ⋙ degComplexFunctor R

/-- A semifree resolution of a complex of `H₀(R)`-modules, functorially. -/
noncomputable def zeroResolution :
    ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ ⥤ SemifreeModuleCat R.obj :=
  (sumComplexFunctor R ⋙ DGModule.restrictFunctor (toZeroHomologyHom hA)) ⋙
    DGModule.resolutionFunctor R.obj

/-- The resolution respects quasi-isomorphisms. -/
theorem quasiIsomorphisms_zeroResolution_map
    {C D : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ} (φ : C ⟶ D)
    [QuasiIso φ] :
    SemifreeModuleCat.quasiIsomorphisms R.obj ((zeroResolution hA).map φ) :=
  DGModule.quasiIsomorphisms_resolutionFunctor_map
    (DGModule.quasiIsomorphisms_restrictHom _ (quasiIsomorphisms_sumMap φ))

/-- The resolved complex, base changed, back to the complex. -/
noncomputable def zeroResolutionCounitApp
    (C : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ) :
    (zeroResolution hA ⋙ zeroBaseChange hA).obj C ⟶ C :=
  degChainMap (DGModule.baseChangeLift (toZeroHomologyHom hA)
    ((DGModule.resolutionCounit R.obj).app _)) ≫ (degSumCounit R).app C

/-- The resolved complex, base changed, maps naturally back to the complex. -/
noncomputable def zeroResolutionCounit : zeroResolution hA ⋙ zeroBaseChange hA ⟶ 𝟭 _ where
  app := zeroResolutionCounitApp hA
  naturality C D φ := by
    have h := DGModule.baseChangeLift_naturality (toZeroHomologyHom hA)
      ((zeroResolution hA).map φ).hom ((sumComplexFunctor R).map φ)
      ((DGModule.resolutionCounit R.obj).app _) ((DGModule.resolutionCounit R.obj).app _)
      ((DGModule.resolutionCounit R.obj).naturality
        ((sumComplexFunctor R ⋙ DGModule.restrictFunctor (toZeroHomologyHom hA)).map φ))
    have h' := congrArg (fun e => (degComplexFunctor R).map e) h
    simp only [Functor.map_comp] at h'
    show (degComplexFunctor R).map _ ≫ (degComplexFunctor R).map _ ≫ (degSumCounit R).app D =
      ((degComplexFunctor R).map _ ≫ (degSumCounit R).app C) ≫ φ
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (degSumCounit R).app D) h').trans
      ((Category.assoc _ _ _).trans ((congrArg _ ((degSumCounit R).naturality φ)).trans
        (Category.assoc _ _ _).symm)))

variable (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.obj).HomologyVanishes i)

include hR

/-- `m ↦ 1 ⊗ m` is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toBaseChangeHom (M : SemifreeModule R.obj) :
    DGModule.quasiIsomorphisms R.obj (DGModule.toBaseChangeHom (toZeroHomologyHom hA) M) :=
  (isAcyclicSurjection_toBaseChangeHom hA hR M).quasiIsomorphisms

/-- Base change respects quasi-isomorphisms. -/
theorem quasiIsomorphisms_zeroBaseChangeModule_map {M N : SemifreeModuleCat R.obj} {f : M ⟶ N}
    (hf : SemifreeModuleCat.quasiIsomorphisms R.obj f) :
    DGModule.quasiIsomorphisms (zeroHomologyAlgebra R) ((zeroBaseChangeModule hA).map f) := by
  refine DGModule.of_quasiIsomorphisms_restrictHom (toZeroHomologyHom hA) ?_
  refine (DGModule.quasiIsomorphisms R.obj).of_precomp _ _
    (quasiIsomorphisms_toBaseChangeHom hA hR M) ?_
  have h := (DGModule.quasiIsomorphisms R.obj).comp_mem f.hom _ hf
    (quasiIsomorphisms_toBaseChangeHom hA hR N)
  rwa [DGModule.toBaseChangeHom_naturality] at h

/-- Base change respects quasi-isomorphisms, read on complexes. -/
theorem quasiIso_zeroBaseChange_map {M N : SemifreeModuleCat R.obj} {f : M ⟶ N}
    (hf : SemifreeModuleCat.quasiIsomorphisms R.obj f) :
    QuasiIso ((zeroBaseChange hA).map f) :=
  quasiIso_degChainMap (quasiIsomorphisms_zeroBaseChangeModule_map hA hR hf)

/-- The counit is a quasi-isomorphism. -/
theorem quasiIso_zeroResolutionCounit_app
    (C : ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ) :
    QuasiIso ((zeroResolutionCounit hA).app C) := by
  have hp : DGModule.quasiIsomorphisms R.obj ((DGModule.resolutionCounit R.obj).app
      ((sumComplexFunctor R ⋙ DGModule.restrictFunctor (toZeroHomologyHom hA)).obj C)) :=
    DGModule.quasiIsomorphisms_resolutionCounit_app _
  have hl : DGModule.quasiIsomorphisms (zeroHomologyAlgebra R)
      (DGModule.baseChangeLift (toZeroHomologyHom hA) (M := (zeroResolution hA).obj C)
        ((DGModule.resolutionCounit R.obj).app _)) :=
    DGModule.quasiIsomorphisms_baseChangeLift _
      (quasiIsomorphisms_toBaseChangeHom hA hR ((zeroResolution hA).obj C)) hp
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ (quasiIso_degChainMap hl)
    (quasiIso_degSumCounit_app C)

omit hR

/-- A semifree module to the restriction of the sum of its base-changed complex. -/
noncomputable def toRestrictedBaseChange :
    inducedFunctor SemifreeModule.toDGModule ⟶
      (zeroBaseChange hA ⋙ sumComplexFunctor R) ⋙
        DGModule.restrictFunctor (toZeroHomologyHom hA) where
  app M := DGModule.toBaseChangeHom (toZeroHomologyHom hA) M ≫
    DGModule.restrictHom (toZeroHomologyHom hA)
      ((sumDegUnit R).app ((zeroBaseChangeModule hA).obj M))
  naturality M N f := by
    refine DGModule.hom_ext fun x => ?_
    refine (congrArg ((sumDegUnit R).app ((zeroBaseChangeModule hA).obj N)).toLinearMap
      (SemifreeModule.baseChangeHom_toBaseChange (toZeroHomologyHom hA) f.hom x).symm).trans ?_
    exact congrArg (fun g => g.toLinearMap (SemifreeModule.toBaseChange M (toZeroHomologyHom hA) x))
      ((sumDegUnit R).naturality ((zeroBaseChangeModule hA).map f))

/-- The resolution of a semifree module, to the resolution of its base change. -/
noncomputable def toResolvedBaseChange :
    inducedFunctor SemifreeModule.toDGModule ⋙ DGModule.resolutionFunctor R.obj ⟶
      zeroBaseChange hA ⋙ zeroResolution hA :=
  Functor.whiskerRight (toRestrictedBaseChange hA) (DGModule.resolutionFunctor R.obj)

include hR in
/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_toResolvedBaseChange_app (M : SemifreeModuleCat R.obj) :
    SemifreeModuleCat.quasiIsomorphisms R.obj ((toResolvedBaseChange hA).app M) :=
  DGModule.quasiIsomorphisms_resolutionFunctor_map
    ((DGModule.quasiIsomorphisms R.obj).comp_mem _ _
      (quasiIsomorphisms_toBaseChangeHom hA hR M)
      (DGModule.quasiIsomorphisms_restrictHom _ (quasiIsomorphisms_sumDegUnit_app _)))

variable (R) in
/-- The resolution of a semifree module maps naturally to it. -/
noncomputable def resolvedCounit :
    inducedFunctor SemifreeModule.toDGModule ⋙ DGModule.resolutionFunctor R.obj ⟶ 𝟭 _ where
  app M := InducedCategory.homMk ((DGModule.resolutionCounit R.obj).app M.toDGModule)
  naturality _ _ f := InducedCategory.hom_ext ((DGModule.resolutionCounit R.obj).naturality f.hom)

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_resolvedCounit_app (M : SemifreeModuleCat R.obj) :
    SemifreeModuleCat.quasiIsomorphisms R.obj ((resolvedCounit R).app M) :=
  DGModule.quasiIsomorphisms_resolutionCounit_app _

end DerivedGeometry

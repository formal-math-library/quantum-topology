/-
Base change of resolutions and localisation.
-/
import Canon.Lemmas.Algebra.Homology.LocalizedHomology
import Canon.Lemmas.Algebra.Homology.ResolutionTensor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RingHom.Flat

/-!
# Base change of resolutions and localisation

Let a square of rings be given by `f : R → S`, `f' : R' → S'`, a flat `R → R'` and a localisation
`S → S'`.  If a map of flat resolutions lies over the base change of the resolved module to `R'`,
then the induced map of the base changes along `f` and `f'` is a localisation in cohomology.  So
derived pullbacks of localised modules are localisations of derived pullbacks.

## Main results

* `CochainComplex.isLocalizedModule_homologyMap_baseChange`
-/

universe u

open CategoryTheory Limits HomologicalComplex
open ModuleCat
open scoped ChangeOfRings TensorProduct

noncomputable section

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
  (f : R →+* S) (f' : R' →+* S') (rA : R →+* R') (rB : S →+* S')

namespace ModuleCat

variable {M : ModuleCat.{u} R}

/-- An element as a generator of the base change: `y ↦ 1 ⊗ y`. -/
abbrev extendUnit (M : ModuleCat.{u} R) :
    M ⟶ (restrictScalars f).obj ((extendScalars.{u, u, u} f).obj M) :=
  (extendRestrictScalarsAdj f).unit.app M

/-- Maps out of a base change agree if they do on the generators. -/
theorem extendScalars_hom_ext {N : ModuleCat.{u} S} {α β : (extendScalars.{u, u, u} f).obj M ⟶ N}
    (h : ∀ y, α (extendUnit f M y) = β (extendUnit f M y)) : α = β :=
  ExtendScalars.hom_ext h

theorem extendScalars_map_extendUnit {M' : ModuleCat.{u} R} (g : M ⟶ M') (y : M) :
    (extendScalars.{u, u, u} f).map g (extendUnit f M y) = extendUnit f M' (g y) :=
  ExtendScalars.map_tmul f g 1 y

theorem counit_extendUnit (N : ModuleCat.{u} S) (y : (restrictScalars f).obj N) :
    (extendRestrictScalarsAdj.{u, u, u} f).counit.app N
      (extendUnit f ((restrictScalars f).obj N) y) = y :=
  extendRestrictScalarsAdj_counit_app_apply_one_tmul f N y

theorem homEquiv_symm_extendUnit {N : ModuleCat.{u} S} (m : M ⟶ (restrictScalars f).obj N)
    (y : M) :
    ((extendRestrictScalarsAdj.{u, u, u} f).homEquiv M N).symm m (extendUnit f M y) = m y :=
  (extendRestrictScalarsAdj_homEquiv_apply _ y).symm.trans
    (congrArg (fun g : M ⟶ (restrictScalars f).obj N => g y) (Equiv.apply_symm_apply _ m))

variable {f f' rA rB}

theorem eqToHom_extendUnit {g g' : R →+* S} (h : g = g') (M : ModuleCat.{u} R) (y : M) :
    (eqToHom (congrArg (fun g => extendScalars.{u, u, u} g) h)).app M (extendUnit g M y) =
      extendUnit g' M y := by
  subst h
  rfl

theorem extendScalarsComp_hom_extendUnit (g : S →+* S') (M : ModuleCat.{u} R) (y : M) :
    (extendScalarsComp f g).hom.app M (extendUnit (g.comp f) M y) =
      extendUnit g ((extendScalars f).obj M) (extendUnit f M y) :=
  extendScalarsComp_hom_app_one_tmul f g M y

/-- Base change along the two sides of a commutative square. -/
def extendScalarsSquareIso (comm : f'.comp rA = rB.comp f) :
    extendScalars.{u, u, u} f ⋙ extendScalars rB ≅ extendScalars rA ⋙ extendScalars f' :=
  (extendScalarsComp f rB).symm ≪≫
    eqToIso (congrArg (fun g => extendScalars.{u, u, u} g) comm.symm) ≪≫ extendScalarsComp rA f'

theorem extendScalarsSquareIso_hom_extendUnit (comm : f'.comp rA = rB.comp f)
    (M : ModuleCat.{u} R) (y : M) :
    (extendScalarsSquareIso comm).hom.app M
        (extendUnit rB ((extendScalars f).obj M) (extendUnit f M y)) =
      extendUnit f' ((extendScalars rA).obj M) (extendUnit rA M y) := by
  have h₁ : (extendScalarsComp f rB).inv.app M
      (extendUnit rB ((extendScalars f).obj M) (extendUnit f M y)) =
      extendUnit (rB.comp f) M y :=
    (congrArg ((extendScalarsComp f rB).inv.app M)
      (extendScalarsComp_hom_extendUnit (f := f) rB M y).symm).trans
        (Iso.hom_inv_id_app_apply (extendScalarsComp f rB) M _)
  refine (congrArg (fun z => (extendScalarsComp rA f').hom.app M
    ((eqToHom (congrArg (fun g => extendScalars.{u, u, u} g) comm.symm)).app M z)) h₁).trans ?_
  refine (congrArg ((extendScalarsComp rA f').hom.app M)
    (eqToHom_extendUnit comm.symm M y)).trans ?_
  exact extendScalarsComp_hom_extendUnit f' M y

/-- The unit of base change to a localisation is a localisation. -/
theorem isLocalizedModule_extendUnit (𝒮 : Submonoid S)
    (hB : letI := rB.toAlgebra; IsLocalization 𝒮 S') (N : ModuleCat.{u} S) :
    IsLocalizedModule 𝒮 (extendUnit rB N).hom := by
  let := rB.toAlgebra
  have := hB
  have h : IsLocalizedModule 𝒮 (TensorProduct.mk S S' N 1) :=
    (isLocalizedModule_iff_isBaseChange 𝒮 S' _).2 (TensorProduct.isBaseChange S N S')
  exact h

end ModuleCat

namespace CochainComplex

variable {f f' rA rB} {F : CochainComplex (ModuleCat.{u} R) ℤ}
  {F' : CochainComplex (ModuleCat.{u} R') ℤ} {M : ModuleCat.{u} R} {M' : ModuleCat.{u} R'}
  (π : F ⟶ (single _ (ComplexShape.up ℤ) 0).obj M)
  (π' : F' ⟶ (single _ (ComplexShape.up ℤ) 0).obj M')

instance : (extendScalars.{u, u, u} f).Additive :=
  (extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive

/-- The map out of a base change defined by a map over the ring map. -/
def baseChangeDesc (φ : F ⟶ ((restrictScalars rA).mapHomologicalComplex _).obj F') :
    ((extendScalars.{u, u, u} rA).mapHomologicalComplex _).obj F ⟶ F' where
  f i := (extendScalars rA).map (φ.f i) ≫ (extendRestrictScalarsAdj rA).counit.app (F'.X i)
  comm' i j _ := by
    refine extendScalars_hom_ext rA fun y => ?_
    have h (k : ℤ) (z : F.X k) : (extendRestrictScalarsAdj rA).counit.app (F'.X k)
        ((extendScalars rA).map (φ.f k) (extendUnit rA (F.X k) z)) = φ.f k z :=
      (congrArg ((extendRestrictScalarsAdj rA).counit.app (F'.X k))
        (extendScalars_map_extendUnit rA (φ.f k) z)).trans (counit_extendUnit rA (F'.X k) _)
    refine (congrArg (F'.d i j) (h i y)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (extendRestrictScalarsAdj rA).counit.app (F'.X j)
      ((extendScalars rA).map (φ.f j) z)) (extendScalars_map_extendUnit rA (F.d i j) y)).symm
    exact (ConcreteCategory.congr_hom (φ.comm i j) y).trans (h j _).symm

theorem baseChangeDesc_extendUnit (φ : F ⟶ ((restrictScalars rA).mapHomologicalComplex _).obj F')
    (i : ℤ) (y : F.X i) : (baseChangeDesc φ).f i (extendUnit rA (F.X i) y) = φ.f i y :=
  (congrArg ((extendRestrictScalarsAdj rA).counit.app (F'.X i))
    (extendScalars_map_extendUnit rA (φ.f i) y)).trans (counit_extendUnit rA (F'.X i) _)

variable [QuasiIso π] [QuasiIso π']

include π π' in
/-- A map of resolutions over a base change of modules along a flat map is a base change. -/
theorem quasiIso_baseChangeDesc (hA : rA.Flat) (m : M ⟶ (restrictScalars rA).obj M')
    (hm : IsIso (((extendRestrictScalarsAdj rA).homEquiv M M').symm m))
    (φ : F ⟶ ((restrictScalars rA).mapHomologicalComplex _).obj F')
    (hφ : ∀ y, (singleObjXSelf (ComplexShape.up ℤ) 0 M').hom (π'.f 0 (φ.f 0 y)) =
      m ((singleObjXSelf (ComplexShape.up ℤ) 0 M).hom (π.f 0 y))) :
    QuasiIso (baseChangeDesc φ) := by
  let := rA.toAlgebra
  have : Module.Flat R R' := hA
  have : (extendScalars.{u, u, u} rA).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun T hT =>
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (Module.Flat.lTensor_exact R' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT))
  let e := ((extendRestrictScalarsAdj rA).homEquiv M M').symm m
  let σ : ((extendScalars.{u, u, u} rA).mapHomologicalComplex _).obj F ⟶
      (single _ (ComplexShape.up ℤ) 0).obj M' :=
    ((extendScalars rA).mapHomologicalComplex _).map π ≫
      (singleMapHomologicalComplex (extendScalars rA) (ComplexShape.up ℤ) 0).hom.app M ≫
        (single _ (ComplexShape.up ℤ) 0).map e
  have h₀ : (baseChangeDesc φ).f 0 ≫ π'.f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 M').hom =
      (extendScalars rA).map (π.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom) ≫ e := by
    refine extendScalars_hom_ext rA fun y => ?_
    refine (congrArg (fun z => (singleObjXSelf (ComplexShape.up ℤ) 0 M').hom (π'.f 0 z))
      (baseChangeDesc_extendUnit φ 0 y)).trans ((hφ y).trans ?_)
    exact (homEquiv_symm_extendUnit rA m _).symm.trans
      (congrArg e (extendScalars_map_extendUnit rA _ y)).symm
  have hσ₀ : σ.f 0 = (extendScalars rA).map
      (π.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom) ≫ e ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 M').inv := by
    refine (congrArg₂ (fun a b => (extendScalars rA).map (π.f 0) ≫ a ≫ b)
      (singleMapHomologicalComplex_hom_app_self (extendScalars rA) (ComplexShape.up ℤ) 0 M)
      (single_map_f_self (ComplexShape.up ℤ) 0 e)).trans ?_
    simp
  have hσ : baseChangeDesc φ ≫ π' = σ := by
    refine to_single_hom_ext ?_
    refine Eq.trans ((Iso.eq_comp_inv (singleObjXSelf (ComplexShape.up ℤ) 0 M')).2 ?_)
      ((Category.assoc _ _ _).trans hσ₀.symm)
    exact (Category.assoc _ _ _).trans h₀
  have : QuasiIso (baseChangeDesc φ ≫ π') := by
    rw [hσ]
    infer_instance
  exact quasiIso_of_comp_right (baseChangeDesc φ) π'

variable [F.IsStrictlyLE 0] [F'.IsStrictlyLE 0]
  (hF : ∀ i, Module.Flat R (F.X i)) (hF' : ∀ i, Module.Flat R' (F'.X i))

include π π' hF hF' in
/-- **Localisation of derived base changes.** -/
theorem isLocalizedModule_homologyMap_baseChange (comm : f'.comp rA = rB.comp f) (hA : rA.Flat)
    (𝒮 : Submonoid S) (hB : letI := rB.toAlgebra; IsLocalization 𝒮 S')
    (m : M ⟶ (restrictScalars rA).obj M')
    (hm : IsIso (((extendRestrictScalarsAdj rA).homEquiv M M').symm m))
    (φ : F ⟶ ((restrictScalars rA).mapHomologicalComplex _).obj F')
    (hφ : ∀ y, (singleObjXSelf (ComplexShape.up ℤ) 0 M').hom (π'.f 0 (φ.f 0 y)) =
      m ((singleObjXSelf (ComplexShape.up ℤ) 0 M).hom (π.f 0 y)))
    (ψ : ((extendScalars.{u, u, u} f).mapHomologicalComplex _).obj F ⟶
      ((restrictScalars rB).mapHomologicalComplex _).obj
        (((extendScalars.{u, u, u} f').mapHomologicalComplex _).obj F'))
    (hψ : ∀ i y, ψ.f i (extendUnit f (F.X i) y) = extendUnit f' (F'.X i) (φ.f i y)) (n : ℤ) :
    IsLocalizedModule 𝒮 (homologyMap ψ n).hom := by
  have : QuasiIso (baseChangeDesc φ) := quasiIso_baseChangeDesc π π' hA m hm φ hφ
  have hflat (i : ℤ) : Module.Flat R'
      ((((extendScalars rA).mapHomologicalComplex _).obj F).X i) := by
    let := rA.toAlgebra
    have := hF i
    exact inferInstanceAs (Module.Flat R' (R' ⊗[R] F.X i))
  have : QuasiIso (((extendScalars.{u, u, u} f').mapHomologicalComplex _).map (baseChangeDesc φ)) :=
    quasiIso_map_of_flat _ (fun T hT h => shortExact_map_extendScalars f' hT h) _ 0 hflat hF'
  let ε : ((extendScalars.{u, u, u} rB).mapHomologicalComplex _).obj
      (((extendScalars.{u, u, u} f).mapHomologicalComplex _).obj F) ⟶
      ((extendScalars.{u, u, u} f').mapHomologicalComplex _).obj
        (((extendScalars.{u, u, u} rA).mapHomologicalComplex _).obj F) :=
    (NatTrans.mapHomologicalComplex (extendScalarsSquareIso comm).hom _).app F
  have : IsIso ε := inferInstanceAs
    (IsIso ((NatIso.mapHomologicalComplex (extendScalarsSquareIso comm) _).hom.app F))
  let Θ := ε ≫ ((extendScalars.{u, u, u} f').mapHomologicalComplex _).map (baseChangeDesc φ)
  let η : ((extendScalars.{u, u, u} f).mapHomologicalComplex _).obj F ⟶
      ((restrictScalars rB).mapHomologicalComplex _).obj
        (((extendScalars.{u, u, u} rB).mapHomologicalComplex _).obj
          (((extendScalars.{u, u, u} f).mapHomologicalComplex _).obj F)) :=
    { f := fun i => extendUnit rB _
      comm' := fun i j _ => (extendRestrictScalarsAdj.{u, u, u} rB).unit.naturality _ |>.symm }
  have hfac : ψ = η ≫ ((restrictScalars rB).mapHomologicalComplex _).map Θ := by
    refine HomologicalComplex.hom_ext _ _ fun i => extendScalars_hom_ext f fun y => ?_
    refine (hψ i y).trans ?_
    show _ = (extendScalars f').map ((baseChangeDesc φ).f i) ((extendScalarsSquareIso comm).hom.app
      (F.X i) (extendUnit rB ((extendScalars f).obj (F.X i)) (extendUnit f (F.X i) y)))
    refine Eq.symm ((congrArg _ (extendScalarsSquareIso_hom_extendUnit comm (F.X i) y)).trans ?_)
    exact (extendScalars_map_extendUnit f' _ _).trans
      (congrArg (extendUnit f' (F'.X i)) (baseChangeDesc_extendUnit φ i y))
  have : QuasiIso Θ := inferInstance
  have hη : IsLocalizedModule 𝒮 (homologyMap η n).hom := isLocalizedModule_homologyMap 𝒮 η
    (fun i => isLocalizedModule_extendUnit 𝒮 hB _) n
  have : QuasiIsoAt (((restrictScalars rB).mapHomologicalComplex _).map Θ) n := inferInstance
  rw [hfac, homologyMap_comp]
  exact IsLocalizedModule.of_linearEquiv 𝒮 (homologyMap η n).hom
    (isoOfQuasiIsoAt (((restrictScalars rB).mapHomologicalComplex _).map Θ) n).toLinearEquiv

end CochainComplex

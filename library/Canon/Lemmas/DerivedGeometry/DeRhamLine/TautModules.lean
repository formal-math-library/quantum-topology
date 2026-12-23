import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalTuple
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ForgetComparison
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The crystals at the tautological point as modules

At the tautological point the crystal of one module with connection on the line is a semifree
module over the resolution `A` of `k[X]`, functorially.  Base changed to `H₀(A)`, which is
`k[x]`, it maps by a natural quasi-isomorphism to the complex of Weyl modules with scalars
restricted to `k[x]`.

## Main definitions and results

* `DerivedGeometry.SemifreePair.oneModule R`: semifree modules as tuples with one position;
* `DerivedGeometry.DeRhamLine.tautModules k`: the modules at the tautological point, with
  `DerivedGeometry.DeRhamLine.tautModules_comp_oneModule`;
* `DerivedGeometry.DeRhamLine.tautZeroHomology k`: `H₀(A) ≃ k[x]`;
* `DerivedGeometry.DeRhamLine.tautRestricted k`: restriction of scalars of complexes;
* `DerivedGeometry.DeRhamLine.tautToRestricted k`: the natural map, with
  `DerivedGeometry.DeRhamLine.quasiIso_tautToRestricted`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

namespace SemifreePair

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Semifree modules over one algebra, as tuples with one position. -/
def oneModule : SemifreeModuleCat R.1.obj ⥤ SemifreeTuples k where
  obj M := (toTuples k).obj ⟨R, M⟩
  map g := (toTuples k).map (ofHom g.hom)
  map_id M := by
    rw [show ofHom (R := R) (𝟙 M : M ⟶ M).hom = 𝟙 (⟨R, M⟩ : SemifreePair k) from
      DGModuleOver.hom_ext rfl fun _ => rfl]
    exact (toTuples k).map_id _
  map_comp {L M N} g h := by
    rw [show ofHom (R := R) (g ≫ h).hom = ofHom g.hom ≫ ofHom h.hom from
      DGModuleOver.hom_ext (Category.comp_id _).symm fun _ => rfl]
    exact (toTuples k).map_comp _ _

variable {R}

/-- Maps of modules are determined by those of tuples. -/
theorem faithful_oneModule : (oneModule R).Faithful where
  map_injective {M N} g g' h := InducedCategory.hom_ext (SemifreeModule.hom_ext _ fun i => by
    let x : ∀ _ : Fin 1, (SemifreeModule.toDGModule (M : SemifreeModule R.1.obj)).Homog :=
      fun _ => SemifreeModule.gen (M : SemifreeModule R.1.obj) i
    exact congrArg (fun F : (oneModule R).obj M ⟶ (oneModule R).obj N =>
      (F.hom.maps (0 : Fin 1)).toFun x) h)

/-- With forms, these are the objects of the simplicial category of modules. -/
theorem oneModule_tupleConstantForms :
    oneModule R ⋙ tupleConstantForms k =
      moduleFunctor R ⋙ CoherentNerve.underlying (semifreeModulesIncl R) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq (map_ofHom g.hom)

end SemifreePair

namespace SemifreeTuples

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {Ms Ns : Fin 1 → SemifreeModule R.1.obj}
  (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of 1, Ms⟩ ⟨R, FinPtd.of 1, Ns⟩)

/-- A map of tuples with one position over one algebra is given by a map of modules. -/
theorem exists_moduleHom_eq (hA : F.hom.algHom = 𝟙 R.1) (hI : F.hom.indexHom = 𝟙 _) :
    ∃ g : (Ms 0).toDGModule ⟶ (Ns 0).toDGModule,
      ∀ x, (F.hom.maps (0 : Fin 1)).toFun x = g.toLinearMap (x (0 : Fin 1)).val := by
  obtain ⟨φ, α, f⟩ := F
  subst hA hI
  exact MultilinearMap.exists_hom_eq (f (0 : Fin 1)) (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) 0)

/-- So it is that of the map of modules, up to the identifications of the position. -/
theorem eq_oneModule_map (hA : F.hom.algHom = 𝟙 R.1) (hI : F.hom.indexHom = 𝟙 _)
    (g : (Ms 0).toDGModule ⟶ (Ns 0).toDGModule)
    (hg : ∀ x, (F.hom.maps (0 : Fin 1)).toFun x = g.toLinearMap (x (0 : Fin 1)).val)
    (hM : @Eq (SemifreeTuples k) ⟨R, FinPtd.of 1, Ms⟩ ((SemifreePair.oneModule R).obj (Ms 0)))
    (hN : @Eq (SemifreeTuples k) ((SemifreePair.oneModule R).obj (Ns 0)) ⟨R, FinPtd.of 1, Ns⟩) :
    F = eqToHom hM ≫ (SemifreePair.oneModule R).map (InducedCategory.homMk g) ≫ eqToHom hN := by
  obtain ⟨P, rfl⟩ : ∃ P, Ms = fun _ => P :=
    ⟨Ms 0, funext fun a => by rw [Fin.fin_one_eq_zero a]⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, Ns = fun _ => Q :=
    ⟨Ns 0, funext fun a => by rw [Fin.fin_one_eq_zero a]⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine InducedCategory.hom_ext (ModuleTuple.Hom.ext hA hI fun a x => ?_)
  obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
  exact hg x

end SemifreeTuples

namespace DGModule

variable {k : Type u} [CommRing k] {A B C : DGAlgCat.{u} k} (φ : A ⟶ C) (χ : A ⟶ B) (ψ : B ⟶ C)
  (h : ∀ a, ψ.toAlgHom (χ.toAlgHom a) = φ.toAlgHom a) {M : DGModule A} {N : DGModule C}

/-- A semilinear map along a map of algebras with a factorisation, through the middle algebra. -/
def factorRestrict (g : M ⟶ N.restrictScalars φ) :
    M ⟶ (N.restrictScalars ψ).restrictScalars χ where
  toLinearMap :=
    { toFun := fun x => g.toLinearMap x
      map_add' := g.toLinearMap.map_add
      map_smul' := fun a x => (g.toLinearMap.map_smul a x).trans
        (congrArg (fun r : C.carrier => r • (show N.carrier from g.toLinearMap x)) (h a).symm) }
  map_mem hx := g.map_mem hx
  map_d := g.map_d

theorem quasiIsomorphisms_factorRestrict {g : M ⟶ N.restrictScalars φ}
    (hg : quasiIsomorphisms A g) : quasiIsomorphisms A (factorRestrict φ χ ψ h g) :=
  hg

end DGModule

namespace DeRhamLine

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The modules with connection as crystals at the tautological point. -/
abbrev tautTuples : ConnectionModule (lineDerivation k) ⥤ SemifreeTuples k :=
  ConnectionModule.single (lineDerivation k) ⋙
    CategoryTheory.Prod.sectR (LinePoint.taut k) (ConnectionTuples (lineDerivation k)) ⋙
      connectionModel k

variable {M N : ConnectionModule (lineDerivation k)}

/-- Maps of tuples keep the algebra of the crystal at the tautological point. -/
theorem connectionModel_sectR_algHom {X Y : ConnectionTuples (lineDerivation k)} (g : X ⟶ Y) :
    ((connectionModel k).map
      ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map g)).hom.algHom = 𝟙 _ :=
  (congrArg (semifreeResolutionFunctor k).map
    ((congrArg (· ≫ _) (pushTuple_algHom g (LinePoint.taut k))).trans
      ((Category.id_comp _).trans ((pointsAlgebra k).map_id (LinePoint.taut k))))).trans
    ((semifreeResolutionFunctor k).map_id _)

theorem tautTuples_map_algHom (f : M ⟶ N) : ((tautTuples k).map f).hom.algHom = 𝟙 _ :=
  connectionModel_sectR_algHom ((ConnectionModule.single _).map f)

theorem tautTuples_map_indexHom (f : M ⟶ N) : ((tautTuples k).map f).hom.indexHom = 𝟙 _ := by
  change ((connectionCrystal k).map
    ((CategoryTheory.Prod.sectR (LinePoint.taut k) _).map
      ((ConnectionModule.single _).map f))).indexHom = _
  rw [connectionCrystal_map_indexHom]
  rfl

/-- The map of the modules at the tautological point. -/
def tautModuleMap (f : M ⟶ N) :
    (crystalModule M (LinePoint.taut k) 0).toDGModule ⟶
      (crystalModule N (LinePoint.taut k) 0).toDGModule :=
  (SemifreeTuples.exists_moduleHom_eq (R := (pointsModel k).obj (LinePoint.taut k))
    (Ms := fun a => crystalModule M (LinePoint.taut k) a)
    (Ns := fun a => crystalModule N (LinePoint.taut k) a) ((tautTuples k).map f)
    (tautTuples_map_algHom f) (tautTuples_map_indexHom f)).choose

/-- It gives the values of the crystal at the tautological point. -/
theorem tautTuples_map_maps (f : M ⟶ N)
    (x : ∀ a : Fin 1, (crystalModule M (LinePoint.taut k) a).toDGModule.Homog) :
    (((tautTuples k).map f).hom.maps (0 : Fin 1)).toFun x =
      (tautModuleMap f).toLinearMap (x 0).val :=
  (SemifreeTuples.exists_moduleHom_eq (R := (pointsModel k).obj (LinePoint.taut k))
    (Ms := fun a => crystalModule M (LinePoint.taut k) a)
    (Ns := fun a => crystalModule N (LinePoint.taut k) a) ((tautTuples k).map f)
    (tautTuples_map_algHom f) (tautTuples_map_indexHom f)).choose_spec x

theorem tautTuples_obj (M : ConnectionModule (lineDerivation k)) :
    (tautTuples k).obj M = (SemifreePair.oneModule ((pointsModel k).obj (LinePoint.taut k))).obj
      (crystalModule M (LinePoint.taut k) 0) :=
  crystalFunctor_obj (LinePoint.taut k)

/-- The map of tuples is that of the map of modules. -/
theorem oneModule_map_tautModuleMap (f : M ⟶ N) :
    HEq ((SemifreePair.oneModule ((pointsModel k).obj (LinePoint.taut k))).map
      (InducedCategory.homMk (tautModuleMap f))) ((tautTuples k).map f) :=
  ((conj_eqToHom_iff_heq _ _ (tautTuples_obj M) (tautTuples_obj N)).1
    (SemifreeTuples.eq_oneModule_map (R := (pointsModel k).obj (LinePoint.taut k))
      (Ms := fun a => crystalModule M (LinePoint.taut k) a)
      (Ns := fun a => crystalModule N (LinePoint.taut k) a) _ (tautTuples_map_algHom f)
      (tautTuples_map_indexHom f) (tautModuleMap f) (tautTuples_map_maps f) _ _)).symm

variable (k) in
/-- The modules of the crystals at the tautological point. -/
def tautModules : ConnectionModule (lineDerivation k) ⥤
    SemifreeModuleCat ((pointsModel k).obj (LinePoint.taut k)).1.obj :=
  have := SemifreePair.faithful_oneModule (R := (pointsModel k).obj (LinePoint.taut k))
  Functor.Faithful.div (tautTuples k) (SemifreePair.oneModule _)
    (fun M => crystalModule M (LinePoint.taut k) 0) (fun M => (tautTuples_obj M).symm)
    (fun f => InducedCategory.homMk (tautModuleMap f)) (oneModule_map_tautModuleMap _)

variable (k) in
/-- **The modules at the tautological point are the crystals there.** -/
theorem tautModules_comp_oneModule :
    tautModules k ⋙ SemifreePair.oneModule ((pointsModel k).obj (LinePoint.taut k)) =
      tautTuples k :=
  CategoryTheory.Functor.hext (fun M => (tautTuples_obj M).symm) fun _ _ f =>
    oneModule_map_tautModuleMap f

section Restricted

variable (k)

/-- The resolution of `k[X]` has no elements of negative degree. -/
theorem deg_tautModel_eq_bot :
    ∀ m < 0, ((pointsModel k).obj (LinePoint.taut k)).1.obj.deg m = ⊥ :=
  ((pointsModel k).obj (LinePoint.taut k)).2.deg_eq_bot

variable {k}

/-- Polynomials lift to elements of degree zero. -/
theorem exists_tautResolution_eq (p : MvPolynomial (Fin 1) k) :
    ∃ a ∈ ((pointsModel k).obj (LinePoint.taut k)).1.obj.deg 0,
      (tautResolution k).hom.toAlgHom a = p := by
  obtain ⟨a, ha, hab⟩ := CellExtension.Factorization.exists_proj_eq
    (fromGround (CommDGAlgCat.ofAlgebra k (LinePoint.taut k).alg))
    (fun _ hm _ hc => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne hc) 0
    ((coordHom (LinePoint.taut k).pt).toAlgHom p) (CommDGAlgCat.mem_degreeZeroDeg_zero _)
  exact ⟨a, ha, (congrArg (tautCoord k).hom.toAlgHom hab).trans (tautCoord_coordHom p)⟩

/-- Cycles over zero are boundaries. -/
theorem exists_primitive_tautResolution {m : ℤ}
    {a : ((pointsModel k).obj (LinePoint.taut k)).1.obj.carrier}
    (ha : a ∈ ((pointsModel k).obj (LinePoint.taut k)).1.obj.deg m)
    (h : (tautResolution k).hom.toAlgHom a = 0)
    (hd : ((pointsModel k).obj (LinePoint.taut k)).1.obj.d a = 0) :
    ∃ c ∈ ((pointsModel k).obj (LinePoint.taut k)).1.obj.deg (m + 1),
      ((pointsModel k).obj (LinePoint.taut k)).1.obj.d c = a := by
  obtain ⟨c, hc, -, hdc⟩ := CellExtension.Factorization.exists_primitive
    (fromGround (CommDGAlgCat.ofAlgebra k (LinePoint.taut k).alg))
    groundAlgebra_deg_eq_zero m a ha
    ((Function.LeftInverse.injective coordHom_tautCoord)
      (h.trans (map_zero (tautCoord k).hom.toAlgHom).symm)) hd
  exact ⟨c, hc, hdc⟩

variable (k)

/-- The homology of the resolution is in degree zero. -/
theorem homologyVanishes_tautModel (i : ℤ) (hi : i ≠ 0) :
    (DGModule.self ((pointsModel k).obj (LinePoint.taut k)).1.obj).HomologyVanishes i :=
  fun _ ha => exists_primitive_tautResolution ha.1
    (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi ((tautResolution k).hom.map_mem ha.1)) ha.2

/-- The map to the polynomials on homology in degree zero. -/
def tautZeroHomologyHom :
    CommDGAlgCat.zeroHomology ((pointsModel k).obj (LinePoint.taut k)).1 →+*
      MvPolynomial (Fin 1) k :=
  Ideal.Quotient.lift (CommDGAlgCat.zeroBoundaries ((pointsModel k).obj (LinePoint.taut k)).1)
    ((tautResolution k).hom.toAlgHom.toRingHom.comp
      (CommDGAlgCat.zeroCycles ((pointsModel k).obj (LinePoint.taut k)).1).val.toRingHom)
    (by
      rintro z ⟨c, -, hc⟩
      refine (congrArg (tautResolution k).hom.toAlgHom hc.symm).trans ?_
      exact ((tautResolution k).hom.map_d c).trans rfl)

/-- It is bijective. -/
theorem bijective_tautZeroHomologyHom : Function.Bijective (tautZeroHomologyHom k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun p => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, hdc⟩ := exists_primitive_tautResolution z.2.1 hx z.2.2
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨c, by simpa using hc, hdc⟩
  · obtain ⟨a, ha, e⟩ := exists_tautResolution_eq p
    have hd : ((pointsModel k).obj (LinePoint.taut k)).1.obj.d a = 0 := by
      have h := ((pointsModel k).obj (LinePoint.taut k)).1.obj.d_mem ha
      rwa [deg_tautModel_eq_bot k _ (by omega), Submodule.mem_bot] at h
    exact ⟨Ideal.Quotient.mk _ ⟨a, ha, hd⟩, e⟩

/-- `H₀` of the resolution is `k[x]`. -/
def tautZeroHomology :
    CommDGAlgCat.zeroHomology ((pointsModel k).obj (LinePoint.taut k)).1 ≃+*
      MvPolynomial (Fin 1) k :=
  RingEquiv.ofBijective (tautZeroHomologyHom k) (bijective_tautZeroHomologyHom k)

/-- The resolution map is the projection to homology in degree zero. -/
theorem tautZeroHomology_toZeroHomologyHom
    (a : ((pointsModel k).obj (LinePoint.taut k)).1.obj.carrier) :
    tautZeroHomology k ((toZeroHomologyHom (deg_tautModel_eq_bot k)).toAlgHom a) =
      (tautResolution k).hom.toAlgHom a := by
  let R := ((pointsModel k).obj (LinePoint.taut k)).1
  refine (RingEquiv.ofBijective_apply (tautZeroHomologyHom k) _ _).trans ?_
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero =>
    exact ((congrArg (tautZeroHomologyHom k) (map_zero _)).trans (map_zero _)).trans
      (map_zero _).symm
  | add x y hx hy =>
    exact ((congrArg (tautZeroHomologyHom k) (map_add _ x y)).trans (map_add _ _ _)).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  | @homogeneous n a =>
    rcases eq_or_ne n 0 with rfl | hn
    · have hd : R.obj.d a.1 = 0 := by
        have h := R.obj.d_mem a.2
        rwa [deg_tautModel_eq_bot k _ (by omega), Submodule.mem_bot] at h
      exact congrArg (tautZeroHomologyHom k)
        (toZeroHomology_coe (deg_tautModel_eq_bot k) ⟨a.1, a.2, hd⟩)
    · exact ((congrArg (tautZeroHomologyHom k)
        (toZeroHomology_of_ne (deg_tautModel_eq_bot k) hn a.2)).trans (map_zero _)).trans
        (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn
          ((tautResolution k).hom.map_mem a.2)).symm

/-- `H₀` of the resolution, as the polynomials in degree zero. -/
def tautZeroHomologyDGHom :
    zeroHomologyAlgebra ((pointsModel k).obj (LinePoint.taut k)).1 ⟶
      (polynomialDGAlgebra k 1).1.obj where
  toAlgHom := AlgHom.mk (tautZeroHomology k).toRingHom fun c =>
    (congrArg (tautZeroHomology k)
      ((toZeroHomologyHom (deg_tautModel_eq_bot k)).toAlgHom.commutes c).symm).trans
      ((tautZeroHomology_toZeroHomologyHom k _).trans
        ((tautResolution k).hom.toAlgHom.commutes c))
  map_mem {n x} hx := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · obtain rfl : x = 0 := eq_zero_of_mem_zeroHomologyDeg _ hn hx
      exact (map_zero (tautZeroHomology k).toRingHom).symm ▸ zero_mem _
  map_d _ := (map_zero (tautZeroHomology k).toRingHom).trans rfl

/-- `H₀` of the resolution acting on Weyl modules. -/
def tautWeylScalars :
    CommDGAlgCat.zeroHomology ((pointsModel k).obj (LinePoint.taut k)).1 →+*
      WeylAlgebra k (Fin 1) :=
  (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)).toRingHom.comp (tautZeroHomology k).toRingHom

/-- Complexes of Weyl modules, with scalars restricted to `H₀` of the resolution. -/
abbrev tautRestricted :
    ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ ⥤
      ChainComplex (ModuleCat.{u}
        (CommDGAlgCat.zeroHomology ((pointsModel k).obj (LinePoint.taut k)).1)) ℤ :=
  (ModuleCat.restrictScalars.{u} (tautWeylScalars k)).mapHomologicalComplex (ComplexShape.down ℤ)

/-- Restricting scalars respects quasi-isomorphisms. -/
theorem quasiIso_tautRestricted_map
    {C D : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ} (φ : C ⟶ D) [QuasiIso φ] :
    QuasiIso ((tautRestricted k).map φ) := by
  let G := ModuleCat.restrictScalars.{u} (tautWeylScalars k)
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))), T.Exact →
      (T.map G).Exact) ↔ (Limits.PreservesFiniteLimits G ∧ Limits.PreservesFiniteColimits G) :=
    (Functor.exact_tfae _).out 1 3
  obtain ⟨_, _⟩ := hexact.1 fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  infer_instance

variable {k} (M : ConnectionModule (lineDerivation k))

attribute [local instance] ConnectionModule.polynomialModule

/-- A module with connection, as a module over `H₀` of the resolution. -/
abbrev tautZeroModule :
    DGModule (zeroHomologyAlgebra ((pointsModel k).obj (LinePoint.taut k)).1) :=
  M.toSemifree.toDGModule.restrictScalars (tautZeroHomologyDGHom k)

/-- The module at the tautological point, mapped to the module with connection. -/
def tautToZeroModule :
    (crystalModule M (LinePoint.taut k) 0).toDGModule ⟶
      (tautZeroModule M).restrictScalars (toZeroHomologyHom (deg_tautModel_eq_bot k)) :=
  DGModule.factorRestrict (tautResolution k).hom (toZeroHomologyHom (deg_tautModel_eq_bot k))
    (tautZeroHomologyDGHom k) (tautZeroHomology_toZeroHomologyHom k)
    (forgetComponent ((ConnectionModule.single (lineDerivation k)).obj M) (0 : Fin 1))

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_tautToZeroModule :
    DGModule.quasiIsomorphisms _ (tautToZeroModule M) :=
  DGModule.quasiIsomorphisms_factorRestrict _ _ _ _
    (quasiIsomorphisms_forgetComponent
      ((ConnectionModule.single (lineDerivation k)).obj M) (0 : Fin 1))

variable {N : ConnectionModule (lineDerivation k)}

/-- It is natural. -/
theorem tautToZeroModule_naturality (f : M ⟶ N)
    (v : (crystalModule M (LinePoint.taut k) 0).toDGModule.carrier) :
    (tautToZeroModule N).toLinearMap ((tautModuleMap f).toLinearMap v) =
      f.toLinearMap ((tautToZeroModule M).toLinearMap v) := by
  let X := (ConnectionModule.single (lineDerivation k)).obj M
  let Y := (ConnectionModule.single (lineDerivation k)).obj N
  induction v using DGModule.induction_on with
  | h₀ => exact ((congrArg (tautToZeroModule N).toLinearMap (map_zero _)).trans
      (map_zero _)).trans ((congrArg f.toLinearMap (map_zero _)).trans (map_zero _)).symm
  | hadd u v hu hv => exact ((congrArg (tautToZeroModule N).toLinearMap (map_add _ u v)).trans
      (map_add _ _ _)).trans ((congrArg₂ (· + ·) hu hv).trans
        ((congrArg f.toLinearMap (map_add _ u v)).trans (map_add _ _ _)).symm)
  | hmem n u hu =>
    let x : ∀ a : Fin 1, (crystalModule M (LinePoint.taut k) a).toDGModule.Homog :=
      DGModule.slot (fun a => (crystalModule M (LinePoint.taut k) a).toDGModule.zeroHomog)
        (0 : Fin 1) ⟨n, u, hu⟩
    have hx : (x 0).val = u := by simp [x]
    have h := congrArg (fun F : (tautTuples k).obj M ⟶
        (operatorTuples (polynomialDGAlgebra k 1)).obj Y.toSemifree =>
          (F.hom.maps (0 : Fin 1)).toFun x)
      ((forgetNatTrans k).naturality ((ConnectionModule.single (lineDerivation k)).map f))
    have hl : ((((tautTuples k).map f) ≫ forgetMap Y).hom.maps (0 : Fin 1)).toFun x =
        (forgetComponent Y (0 : Fin 1)).toLinearMap ((tautModuleMap f).toLinearMap u) := by
      change ((crossing _ _ _).negOnePow : ℤ) • ((forgetMap Y).hom.maps (0 : Fin 1)).toFun _ = _
      rw [show crossing ((tautTuples k).map f).hom.indexHom _ _ = 0 from by
        rw [tautTuples_map_indexHom f]; exact crossing_id_eq_zero _ _,
        Int.negOnePow_zero, Units.val_one, one_smul]
      refine (forgetMap_maps Y (0 : Fin 1) _).trans ?_
      exact congrArg (forgetComponent Y (0 : Fin 1)).toLinearMap
        ((tautTuples_map_maps f x).trans (congrArg (tautModuleMap f).toLinearMap hx))
    have hr : ((forgetMap X ≫ (operatorTuples (polynomialDGAlgebra k 1)).map
        ((ConnectionTuples.forget (lineDerivation k)).map
          ((ConnectionModule.single (lineDerivation k)).map f))).hom.maps (0 : Fin 1)).toFun x =
        f.toLinearMap ((forgetComponent X (0 : Fin 1)).toLinearMap u) := by
      change ((crossing _ _ _).negOnePow : ℤ) •
        f.toLinearMap (((forgetMap X).hom.maps (0 : Fin 1)).toFun x) = _
      rw [show crossing (forgetMap X).hom.indexHom _ _ = 0 from by
        rw [forgetMap_indexHom X]; exact crossing_id_eq_zero _ _,
        Int.negOnePow_zero, Units.val_one, one_smul]
      exact congrArg f.toLinearMap ((forgetMap_maps X (0 : Fin 1) x).trans
        (congrArg (forgetComponent X (0 : Fin 1)).toLinearMap hx))
    exact hl.symm.trans (h.trans hr)

/-- The homogeneous parts of a module with connection are the restricted Weyl modules. -/
def tautPieceEquiv (n : ℤ) :
    (degComplex (tautZeroModule M)).X n ≅
      (ModuleCat.restrictScalars.{u} (tautWeylScalars k)).obj (M.weylPiece n) :=
  let e : degSubmodule (tautZeroModule M) n
      ≃ₗ[CommDGAlgCat.zeroHomology ((pointsModel k).obj (LinePoint.taut k)).1]
      ((ModuleCat.restrictScalars.{u} (tautWeylScalars k)).obj (M.weylPiece n)) :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun b x =>
        ((M.pieceConnection n).ofPolynomial_smul_section (tautZeroHomology k b) x).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.toModuleIso

/-- So their complex is the restricted complex of Weyl modules. -/
def tautDegIso :
    degComplex (tautZeroModule M) ≅ (tautRestricted k).obj ((toWeylComplex k).obj M) :=
  HomologicalComplex.Hom.isoOfComponents (tautPieceEquiv M) fun i j h => by
    obtain rfl : j + 1 = i := h
    have h₁ : ((toWeylComplex k).obj M).d (j + 1) j = M.weylBoundary j :=
      ChainComplex.of_d M.weylPiece M.weylBoundary j
    have h₂ : (degComplex (tautZeroModule M)).d (j + 1) j = degD (tautZeroModule M) j :=
      ChainComplex.of_d (fun n => ModuleCat.of _ (degSubmodule (tautZeroModule M) n))
        (degD (tautZeroModule M)) j
    refine (congrArg (fun φ => (tautPieceEquiv M (j + 1)).hom ≫
      (ModuleCat.restrictScalars.{u} (tautWeylScalars k)).map φ) h₁).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (tautPieceEquiv M j).hom) h₂).symm
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

variable (k)

/-- **The modules at the tautological point, base changed to `H₀`, map naturally to the
restricted complexes.** -/
def tautToRestricted :
    tautModules k ⋙ zeroBaseChange (deg_tautModel_eq_bot k) ⟶
      toWeylComplex k ⋙ tautRestricted k where
  app M := degChainMap (DGModule.baseChangeLift _ (tautToZeroModule M)) ≫ (tautDegIso M).hom
  naturality M N f := by
    have h := DGModule.baseChangeLift_naturality (toZeroHomologyHom (deg_tautModel_eq_bot k))
      (tautModuleMap f)
      ({ toLinearMap :=
          { toFun := fun x => f.toLinearMap x
            map_add' := f.toLinearMap.map_add
            map_smul' := fun b x => f.toLinearMap.map_smul (tautZeroHomology k b) x }
         map_mem := f.map_mem
         map_d := f.map_d } : tautZeroModule M ⟶ tautZeroModule N)
      (tautToZeroModule M) (tautToZeroModule N)
      (DGModule.hom_ext fun x => tautToZeroModule_naturality M f x)
    refine HomologicalComplex.Hom.ext (funext fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact Subtype.ext (congrArg (fun e => e.toLinearMap (degVal n x)) h)

/-- **It is a quasi-isomorphism.** -/
theorem quasiIso_tautToRestricted (M : ConnectionModule (lineDerivation k)) :
    QuasiIso ((tautToRestricted k).app M) := by
  let χ := toZeroHomologyHom (deg_tautModel_eq_bot k)
  have h₁ : QuasiIso (degChainMap (DGModule.baseChangeLift χ (tautToZeroModule M))) :=
    quasiIso_degChainMap (DGModule.quasiIsomorphisms_baseChangeLift χ
      (quasiIsomorphisms_toBaseChangeHom (deg_tautModel_eq_bot k)
        (homologyVanishes_tautModel k) _) (quasiIsomorphisms_tautToZeroModule M))
  show QuasiIso (degChainMap (DGModule.baseChangeLift χ (tautToZeroModule M)) ≫ (tautDegIso M).hom)
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ inferInstance

end Restricted

end DeRhamLine

end DerivedGeometry

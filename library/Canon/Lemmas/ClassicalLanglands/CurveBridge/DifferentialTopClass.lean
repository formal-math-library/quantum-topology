import Canon.Lemmas.ClassicalLanglands.CurveBridge.Cohomology
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DifferentialFibre
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.TwoTerm
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRhamDuality

/-!
# The top hypercohomology of a differential map on a curve

Let `D : E ⟶ M` be a map, linear over the constants, of modules with frames on a smooth
projective connected curve.  It acts on generic values and on principal parts, so the second
hypercohomology of the complex `E ⟶ M` is the cokernel of `D` on adele classes.

## Main results

* `CurveBridge.nonempty_hypercohomology_differential_equiv`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (toConstantScalars)

section Families

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  {f : X ⟶ Spec (.of k)} {E M : X.Modules}
  (D : (toConstantScalars f).obj E ⟶ (toConstantScalars f).obj M)

/-- A constant acts on the generic fibre through the function field. -/
theorem value_smul_globalScalars (f : X ⟶ Spec (.of k)) (N : X.Modules) (U : X.Opens)
    (c : k) (x : U) (v : FibreAt N x.1) :
    letI := functionFieldAlgebra f
    FibreAt.value N (X.presheaf.germ U x.1 x.2 (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Scheme.Modules.globalScalars f c)) • v) =
      algebraMap k X.functionField c • FibreAt.value N v := by
  have : Nonempty U := ⟨x⟩
  change algebraMap _ X.functionField _ • FibreAt.value N v = _
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, germToFunctionField_globalScalars]

/-- Over a ring given by its carrier, too, scalars of a sheaf of modules are taken additively. -/
instance additive_toConstantScalars_of : (toConstantScalars f).Additive where
  map_add := rfl

/-- The map of generic fibres commutes with constants of the function field. -/
theorem constantsFibreMapAux_algebraMap_smul (c : k) (v : GenericFibre E) :
    letI := functionFieldAlgebra f
    constantsFibreMapAux D (algebraMap k X.functionField c • v) =
      algebraMap k X.functionField c • constantsFibreMapAux D v :=
  letI := functionFieldAlgebra f
  letI := fibreModule f E
  letI := fibreModule f M
  map_smul (constantsFibreMap D) c v

/-- The map of constant sheaves. -/
def constantsConstantMap : (toConstantScalars f).obj (constantFamily E).sheaf ⟶
    (toConstantScalars f).obj (constantFamily M).sheaf :=
  ⟨{  app U := ModuleCat.ofHom
        (X := ((toConstantScalars f).obj (constantFamily E).sheaf).obj.obj U)
        (Y := ((toConstantScalars f).obj (constantFamily M).sheaf).obj.obj U)
        { toFun := fun s => (⟨fun x => constantsFibreMapAux D ((s : (constantFamily E).sections
              U.unop).1 x), fun x y => congrArg (constantsFibreMapAux D)
              ((s : (constantFamily E).sections U.unop).2 x y)⟩ :
            (constantFamily M).sections U.unop)
          map_add' := fun s t => Subtype.ext <| funext fun x => map_add _ _ _
          map_smul' := fun c s => Subtype.ext <| funext fun x => by
            refine (congrArg (constantsFibreMapAux D) (value_smul_globalScalars f E _ c x _)).trans
              ((constantsFibreMapAux_algebraMap_smul D c _).trans ?_)
            exact (value_smul_globalScalars f M _ c x _).symm }
      naturality _ _ _ := rfl }⟩

/-- The map of principal parts at a point. -/
def constantsPartMap (x : X) : Part E x →+ Part M x :=
  QuotientAddGroup.map (stalkSubmodule E x).toAddSubgroup (stalkSubmodule M x).toAddSubgroup
    (constantsFibreMapAux D) fun _ hv => constantsFibreMap_mem_stalkSubgroup D hv

variable [NoetherianSpace X]

/-- The map of sheaves of principal parts. -/
def constantsPartsMap : (toConstantScalars f).obj (partFamily E).sheaf ⟶
    (toConstantScalars f).obj (partFamily M).sheaf :=
  ⟨{  app U := ModuleCat.ofHom
        (X := ((toConstantScalars f).obj (partFamily E).sheaf).obj.obj U)
        (Y := ((toConstantScalars f).obj (partFamily M).sheaf).obj.obj U)
        { toFun := fun s => (⟨fun x => constantsPartMap D x.1 ((s : (partFamily E).sections
              U.unop).1 x), (s : (partFamily E).sections U.unop).2.subset fun x hx h => hx
                (show constantsPartMap D x.1 _ = 0 by rw [h, map_zero])⟩ :
            (partFamily M).sections U.unop)
          map_add' := fun s t => Subtype.ext <| funext fun x => map_add _ _ _
          map_smul' := fun c s => Subtype.ext <| funext fun x => by
            obtain ⟨v, hv⟩ := Submodule.mkQ_surjective (stalkSubmodule E x.1)
              ((s : (partFamily E).sections U.unop).1 x)
            change constantsPartMap D x.1 (X.presheaf.germ U.unop x.1 x.2 _ •
                (s : (partFamily E).sections U.unop).1 x) = X.presheaf.germ U.unop x.1 x.2 _ •
              constantsPartMap D x.1 ((s : (partFamily E).sections U.unop).1 x)
            rw [← hv, ← LinearMap.map_smul]
            refine congrArg (stalkSubmodule M x.1).mkQ ?_
            refine (congrArg (constantsFibreMapAux D) (value_smul_globalScalars f E _ c x v)).trans
              ((constantsFibreMapAux_algebraMap_smul D c _).trans ?_)
            exact (value_smul_globalScalars f M _ c x _).symm }
      naturality _ _ _ := rfl }⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

/-- The map of resolutions. -/
def constantsResolutionMap : (resolution f (M := E)).map (toConstantScalars f) ⟶
    (resolution f (M := M)).map (toConstantScalars f) where
  τ₁ := D
  τ₂ := constantsConstantMap D
  τ₃ := constantsPartsMap D
  comm₁₂ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun s => Subtype.ext (funext fun x => ?_))))
    exact (@constantsFibreMapAux_toFibre _ _ _ _ _ _ _ D U.unop ⟨x⟩ s).symm
  comm₂₃ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl))))

end Families

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  [NoetherianSpace X] {f : X ⟶ Spec (.of k)} [IsSmoothProjectiveCurve f] {E M : X.Modules}

/-- The global principal parts of an adele, over the constants. -/
def constantsAdeleParts (M : X.Modules) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    CurveField.adeles (lattice f M) →ₗ[k]
      (globalSections k X.toTopCat).obj ((toConstantScalars f).obj (partFamily M).sheaf) :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  { toFun := fun a => show Γ((partFamily M).sheaf, ⊤) from adeleParts f M a
    map_add' := fun a b => map_add (adeleParts f M) a b
    map_smul' := fun c a => (map_smul (adeleParts f M) c a).trans <|
      (sectionsFunctor_smul_eq f (partFamily M).sheaf c (adeleParts f M a)).trans <|
        (congrArg (· • (show Γ((partFamily M).sheaf, ⊤) from adeleParts f M a))
          (ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤))
            (Scheme.Modules.globalScalars f c)).symm) }

/-- An adele has the principal parts of a vector exactly when it is bounded up to a diagonal
one. -/
theorem constantsAdeleParts_mem_range_iff (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    ∀ a : CurveField.adeles (lattice f M),
      constantsAdeleParts M a ∈ LinearMap.range ((globalSections k X.toTopCat).map
          ((toConstantScalars f).map (toParts M (finite_compl f)))).hom ↔
        a.1 ∈ CurveField.principalPart (lattice f M) := by
  let := HasDerivedCategory.standard X.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  intro a
  have := Scheme.Modules.sectionsFunctor_additive f
  have := Scheme.Modules.sectionsFunctor_preservesFiniteLimits f
  have hex := Functor.exact_twoTermConnecting (Scheme.Modules.isAcyclicClass_isFlasque f)
    (shortExact_resolution' f hM) (isFlasque_constantFamily M) (isFlasque_partFamily M)
  refine Iff.trans ?_ (SetLike.ext_iff.1 (ker_adeleClass f hM) a)
  exact SetLike.ext_iff.1 hex.moduleCat_range_eq_ker (adeleParts f M a)

/-- **The top hypercohomology of a differential map is its cokernel on adele classes.** -/
theorem nonempty_hypercohomology_differential_equiv (hE : HasFrames E) (hM : HasFrames M)
    (D : (toConstantScalars f).obj E ⟶ (toConstantScalars f).obj M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f M
    Nonempty (((hypercohomology k X.toTopCat 2).obj
        (doublePlus (constantsResolutionMap (f := f) D)) : Type u) ≃ₗ[k]
      CurveField.H1 (lattice f M) ⧸
        LinearMap.range (CurveField.mapH1 (constantsFibreMap_mem_lattice D))) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f E
  let _ := fibreModule f M
  obtain ⟨e⟩ := nonempty_hypercohomology_double_equiv (constantsResolutionMap D)
    (Scheme.Modules.shortExact_map_toConstantScalars f (shortExact_resolution' f hE))
    (Scheme.Modules.shortExact_map_toConstantScalars f (shortExact_resolution' f hM))
    (Scheme.Modules.isFlasque_toConstantScalars f (isFlasque_constantFamily E))
    (Scheme.Modules.isFlasque_toConstantScalars f (isFlasque_partFamily E))
    (Scheme.Modules.isFlasque_toConstantScalars f (isFlasque_constantFamily M))
    (Scheme.Modules.isFlasque_toConstantScalars f (isFlasque_partFamily M))
  set N := LinearMap.range ((globalSections k X.toTopCat).map
      ((toConstantScalars f).map (toParts M (finite_compl f)))).hom ⊔
    LinearMap.range ((globalSections k X.toTopCat).map (constantsPartsMap D)).hom with hN
  let φ := N.mkQ ∘ₗ constantsAdeleParts (f := f) M
  have hD : ∀ b : CurveField.adeles (lattice f E), constantsAdeleParts M
      (CurveField.mapAdeles (constantsFibreMap_mem_lattice D) b) =
        ((globalSections k X.toTopCat).map (constantsPartsMap D)).hom
          (constantsAdeleParts E b) := fun b => by
    refine partFamily_ext M (eq_genericPoint_or_isClosed f) fun x => ?_
    refine (adeleParts_apply f M x _).trans ?_
    exact congrArg (constantsPartMap D x.1) (adeleParts_apply f E x b).symm
  have hle : (CurveField.principalPart (lattice f M)).comap
      (CurveField.adeles (lattice f M)).subtype ≤ LinearMap.ker φ := fun a ha =>
    (Submodule.Quotient.mk_eq_zero N).2
      (Submodule.mem_sup_left ((constantsAdeleParts_mem_range_iff hM a).2 ha))
  let ψ : CurveField.H1 (lattice f M) →ₗ[k] _ ⧸ N := Submodule.liftQ _ φ hle
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨p, rfl⟩ := N.mkQ_surjective q
    obtain ⟨a, rfl⟩ := surjective_adeleParts f M p
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  have hker : LinearMap.ker ψ =
      LinearMap.range (CurveField.mapH1 (constantsFibreMap_mem_lattice D)) := by
    ext q
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    constructor
    · intro ha
      obtain ⟨p, hp, _, ⟨r, rfl⟩, hpr⟩ :=
        Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero N).1 ha)
      obtain ⟨b, rfl⟩ := surjective_adeleParts f E r
      refine ⟨Submodule.Quotient.mk b, ((Submodule.Quotient.eq _).2 ?_).symm⟩
      refine Submodule.mem_comap.2 ((constantsAdeleParts_mem_range_iff (f := f) hM
        (a - CurveField.mapAdeles (constantsFibreMap_mem_lattice D) b)).1 ?_)
      rw [map_sub, hD]
      convert hp using 1
      exact sub_eq_iff_eq_add.2 hpr.symm
    · rintro ⟨c, hc⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ c
      rw [LinearMap.mem_ker, ← hc]
      refine (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_sup_right ⟨_, (hD b).symm⟩)
  exact ⟨e.trans ((ψ.quotKerEquivOfSurjective hψ).symm.trans (Submodule.quotEquivOfEq _ _ hker))⟩

end ClassicalLanglands.CurveBridge

end

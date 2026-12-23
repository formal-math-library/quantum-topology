import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedAcyclic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# The derived tensor product of the free module of rank one

The action `R ⊗_k R ⟶ R` is split, so the free module is acyclic for every relative bimodule: the
derived tensor product of it is the tensor product, in degree zero, and it is not zero as soon as
the bimodule is a sheaf with a non-zero global section.

## Main results

* `ClassicalLanglands.RelativeBimodule.nonempty_derivedTensor_free`
* `ClassicalLanglands.RelativeBimodule.nonempty_sheafTensor_free_iso`
* `ClassicalLanglands.RelativeBimodule.not_isZero_sheafTensor_free`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe w w' u

namespace ClassicalLanglands

section

variable {Y : TopCat.{u}} {k : Type u} [CommRing k] {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (α : constRing Y k ⟶ R)

/-- `r ↦ r ⊗ 1` splits the action on the free module. -/
theorem isSplitEpi_inducedAction_unit :
    IsSplitEpi ((inducedAction α).app (PresheafOfModules.unit R)) := by
  let s : ((induced α).obj (PresheafOfModules.unit R)).sections := PresheafOfModules.sectionsMk
    (fun U => inducedTmul α (PresheafOfModules.unit R) (le_refl U.unop) (1 : R.obj U) (1 : R.obj U))
    fun U V i => by
      refine (restrict_inducedTmul α (PresheafOfModules.unit R) i.unop le_rfl _ _).trans ?_
      refine (congrArg (fun r : R.obj (op V.unop) => inducedTmul α (PresheafOfModules.unit R)
        (i.unop.le.trans le_rfl) r (1 : R.obj U)) (map_one (R.map i).hom)).trans ?_
      refine ((scalarBimodule α).tmul_map (M := (PresheafOfModules.restrictScalars α).obj
          (PresheafOfModules.unit R)) ⟨U.unop, i.unop.le⟩ (V' := ⟨V.unop, le_rfl⟩) i.unop
        (1 : R.obj V) (1 : R.obj U)).symm.trans ?_
      exact congrArg ((scalarBimodule α).tmul (M := (PresheafOfModules.restrictScalars α).obj
        (PresheafOfModules.unit R)) ⟨V.unop, le_rfl⟩ (1 : R.obj V)) (map_one (R.map i).hom)
  refine ⟨⟨⟨(PresheafOfModules.unitHomEquiv _).symm s,
    (PresheafOfModules.unitHomEquiv _).injective (Subtype.ext (funext fun U => ?_))⟩⟩⟩
  change inducedActionApp α (PresheafOfModules.unit R) U.unop
    (((PresheafOfModules.unitHomEquiv _).symm s).app U (1 : R.obj U)) = (1 : R.obj U)
  have e : ((PresheafOfModules.unitHomEquiv _).symm s).app U (1 : R.obj U) = s.1 U :=
    congrArg (fun t : ((induced α).obj (PresheafOfModules.unit R)).sections => t.1 U)
      ((PresheafOfModules.unitHomEquiv _).apply_symm_apply s)
  rw [e]
  refine (inducedActionApp_tmul α (PresheafOfModules.unit R) le_rfl _ _).trans ?_
  exact (one_smul _ _).trans (map_one (R.map (homOfLE (le_refl U.unop)).op).hom)

end

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

/-- The free sheaf of modules of rank one. -/
abbrev freeModule (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj (PresheafOfModules.unit R.obj)

theorem quasiIso_tensorResolutionAugmentation_app_zero {N : SheafOfModules.{u} R} (hN : IsZero N) :
    QuasiIso ((tensorResolutionAugmentation α T).app N) := by
  have := (Functor.map_isZero (tensorResolution α T) hN).isIso
    (Functor.map_isZero (T.sheafTensorOnSheaves ⋙ HomologicalComplex.single _ (.up ℤ) 0) hN)
    ((tensorResolutionAugmentation α T).app N)
  infer_instance

/-- A complex with an acyclic module in degree zero and nothing else is acyclic. -/
theorem quasiIso_tensorComplexAugmentation_app_of_isZero
    {K : CochainComplex (SheafOfModules.{u} R) ℤ} (hz : ∀ p ≠ 0, IsZero (K.X p))
    {N : SheafOfModules.{u} R} (e : K.X 0 = N)
    (h : QuasiIso ((tensorResolutionAugmentation α T).app N)) :
    QuasiIso ((tensorComplexAugmentation α T).app K) :=
  quasiIso_tensorComplexAugmentation_app α T K (b := 0) (fun p hp => hz p (ne_of_gt hp)) fun p => by
    by_cases hp : p = 0
    · subst hp e
      exact h
    · exact quasiIso_tensorResolutionAugmentation_app_zero α T (hz p hp)

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- The derived tensor product of an acyclic complex is its tensor product. -/
theorem nonempty_derivedTensor_iso {K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (h : QuasiIso ((tensorComplexAugmentation α T).app K)) :
    Nonempty ((derivedTensor α T).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((T.sheafTensorOnSheaves.mapHomologicalComplex _).obj K)) :=
  ⟨(derivedTensorFactors α T).app K ≪≫
    asIso (DerivedCategory.Q.map ((tensorComplexAugmentation α T).app K))⟩

/-- The derived tensor product of the free module is its tensor product, in degree zero. -/
theorem nonempty_derivedTensor_free :
    Nonempty ((derivedTensor α T).obj ((DerivedCategory.singleFunctor _ 0).obj (freeModule R)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (T.sheafTensorOnSheaves.obj (freeModule R))) := by
  have h : QuasiIso ((tensorResolutionAugmentation α T).app (freeModule R)) :=
    (congrArg (a₁ := freeModule R) (a₂ := (PresheafOfModules.sheafification (𝟙 R.obj)).obj _)
      (fun N => QuasiIso ((tensorResolutionAugmentation α T).app N)) rfl).mpr
        (quasiIso_tensorResolutionAugmentation_app_sheafification α T _
          (isSplitEpi_inducedAction_unit α))
  obtain ⟨e⟩ := nonempty_derivedTensor_iso α T (quasiIso_tensorComplexAugmentation_app_of_isZero α T
    (fun _ => HomologicalComplex.isZero_single_obj_X _ _ _ _)
    (HomologicalComplex.single_obj_X_self _ _ _) h)
  exact ⟨(derivedTensor α T).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫ e ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      T.sheafTensorOnSheaves (ComplexShape.up ℤ) 0).app (freeModule R)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm⟩

omit [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)] in
/-- The tensor product with the presheaf of rings is the bimodule. -/
theorem nonempty_tensorObj_unit_iso :
    Nonempty (T.tensorObj (PresheafOfModules.unit R.obj) ≅ T.carrier) := by
  let pr : ∀ {U : Opens X} (V : Nhds f U),
      T.carrier.obj (op U) →+ R.obj.obj (op V.1) →+ T.carrier.obj (op U) := fun {U} V =>
    AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun r => T.act V.2 (MulOpposite.op r) t)
        fun r r' => by rw [MulOpposite.op_add, map_add]; rfl)
      fun t t' => AddMonoidHom.ext fun r => map_add (T.act V.2 (MulOpposite.op r)) t t'
  let back : ∀ U : Opens X,
      T.TensorObj (PresheafOfModules.unit R.obj) U →ₗ[S.obj.obj (op U)] T.carrier.obj (op U) :=
    fun U => T.lift (RingHom.id _) (fun V => pr V)
      (fun V s t r => (T.act V.2 (MulOpposite.op r)).map_smul s t)
      (fun V r t m => by
        change T.act V.2 (MulOpposite.op m) (T.act V.2 (MulOpposite.op r) t) =
          T.act V.2 (MulOpposite.op ((show R.obj.obj (op V.1) from r) *
            (show R.obj.obj (op V.1) from m))) t
        rw [MulOpposite.op_mul, map_mul]
        rfl)
      fun V V' j t m => (T.act_map_right j V'.2 m t).symm
  let top : ∀ U : Opens X, Nhds f U := fun U => ⟨⊤, fun _ _ => trivial⟩
  have bij : ∀ U : Opens X, Function.Bijective (back U) := fun U => by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun t => T.tmul (top U) t (1 : R.obj.obj (op ⊤)), fun z => ?_, fun t => ?_⟩
    · refine DFunLike.congr_fun (T.tensor_ext (φ := AddMonoidHom.mk'
        (fun z => T.tmul (M := PresheafOfModules.unit R.obj) (top U) (back U z)
          (1 : R.obj.obj (op ⊤))) fun z z' => by
            rw [map_add]
            exact T.add_tmul _ _ _ _)
        (ψ := AddMonoidHom.id _) fun V t m => ?_) z
      change T.tmul (top U) (back U (T.tmul V t m)) _ = T.tmul V t m
      refine (congrArg (T.tmul (M := PresheafOfModules.unit R.obj) (top U) · _)
        (T.lift_tmul _ _ _ _ _ V t m)).trans ?_
      refine (T.tmul_map (top U) (V' := V) (homOfLE le_top) _ _).symm.trans
        ((T.act_tmul V (show R.obj.obj (op V.1) from m) t _).trans (congrArg (T.tmul V t) ?_))
      exact (congrArg ((show R.obj.obj (op V.1) from m) * ·)
        (map_one (R.obj.map (homOfLE le_top).op).hom)).trans (mul_one _)
    · refine (T.lift_tmul _ _ _ _ _ (top U) t _).trans ?_
      change T.act _ (MulOpposite.op 1) t = t
      rw [MulOpposite.op_one, map_one]
      rfl
  exact ⟨PresheafOfModules.isoMk
    (fun U => (LinearEquiv.ofBijective (back U.unop) (bij _)).toModuleIso)
    fun U U' i => ModuleCat.hom_ext (LinearMap.ext fun z => DFunLike.congr_fun
      (T.tensor_ext
        (φ := (back U'.unop).toAddMonoidHom.comp (T.restrict i.unop).toAddMonoidHom)
        (ψ := (T.res i.unop).comp (back U.unop).toAddMonoidHom) fun V t m => by
        change back _ (T.restrict i.unop (T.tmul V t m)) = T.res i.unop (back _ (T.tmul V t m))
        rw [restrict_tmul]
        refine (T.lift_tmul _ _ _ _ _ (nhdsMap i.unop V) (T.res i.unop t) m).trans (Eq.trans ?_
          (congrArg (T.res i.unop) (T.lift_tmul _ _ _ _ _ V t m)).symm)
        exact (T.res_act i.unop V.2 m t).symm) z)⟩

omit [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)] in
/-- Tensoring the free module with a bimodule that is a sheaf gives the bimodule. -/
theorem nonempty_sheafTensor_free_iso
    (hT : Presheaf.IsSheaf (Opens.grothendieckTopology X) T.carrier.presheaf) :
    Nonempty (T.sheafTensorOnSheaves.obj (freeModule R) ≅ ⟨T.carrier, hT⟩) := by
  let η : PresheafOfModules.unit R.obj ⟶ (SheafOfModules.forget R).obj (freeModule R) :=
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit.app _
  have hu : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map η) :=
    isIso_sheafification_map_unit (PresheafOfModules.unit R.obj)
  have hη : IsIso (T.sheafTensor.map η) :=
    (NatIso.isIso_map_iff T.tensorSheafifyIso η).1 (Functor.map_isIso
      (SheafOfModules.forget R ⋙ T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj))
      ((PresheafOfModules.sheafification (𝟙 R.obj)).map η))
  obtain ⟨e⟩ := T.nonempty_tensorObj_unit_iso
  let N : SheafOfModules.{u} S := ⟨T.carrier, hT⟩
  exact ⟨(asIso (T.sheafTensor.map η)).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 S.obj)).mapIso e ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).counit).app N⟩

omit [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)] in
/-- Tensoring the free module with a bimodule that is a sheaf with a non-zero global section
gives a non-zero sheaf. -/
theorem not_isZero_sheafTensor_free (hT : Presheaf.IsSheaf (Opens.grothendieckTopology X)
      T.carrier.presheaf)
    (x : T.carrier.obj (op ⊤)) (hx : x ≠ 0) :
    ¬ IsZero (T.sheafTensorOnSheaves.obj (freeModule R)) := by
  intro h
  obtain ⟨e⟩ := T.nonempty_sheafTensor_free_iso hT
  have h0 : IsZero (⟨T.carrier, hT⟩ : SheafOfModules.{u} S) := h.of_iso e.symm
  exact hx (congrArg (fun φ : (⟨T.carrier, hT⟩ : SheafOfModules.{u} S) ⟶ _ => φ.val.app (op ⊤) x)
    (h0.eq_of_src (𝟙 _) 0))

end RelativeBimodule

end ClassicalLanglands

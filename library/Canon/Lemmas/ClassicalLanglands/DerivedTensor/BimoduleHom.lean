import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor

/-!
# Maps of relative bimodules

A map of the underlying presheaves of two bimodules along `f` that commutes with the right actions
gives maps of their tensor products.  If it is bijective on stalks it gives an isomorphism of the
sheafified tensor products, so of the derived ones.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorMapBimodule`.
* `ClassicalLanglands.RelativeBimodule.sheafTensorIsoOfStalk`.
* `ClassicalLanglands.RelativeBimodule.derivedTensorIsoOfStalk`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HomologicalComplex₂

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk moduleStalk stalkObj moduleGerm exists_ringGerm_eq)

variable {X Y : TopCat.{u}} {f : X ⟶ Y}

section Presheaf

variable {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {T T' : RelativeBimodule f S R} (θ : T.carrier ⟶ T'.carrier)

variable (T T') in
/-- A map of the carriers commutes with the right actions. -/
def IsBimoduleMap (θ : T.carrier ⟶ T'.carrier) : Prop :=
  ∀ {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (r : R.obj (op V))
    (t : T.carrier.obj (op U)),
    θ.app (op U) (T.act h (MulOpposite.op r) t) = T'.act h (MulOpposite.op r) (θ.app (op U) t)

variable (hθ : IsBimoduleMap T T' θ)

/-- `t ⊗ m ↦ θ t ⊗ m`, on one open. -/
def tensorMapBimoduleApp (M : PresheafOfModules.{u} R) (U : Opens X) :
    T.TensorObj M U →ₗ[S.obj (op U)] T'.TensorObj M U :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => T'.tmul V (θ.app (op U) t) m) fun m n => T'.tmul_add V _ m n)
      fun t t' => AddMonoidHom.ext fun m => by
        show T'.tmul V (θ.app (op U) (t + t')) m = T'.tmul V (θ.app (op U) t) m + _
        rw [map_add]
        exact T'.add_tmul V _ _ m)
    (fun V s t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [map_smul]
      exact (T'.smul_tmul V s _ m).symm)
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [hθ]
      exact T'.act_tmul V r _ m)
    fun V V' j t m => (T'.tmul_map V j _ m).symm

theorem tensorMapBimoduleApp_tmul (M : PresheafOfModules.{u} R) {U : Opens X} (V : Nhds f U)
    (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    tensorMapBimoduleApp θ hθ M U (T.tmul V t m) = T'.tmul V (θ.app (op U) t) m :=
  T.lift_tmul _ _ _ _ _ V t m

/-- The natural map of tensor products given by a map of bimodules. -/
def tensorMapBimodule : T.tensor ⟶ T'.tensor where
  app M := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (tensorMapBimoduleApp θ hθ M U.unop).toAddMonoidHom
      naturality := fun U U' i => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
        change tensorMapBimoduleApp θ hθ M U'.unop (T.restrict i.unop (T.tmul V t m)) =
          T'.restrict i.unop (tensorMapBimoduleApp θ hθ M U.unop (T.tmul V t m))
        rw [T.restrict_tmul, tensorMapBimoduleApp_tmul, tensorMapBimoduleApp_tmul,
          T'.restrict_tmul]
        exact congrArg (fun z => T'.tmul (nhdsMap i.unop V) z m)
          (PresheafOfModules.naturality_apply θ i t)) }
    fun U s z => (tensorMapBimoduleApp θ hθ M U.unop).map_smul s z
  naturality M M' φ := (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <|
    funext fun U => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
      change tensorMapBimoduleApp θ hθ M' U.unop (T.tensorMapApp φ U.unop (T.tmul V t m)) =
        T'.tensorMapApp φ U.unop (tensorMapBimoduleApp θ hθ M U.unop (T.tmul V t m))
      rw [T.tensorMapApp_tmul, tensorMapBimoduleApp_tmul, tensorMapBimoduleApp_tmul,
        T'.tensorMapApp_tmul])

/-- The map of stalks given by a map of bimodules. -/
def rightStalkMap (x : X) : T.RightStalk x →+ T'.RightStalk x :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf S).map θ)).hom

theorem rightStalkMap_germ {U : Opens X} {x : X} (hx : x ∈ U) (t : T.carrier.obj (op U)) :
    rightStalkMap θ x (T.rightGerm U x hx t) = T'.rightGerm U x hx (θ.app (op U) t) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ((PresheafOfModules.toPresheaf S).map θ) t

include hθ in
/-- The map of stalks commutes with the right action. -/
theorem rightStalkMap_smul (x : X) (r : ringStalk R (f x)) (t : T.RightStalk x) :
    rightStalkMap θ x (MulOpposite.op r • t) = MulOpposite.op r • rightStalkMap θ x t := by
  obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq r
  obtain ⟨U, hU, t, rfl⟩ := T.exists_rightGerm_eq t
  let W : Opens X := U ⊓ (Opens.map f).obj V
  rw [← T.rightGerm_res (homOfLE (inf_le_left : W ≤ U)) (show x ∈ W from ⟨hU, hV⟩) t,
    T.op_ringGerm_smul hV r inf_le_right, rightStalkMap_germ, rightStalkMap_germ,
    T'.op_ringGerm_smul hV r inf_le_right]
  exact congrArg (T'.rightGerm W x _) (hθ _ r _)

/-- The map of balanced tensor products of stalks given by a map of bimodules. -/
def stalkTensorMapBimodule (x : X) (N : ModuleCat.{u} (ringStalk R (f x))) :
    T.StalkTensorObj x N →+ T'.StalkTensorObj x N :=
  T.stalkTensorLift (T'.stalkTmul.comp (rightStalkMap θ x)) fun t r n => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, rightStalkMap_smul θ hθ,
      T'.stalkTmul_smul]

/-- A map bijective on stalks gives a bijection of the balanced tensor products. -/
theorem stalkTensorMapBimodule_bijective {x : X} (h : Function.Bijective (rightStalkMap θ x))
    (N : ModuleCat.{u} (ringStalk R (f x))) :
    Function.Bijective (stalkTensorMapBimodule θ hθ x N) := by
  let e := AddEquiv.ofBijective _ h
  let ψ : T'.StalkTensorObj x N →+ T.StalkTensorObj x N :=
    T'.stalkTensorLift (T.stalkTmul.comp e.symm.toAddMonoidHom) fun t r n => by
      have : e.symm (MulOpposite.op r • t) = MulOpposite.op r • e.symm t :=
        e.symm_apply_eq.2 ((congrArg _ (e.apply_symm_apply t).symm).trans
          (rightStalkMap_smul θ hθ x r (e.symm t)).symm)
      exact (congrArg (fun z => T.stalkTmul z n) this).trans (T.stalkTmul_smul _ r n)
  have h₁ : ψ.comp (stalkTensorMapBimodule θ hθ x N) = AddMonoidHom.id _ :=
    T.stalkTensor_ext fun t n => congrArg (fun z => T.stalkTmul z n) (e.symm_apply_apply t)
  have h₂ : (stalkTensorMapBimodule θ hθ x N).comp ψ = AddMonoidHom.id _ :=
    T'.stalkTensor_ext fun t n => congrArg (fun z => T'.stalkTmul z n) (e.apply_symm_apply t)
  exact ((stalkTensorMapBimodule θ hθ x N).toAddEquiv ψ h₁ h₂).bijective

/-- On stalks the map of tensor products is the map of balanced tensor products. -/
theorem isIso_stalk_tensorMapBimodule {x : X} (h : Function.Bijective (rightStalkMap θ x))
    (M : PresheafOfModules.{u} R) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf S).map ((tensorMapBimodule θ hθ).app M))) := by
  let φ := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf S).map ((tensorMapBimodule θ hθ).app M))).hom
  have key : (T'.stalkTensorEquiv x M).toAddMonoidHom.comp φ =
      (stalkTensorMapBimodule θ hθ x (stalkObj M (f x))).comp
        (T.stalkTensorEquiv x M).toAddMonoidHom :=
    DerivedTensor.stalk_addHom_ext fun U hx z => DFunLike.congr_fun (T.tensor_ext
      (φ := ((T'.stalkTensorEquiv x M).toAddMonoidHom.comp φ).comp (T.tensorGerm M U x hx))
      (ψ := ((stalkTensorMapBimodule θ hθ x (stalkObj M (f x))).comp
        (T.stalkTensorEquiv x M).toAddMonoidHom).comp (T.tensorGerm M U x hx)) fun V t m => by
      change T'.stalkTensorEquiv x M (φ (T.tensorGerm M U x hx _)) =
        stalkTensorMapBimodule θ hθ x _ (T.stalkTensorEquiv x M (T.tensorGerm M U x hx _))
      rw [T.stalkTensorEquiv_germ]
      refine (congrArg (T'.stalkTensorEquiv x M)
        ((TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx _ _).trans
          (congrArg (T'.tensorGerm M U x hx)
            (tensorMapBimoduleApp_tmul θ hθ M V t m)))).trans ?_
      refine (T'.stalkTensorEquiv_germ M U hx V _ m).trans ?_
      exact congrArg (fun z => T'.stalkTmul z (moduleGerm M V.1 (f x) (V.2 hx) m))
        (rightStalkMap_germ θ hx t).symm) z
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  refine ((T'.stalkTensorEquiv x M).bijective.of_comp_iff' φ).1 ?_
  rw [show ⇑(T'.stalkTensorEquiv x M) ∘ φ = (stalkTensorMapBimodule θ hθ x (stalkObj M (f x))) ∘
    (T.stalkTensorEquiv x M) from funext (DFunLike.congr_fun key)]
  exact (stalkTensorMapBimodule_bijective θ hθ h _).comp (T.stalkTensorEquiv x M).bijective

end Presheaf

section Sheaf

variable {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T T' : RelativeBimodule f S.obj R.obj}
  (θ : T.carrier ⟶ T'.carrier) (hθ : IsBimoduleMap T T' θ)
  (h : ∀ x, Function.Bijective (rightStalkMap θ x))

/-- **A map of bimodules bijective on stalks gives an isomorphism of sheafified tensor
products.** -/
def sheafTensorIsoOfStalk : T.sheafTensor ≅ T'.sheafTensor :=
  @asIso _ _ _ _ (Functor.whiskerRight (tensorMapBimodule θ hθ)
    (PresheafOfModules.sheafification (𝟙 S.obj))) <| by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun M => ?_
  refine SheafOfModules.isIso_of_stalkAb _ fun x => ?_
  have := isIso_stalk_tensorMapBimodule θ hθ (h x) M
  exact (NatIso.isIso_map_iff (sheafificationStalkIso x) ((tensorMapBimodule θ hθ).app M)).2 this

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- **A map of bimodules bijective on stalks gives an isomorphism of derived tensor products.** -/
def derivedTensorIsoOfStalk : derivedTensor α T ≅ derivedTensor α T' :=
  let e : tensorResolution α T ≅ tensorResolution α T' :=
    Functor.isoWhiskerLeft (SheafOfModules.forget R)
      (Functor.isoWhiskerLeft (inducedResolution α).chainComplexFunctor
        (Functor.isoWhiskerLeft (ComplexShape.embeddingDownNat.extendFunctor _)
          (NatIso.mapHomologicalComplex (sheafTensorIsoOfStalk θ hθ h) (ComplexShape.up ℤ))))
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ))
    (totalisation (tensorResolution α T) ⋙ DerivedCategory.Q)
    (totalisation (tensorResolution α T') ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (totalisationIso e) DerivedCategory.Q)

end Sheaf

end ClassicalLanglands.RelativeBimodule

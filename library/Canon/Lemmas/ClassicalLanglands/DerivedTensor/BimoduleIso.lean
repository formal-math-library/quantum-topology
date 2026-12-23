import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived

/-!
# Isomorphisms of relative bimodules

An isomorphism of bimodules on an open `U` is a family of bijections on the sections below `U`
linear over both actions and compatible with restriction. One on the whole space gives isomorphisms
of the tensor products and of the derived tensor products.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.IsoOn`
* `ClassicalLanglands.RelativeBimodule.IsoOn.tensorIso`,
  `ClassicalLanglands.RelativeBimodule.IsoOn.derivedTensorIso`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y}

section Presheaf

variable {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (T T' : RelativeBimodule f S R)

/-- An isomorphism of bimodules on the opens below `U`. -/
@[ext]
structure IsoOn (U : Opens X) where
  /-- The bijection on the sections over an open below `U`. -/
  app (V : Opens X) (hV : V ≤ U) : T.carrier.obj (op V) ≃+ T'.carrier.obj (op V)
  /-- It commutes with restriction. -/
  app_res {V V' : Opens X} (i : V' ⟶ V) (hV : V ≤ U) (t : T.carrier.obj (op V)) :
    app V' (i.le.trans hV) (T.res i t) = T'.res i (app V hV t)
  /-- It is linear over the left action. -/
  app_smul {V : Opens X} (hV : V ≤ U) (s : S.obj (op V)) (t : T.carrier.obj (op V)) :
    app V hV (s • t) = s • app V hV t
  /-- It is linear over the right action. -/
  app_act {V : Opens X} (hV : V ≤ U) {W : Opens Y} (h : V ≤ (Opens.map f).obj W)
    (r : R.obj (op W)) (t : T.carrier.obj (op V)) :
    app V hV (T.act h (MulOpposite.op r) t) = T'.act h (MulOpposite.op r) (app V hV t)

namespace IsoOn

variable {T T'} {U : Opens X}

/-- The restriction to a smaller open. -/
@[simps]
def restrict (e : IsoOn T T' U) {U' : Opens X} (h : U' ≤ U) : IsoOn T T' U' where
  app V hV := e.app V (hV.trans h)
  app_res i hV t := e.app_res i (hV.trans h) t
  app_smul hV s t := e.app_smul (hV.trans h) s t
  app_act hV _ h' r t := e.app_act (hV.trans h) h' r t

/-- The identity. -/
@[simps]
def refl (T : RelativeBimodule f S R) (U : Opens X) : IsoOn T T U where
  app _ _ := AddEquiv.refl _
  app_res _ _ _ := rfl
  app_smul _ _ _ := rfl
  app_act _ _ _ _ _ := rfl

/-- The inverse. -/
@[simps]
def symm (e : IsoOn T T' U) : IsoOn T' T U where
  app V hV := (e.app V hV).symm
  app_res i hV t := (e.app _ _).injective (by
    rw [AddEquiv.apply_symm_apply, e.app_res i hV, AddEquiv.apply_symm_apply])
  app_smul hV s t := (e.app _ _).injective (by
    rw [AddEquiv.apply_symm_apply, e.app_smul hV, AddEquiv.apply_symm_apply])
  app_act hV _ h r t := (e.app _ _).injective (by
    rw [AddEquiv.apply_symm_apply, e.app_act hV h, AddEquiv.apply_symm_apply])

/-- The composite. -/
@[simps]
def trans {T'' : RelativeBimodule f S R} (e : IsoOn T T' U) (e' : IsoOn T' T'' U) :
    IsoOn T T'' U where
  app V hV := (e.app V hV).trans (e'.app V hV)
  app_res i hV t := (congrArg _ (e.app_res i hV t)).trans (e'.app_res i hV _)
  app_smul hV s t := (congrArg _ (e.app_smul hV s t)).trans (e'.app_smul hV s _)
  app_act hV _ h r t := (congrArg _ (e.app_act hV h r t)).trans (e'.app_act hV h r _)

variable (e : IsoOn T T' ⊤) (M : PresheafOfModules.{u} R)

/-- `t ⊗ m ↦ e t ⊗ m` over one open. -/
def tensorApp (V : Opens X) : T.TensorObj M V →ₗ[S.obj (op V)] T'.TensorObj M V :=
  T.lift (RingHom.id _)
    (fun W => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => T'.tmul W (e.app V le_top t) m) fun m n => T'.tmul_add W _ m n)
      fun t t' => by
        ext m
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add]
        exact T'.add_tmul W _ _ m)
    (fun W s t m => by
      simp only [AddMonoidHom.mk'_apply, RingHom.id_apply]
      rw [e.app_smul]
      exact (T'.smul_tmul W _ _ m).symm)
    (fun W r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [e.app_act]
      exact T'.act_tmul W r _ m)
    fun W W' j t m => (T'.tmul_map W j _ m).symm

@[simp]
lemma tensorApp_tmul {V : Opens X} (W : Nhds f V) (t : T.carrier.obj (op V))
    (m : M.obj (op W.1)) :
    e.tensorApp M V (T.tmul W t m) = T'.tmul W (e.app V le_top t) m :=
  T.lift_tmul _ _ _ _ _ W t m

/-- `t ⊗ m ↦ e t ⊗ m`. -/
def tensorHom : T.tensor.obj M ⟶ T'.tensor.obj M :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (e.tensorApp M V.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (T.tensor_ext fun W t m => by
        change e.tensorApp M _ (T.restrict i.unop (T.tmul W t m)) =
          T'.restrict i.unop (e.tensorApp M _ (T.tmul W t m))
        rw [restrict_tmul, tensorApp_tmul, tensorApp_tmul, restrict_tmul]
        exact congrArg (fun z => T'.tmul (nhdsMap i.unop W) z m) (e.app_res i.unop le_top t)) }
    fun V s x => (e.tensorApp M V.unop).map_smul s x

lemma tensorHom_comp : e.tensorHom M ≫ e.symm.tensorHom M = 𝟙 _ :=
  (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <| funext fun V =>
    AddCommGrpCat.hom_ext (T.tensor_ext fun W t m => by
      change e.symm.tensorApp M _ (e.tensorApp M _ (T.tmul W t m)) = T.tmul W t m
      rw [tensorApp_tmul, tensorApp_tmul, symm_app, AddEquiv.symm_apply_apply])

/-- An isomorphism of bimodules gives an isomorphism of their tensor products. -/
def tensorIso : T.tensor ≅ T'.tensor :=
  NatIso.ofComponents
    (fun M => ⟨e.tensorHom M, e.symm.tensorHom M, e.tensorHom_comp M,
      e.symm.tensorHom_comp M⟩)
    fun {M N} a => (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <|
      funext fun V => AddCommGrpCat.hom_ext (T.tensor_ext fun W t m => by
        change e.tensorApp N _ (T.tensorMapApp a _ (T.tmul W t m)) =
          T'.tensorMapApp a _ (e.tensorApp M _ (T.tmul W t m))
        rw [tensorMapApp_tmul, tensorApp_tmul, tensorApp_tmul, tensorMapApp_tmul])

end IsoOn

end Presheaf

namespace IsoOn

variable {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T T' : RelativeBimodule f S.obj R.obj}
  (e : IsoOn T T' ⊤)

/-- The isomorphism of the sheafified tensor products. -/
def sheafTensorIso : T.sheafTensor ≅ T'.sheafTensor :=
  Functor.isoWhiskerRight e.tensorIso _

/-- The isomorphism of the tensored resolutions. -/
def tensorResolutionIso {k : Type u} [CommRing k] (α : constRing Y k ⟶ R.obj) :
    tensorResolution α T ≅ tensorResolution α T' :=
  Functor.isoWhiskerLeft (SheafOfModules.forget R)
    (Functor.isoWhiskerLeft (inducedResolution α).chainComplexFunctor
      (Functor.isoWhiskerLeft (ComplexShape.embeddingDownNat.extendFunctor _)
        (NatIso.mapHomologicalComplex e.sheafTensorIso (ComplexShape.up ℤ))))

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- An isomorphism of bimodules gives an isomorphism of the derived tensor products. -/
def derivedTensorIso : derivedTensor α T ≅ derivedTensor α T' :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ))
    (totalisation (tensorResolution α T) ⋙ DerivedCategory.Q)
    (totalisation (tensorResolution α T') ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (totalisationIso (e.tensorResolutionIso α)) DerivedCategory.Q)

end IsoOn

end ClassicalLanglands.RelativeBimodule

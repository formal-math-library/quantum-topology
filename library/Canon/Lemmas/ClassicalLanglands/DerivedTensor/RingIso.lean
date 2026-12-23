import Canon.Lemmas.Algebra.Homology.LeftResolutionMap
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionComplex
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Tensor products along isomorphisms of the sheaves of rings

Let `φ : S ≅ S'` and `ψ : R ≅ R'` be isomorphisms of presheaves of rings and let a bimodule over
`(S, R)` be identified, semilinearly, with one over `(S', R')`. Then tensor products, resolutions
by induced modules and derived tensor products correspond under restriction of scalars.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.SemilinearIso`.
* `ClassicalLanglands.RelativeBimodule.SemilinearIso.derivedTensorIso`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ w₄ u

namespace ClassicalLanglands

variable {X : TopCat.{u}}

section ScalarsIso

variable {S S' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} (φ : S ≅ S')

lemma ringIso_hom_inv_apply (U : (Opens X)ᵒᵖ) (s : S.obj U) :
    φ.inv.app U (φ.hom.app U s) = s :=
  ConcreteCategory.congr_hom (φ.hom_inv_id_app U) s

lemma ringIso_inv_hom_apply (U : (Opens X)ᵒᵖ) (s : S'.obj U) :
    φ.hom.app U (φ.inv.app U s) = s :=
  ConcreteCategory.congr_hom (φ.inv_hom_id_app U) s

/-- Restriction of scalars along an isomorphism is left adjoint to that along its inverse. -/
def presheafScalarsIsoAdjunction :
    PresheafOfModules.restrictScalars φ.hom ⊣ PresheafOfModules.restrictScalars φ.inv where
  unit :=
    { app := fun M => PresheafOfModules.homMk (𝟙 _) fun U (s : S'.obj U) (x : M.obj U) =>
        congrArg (fun a : S'.obj U => a • x) (ringIso_inv_hom_apply φ U s).symm
      naturality := fun _ _ _ => (PresheafOfModules.toPresheaf S').map_injective rfl }
  counit :=
    { app := fun M => PresheafOfModules.homMk (𝟙 _) fun U (s : S.obj U) (x : M.obj U) =>
        congrArg (fun a : S.obj U => a • x) (ringIso_hom_inv_apply φ U s)
      naturality := fun _ _ _ => (PresheafOfModules.toPresheaf S).map_injective rfl }
  left_triangle_components _ := (PresheafOfModules.toPresheaf S).map_injective rfl
  right_triangle_components _ := (PresheafOfModules.toPresheaf S').map_injective rfl

instance : PreservesFiniteLimits (PresheafOfModules.restrictScalars.{u} φ.hom) :=
  have : PreservesLimitsOfSize.{0, 0} (PresheafOfModules.restrictScalars.{u} φ.hom) :=
    (presheafScalarsIsoAdjunction φ.symm).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

end ScalarsIso

section SheafScalarsIso

variable {S S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (φ : S ≅ S')

/-- The isomorphism of the presheaves underlying isomorphic sheaves of rings. -/
abbrev presheafIso : S.obj ≅ S'.obj :=
  (sheafToPresheaf _ _).mapIso φ

/-- Restriction of scalars of sheaves along an isomorphism is left adjoint to that along its
inverse. -/
def sheafScalarsIsoAdjunction :
    SheafOfModules.restrictScalars.{u} φ.hom ⊣ SheafOfModules.restrictScalars.{u} φ.inv where
  unit :=
    { app := fun M => ⟨(presheafScalarsIsoAdjunction (presheafIso φ)).unit.app M.val⟩
      naturality := fun _ _ f => SheafOfModules.hom_ext
        ((presheafScalarsIsoAdjunction (presheafIso φ)).unit.naturality f.val) }
  counit :=
    { app := fun M => ⟨(presheafScalarsIsoAdjunction (presheafIso φ)).counit.app M.val⟩
      naturality := fun _ _ f => SheafOfModules.hom_ext
        ((presheafScalarsIsoAdjunction (presheafIso φ)).counit.naturality f.val) }
  left_triangle_components M := SheafOfModules.hom_ext
    ((presheafScalarsIsoAdjunction (presheafIso φ)).left_triangle_components M.val)
  right_triangle_components M := SheafOfModules.hom_ext
    ((presheafScalarsIsoAdjunction (presheafIso φ)).right_triangle_components M.val)

instance : (SheafOfModules.restrictScalars.{u} φ.hom).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u} φ.hom) :=
  have : PreservesLimitsOfSize.{0, 0} (SheafOfModules.restrictScalars.{u} φ.hom) :=
    (sheafScalarsIsoAdjunction φ.symm).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

instance : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u} φ.hom) :=
  have : PreservesColimitsOfSize.{0, 0} (SheafOfModules.restrictScalars.{u} φ.hom) :=
    (sheafScalarsIsoAdjunction φ).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : (SheafOfModules.restrictScalars.{u} φ.hom).IsLeftAdjoint :=
  (sheafScalarsIsoAdjunction φ).isLeftAdjoint

/-- Sheafification commutes with restriction of scalars along an isomorphism. -/
def sheafificationScalarsIso :
    PresheafOfModules.restrictScalars (presheafIso φ).hom ⋙
        PresheafOfModules.sheafification (𝟙 S.obj) ≅
      PresheafOfModules.sheafification (𝟙 S'.obj) ⋙ SheafOfModules.restrictScalars φ.hom :=
  (((presheafScalarsIsoAdjunction (presheafIso φ)).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj))).ofNatIsoRight
      (G := SheafOfModules.restrictScalars φ.inv ⋙ SheafOfModules.forget S' ⋙
        PresheafOfModules.restrictScalars (𝟙 S'.obj))
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (PresheafOfModules.toPresheaf S'.obj).map_injective rfl)).leftAdjointUniq
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S'.obj)).comp (sheafScalarsIsoAdjunction φ))

end SheafScalarsIso

namespace RelativeBimodule

variable {Y : TopCat.{u}} {f : X ⟶ Y}

section Presheaf

variable {S S' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R R' : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (T : RelativeBimodule f S R) (T' : RelativeBimodule f S' R') (φ : S ≅ S') (ψ : R ≅ R')

/-- An identification of bimodules over isomorphic presheaves of rings. -/
structure SemilinearIso where
  /-- The bijection on sections. -/
  app (U : Opens X) : T.carrier.obj (op U) ≃+ T'.carrier.obj (op U)
  /-- It commutes with restriction. -/
  app_res {U U' : Opens X} (i : U' ⟶ U) (t : T.carrier.obj (op U)) :
    app U' (T.res i t) = T'.res i (app U t)
  /-- It is semilinear over the left action. -/
  app_smul {U : Opens X} (s : S.obj (op U)) (t : T.carrier.obj (op U)) :
    app U (s • t) = φ.hom.app (op U) s • app U t
  /-- It is semilinear over the right action. -/
  app_act {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (r : R.obj (op V))
    (t : T.carrier.obj (op U)) :
    app U (T.act h (MulOpposite.op r) t) =
      T'.act h (MulOpposite.op (ψ.hom.app (op V) r)) (app U t)

namespace SemilinearIso

variable {T T' φ ψ}

/-- The identification the other way round. -/
def symm (e : SemilinearIso T T' φ ψ) : SemilinearIso T' T φ.symm ψ.symm where
  app U := (e.app U).symm
  app_res i t := (e.app _).injective (by
    rw [AddEquiv.apply_symm_apply, e.app_res, AddEquiv.apply_symm_apply])
  app_smul s t := (e.app _).injective (by
    rw [AddEquiv.apply_symm_apply, e.app_smul, AddEquiv.apply_symm_apply, Iso.symm_hom,
      ringIso_inv_hom_apply])
  app_act h r t := (e.app _).injective (by
    rw [AddEquiv.apply_symm_apply, e.app_act, AddEquiv.apply_symm_apply, Iso.symm_hom,
      ringIso_inv_hom_apply])

variable (e : SemilinearIso T T' φ ψ) {N : PresheafOfModules.{u} R} {M : PresheafOfModules.{u} R'}
  (τ : ∀ V : Opens Y, N.obj (op V) →+ M.obj (op V))
  (hτ : ∀ V (r : R.obj (op V)) n, τ V (r • n) = ψ.hom.app (op V) r • τ V n)
  (hτ' : ∀ {V V' : Opens Y} (j : V' ⟶ V) n, τ V' (N.map j.op n) = M.map j.op (τ V n))
  (U : Opens X)

/-- `t ⊗ n ↦ e t ⊗ τ n`. -/
def tensorApp : T.TensorObj N U →ₛₗ[(φ.hom.app (op U)).hom] T'.TensorObj M U :=
  T.lift (φ.hom.app (op U)).hom
    (fun W => AddMonoidHom.mk' (fun t => (AddMonoidHom.mk'
        (fun m => T'.tmul W (e.app U t) m) fun m n => T'.tmul_add W _ m n).comp (τ W.1))
      fun t t' => AddMonoidHom.ext fun n => by
        change T'.tmul W (e.app U (t + t')) (τ W.1 n) =
          T'.tmul W (e.app U t) (τ W.1 n) + T'.tmul W (e.app U t') (τ W.1 n)
        rw [map_add]
        exact T'.add_tmul W _ _ _)
    (fun W s t n => by
      change T'.tmul W (e.app U (s • t)) (τ W.1 n) =
        φ.hom.app (op U) s • T'.tmul W (e.app U t) (τ W.1 n)
      rw [e.app_smul]
      exact (T'.smul_tmul W _ _ _).symm)
    (fun W r t n => by
      change T'.tmul W (e.app U (T.act W.2 (MulOpposite.op r) t)) (τ W.1 n) =
        T'.tmul W (e.app U t) (τ W.1 (r • n))
      rw [e.app_act, hτ]
      exact T'.act_tmul W _ _ _)
    fun W W' j t n => by
      change T'.tmul W (e.app U t) (τ W.1 n) = T'.tmul W' (e.app U t) (τ W'.1 (N.map j.op n))
      rw [hτ']
      exact (T'.tmul_map W j _ _).symm

lemma tensorApp_tmul (W : Nhds f U) (t : T.carrier.obj (op U)) (n : N.obj (op W.1)) :
    e.tensorApp τ hτ hτ' U (T.tmul W t n) = T'.tmul W (e.app U t) (τ W.1 n) :=
  T.lift_tmul _ _ _ _ _ W t n

/-- A bijective change of modules gives `T ⊗ N ≅ T' ⊗ M` on one open. -/
def tensorEquiv (σ : ∀ V : Opens Y, M.obj (op V) →+ N.obj (op V))
    (hσ : ∀ V (r : R'.obj (op V)) m, σ V (r • m) = ψ.inv.app (op V) r • σ V m)
    (hσ' : ∀ {V V' : Opens Y} (j : V' ⟶ V) m, σ V' (M.map j.op m) = N.map j.op (σ V m))
    (h₁ : ∀ V n, σ V (τ V n) = n) (h₂ : ∀ V m, τ V (σ V m) = m) :
    T.TensorObj N U ≃+ T'.TensorObj M U where
  toFun := e.tensorApp τ hτ hτ' U
  invFun := e.symm.tensorApp σ hσ hσ' U
  left_inv := DFunLike.congr_fun (T.tensor_ext
    (φ := (e.symm.tensorApp σ hσ hσ' U).toAddMonoidHom.comp
      (e.tensorApp τ hτ hτ' U).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun W t n => by
      change e.symm.tensorApp σ hσ hσ' U (e.tensorApp τ hτ hτ' U (T.tmul W t n)) = T.tmul W t n
      rw [tensorApp_tmul, tensorApp_tmul, h₁]
      exact congrArg (fun t' => T.tmul W t' n) ((e.app U).symm_apply_apply t))
  right_inv := DFunLike.congr_fun (T'.tensor_ext
    (φ := (e.tensorApp τ hτ hτ' U).toAddMonoidHom.comp
      (e.symm.tensorApp σ hσ hσ' U).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun W t m => by
      change e.tensorApp τ hτ hτ' U (e.symm.tensorApp σ hσ hσ' U (T'.tmul W t m)) = T'.tmul W t m
      rw [tensorApp_tmul, tensorApp_tmul, h₂]
      exact congrArg (fun t' => T'.tmul W t' m) ((e.app U).apply_symm_apply t))
  map_add' := map_add _

/-- The identity, from the restriction of scalars. -/
abbrev scalarsId (M : PresheafOfModules.{u} R') (V : Opens Y) :
    ((PresheafOfModules.restrictScalars ψ.hom).obj M).obj (op V) →+ M.obj (op V) :=
  AddMonoidHom.mk' (fun m => m) fun _ _ => rfl

lemma scalarsId_smul (M : PresheafOfModules.{u} R') (V : Opens Y) (r : R.obj (op V))
    (m : ((PresheafOfModules.restrictScalars ψ.hom).obj M).obj (op V)) :
    scalarsId (ψ := ψ) M V (r • m) = ψ.hom.app (op V) r • scalarsId (ψ := ψ) M V m :=
  rfl

/-- `T ⊗ M` and `T' ⊗ M` on one open. -/
abbrev tensorScalarsEquiv (M : PresheafOfModules.{u} R') (U : Opens X) :
    T.TensorObj ((PresheafOfModules.restrictScalars ψ.hom).obj M) U ≃+ T'.TensorObj M U :=
  e.tensorEquiv (N := (PresheafOfModules.restrictScalars ψ.hom).obj M) (M := M)
    (scalarsId M) (scalarsId_smul M) (fun _ _ => rfl) U
    (fun _ => AddMonoidHom.mk' (fun m => m) fun _ _ => rfl)
    (fun V r m => (congrArg (fun a : R'.obj (op V) => a • (show M.obj (op V) from m))
      (ringIso_inv_hom_apply ψ (op V) r)).symm)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

lemma tensorScalarsEquiv_tmul (M : PresheafOfModules.{u} R') (U : Opens X) (W : Nhds f U)
    (t : T.carrier.obj (op U))
    (m : ((PresheafOfModules.restrictScalars ψ.hom).obj M).obj (op W.1)) :
    e.tensorScalarsEquiv M U (T.tmul W t m) = T'.tmul W (e.app U t) (scalarsId M W.1 m) :=
  e.tensorApp_tmul (N := (PresheafOfModules.restrictScalars ψ.hom).obj M) (M := M) (scalarsId M)
    (scalarsId_smul M) (fun _ _ => rfl) U W t m

/-- `T ⊗ M` and `T' ⊗ M` on one open, linearly. -/
def tensorAppIso (M : PresheafOfModules.{u} R') (V : (Opens X)ᵒᵖ) :
    (T.tensor.obj ((PresheafOfModules.restrictScalars ψ.hom).obj M)).obj V ≅
      ((PresheafOfModules.restrictScalars φ.hom).obj (T'.tensor.obj M)).obj V :=
  let h := ModuleCat.ofHom
    (X := T.TensorObj ((PresheafOfModules.restrictScalars ψ.hom).obj M) V.unop)
    (Y := ((PresheafOfModules.restrictScalars φ.hom).obj (T'.tensor.obj M)).obj (op V.unop))
    { toFun := e.tensorScalarsEquiv M V.unop
      map_add' := map_add _
      map_smul' := fun s x =>
        (e.tensorApp (N := (PresheafOfModules.restrictScalars ψ.hom).obj M) (M := M)
          (scalarsId M) (scalarsId_smul M) (fun _ _ => rfl) V.unop).map_smulₛₗ s x }
  @asIso _ _ _ _ h ((ConcreteCategory.isIso_iff_bijective h).2
    (e.tensorScalarsEquiv M V.unop).bijective)

/-- The tensor products correspond. -/
def tensorIso : PresheafOfModules.restrictScalars ψ.hom ⋙ T.tensor ≅
    T'.tensor ⋙ PresheafOfModules.restrictScalars φ.hom :=
  NatIso.ofComponents
    (fun M => PresheafOfModules.isoMk (e.tensorAppIso M)
      fun {V V'} i => ModuleCat.hom_ext (LinearMap.ext fun x => DFunLike.congr_fun (T.tensor_ext
        (φ := (e.tensorScalarsEquiv M V'.unop).toAddMonoidHom.comp
          (T.restrict i.unop).toAddMonoidHom)
        (ψ := (T'.restrict i.unop).toAddMonoidHom.comp
          (e.tensorScalarsEquiv M V.unop).toAddMonoidHom)
        fun W t m => by
          change e.tensorScalarsEquiv M _ (T.restrict i.unop (T.tmul W t m)) =
            T'.restrict i.unop (e.tensorScalarsEquiv M _ (T.tmul W t m))
          rw [restrict_tmul, tensorScalarsEquiv_tmul, tensorScalarsEquiv_tmul, restrict_tmul,
            e.app_res]) x))
    fun {M N} a => (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <|
      funext fun V => AddCommGrpCat.hom_ext (T.tensor_ext fun W t m => by
        change e.tensorScalarsEquiv N _
            (T.tensorMapApp ((PresheafOfModules.restrictScalars ψ.hom).map a) _ (T.tmul W t m)) =
          T'.tensorMapApp a _ (e.tensorScalarsEquiv M _ (T.tmul W t m))
        rw [tensorMapApp_tmul, tensorScalarsEquiv_tmul, tensorScalarsEquiv_tmul, tensorMapApp_tmul]
        rfl)

end SemilinearIso

end Presheaf

section Induced

variable {k : Type u} [CommRing k] {R R' : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (α : constRing Y k ⟶ R) (ψ : R ≅ R')

/-- The bimodules of scalars correspond. -/
def scalarSemilinearIso :
    SemilinearIso (scalarBimodule α) (scalarBimodule (α ≫ ψ.hom)) ψ (Iso.refl _) where
  app U := (ψ.app (op U)).ringCatIsoToRingEquiv.toAddEquiv
  app_res i t := ConcreteCategory.congr_hom (ψ.hom.naturality i.op) t
  app_smul {U} s t := map_mul (ψ.hom.app (op U)).hom s (show R.obj (op U) from t)
  app_act {U} _ _ c t :=
    map_mul (ψ.hom.app (op U)).hom (show R.obj (op U) from t) ((α.app (op U)).hom c)

/-- Restriction of scalars to the constants, either way. -/
def constantsScalarsIso :
    PresheafOfModules.restrictScalars ψ.hom ⋙ PresheafOfModules.restrictScalars α ≅
      PresheafOfModules.restrictScalars (α ≫ ψ.hom) ⋙
        PresheafOfModules.restrictScalars (Iso.refl (constRing Y k)).hom :=
  NatIso.ofComponents (fun _ => PresheafOfModules.isoMk (fun _ => Iso.refl _) fun _ _ _ => rfl)
    fun _ => (PresheafOfModules.toPresheaf _).map_injective rfl

/-- Induced modules correspond. -/
def inducedScalarsIso :
    PresheafOfModules.restrictScalars ψ.hom ⋙ induced α ≅
      induced (α ≫ ψ.hom) ⋙ PresheafOfModules.restrictScalars ψ.hom :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (constantsScalarsIso α ψ) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (scalarSemilinearIso α ψ).tensorIso ≪≫ (Functor.associator _ _ _).symm

lemma inducedScalarsIso_hom_inducedTmul (M : PresheafOfModules.{u} R') {U V : Opens Y} (h : U ≤ V)
    (r : R.obj (op U)) (m : M.obj (op V)) :
    ((inducedScalarsIso α ψ).hom.app M).app (op U)
        (inducedTmul α ((PresheafOfModules.restrictScalars ψ.hom).obj M) h r m) =
      inducedTmul (α ≫ ψ.hom) M h (ψ.hom.app (op U) r) m := by
  let T := scalarBimodule α
  have h₁ := T.tensorMapApp_tmul ((constantsScalarsIso α ψ).hom.app M) (U := U) ⟨V, h⟩ r m
  change (scalarSemilinearIso α ψ).tensorScalarsEquiv _ U
    (T.tensorMapApp ((constantsScalarsIso α ψ).hom.app M) U
      (T.tmul (M := (PresheafOfModules.restrictScalars α).obj
        ((PresheafOfModules.restrictScalars ψ.hom).obj M)) ⟨V, h⟩ r m)) = _
  rw [h₁]
  exact (scalarSemilinearIso α ψ).tensorScalarsEquiv_tmul _ U ⟨V, h⟩ r _

lemma inducedScalarsIso_hom_inducedAction (M : PresheafOfModules.{u} R') :
    (inducedScalarsIso α ψ).hom.app M ≫
        (PresheafOfModules.restrictScalars ψ.hom).map ((inducedAction (α ≫ ψ.hom)).app M) =
      (inducedAction α).app ((PresheafOfModules.restrictScalars ψ.hom).obj M) :=
  (PresheafOfModules.toPresheaf R).map_injective <| NatTrans.ext <| funext fun U =>
    AddCommGrpCat.hom_ext (inducedTmul_ext α fun V hV r m => by
      change inducedActionApp (α ≫ ψ.hom) M U.unop (((inducedScalarsIso α ψ).hom.app M).app U
          (inducedTmul α ((PresheafOfModules.restrictScalars ψ.hom).obj M) hV r m)) =
        inducedActionApp α ((PresheafOfModules.restrictScalars ψ.hom).obj M) U.unop
          (inducedTmul α ((PresheafOfModules.restrictScalars ψ.hom).obj M) hV r m)
      refine (congrArg (inducedActionApp (α ≫ ψ.hom) M U.unop)
        (inducedScalarsIso_hom_inducedTmul α ψ M hV r m)).trans ?_
      exact (inducedActionApp_tmul (α ≫ ψ.hom) M hV (ψ.hom.app U r) m).trans
        (inducedActionApp_tmul α ((PresheafOfModules.restrictScalars ψ.hom).obj M) hV r m).symm)

end Induced

section Derived

variable {k : Type u} [Field k] {S S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R R' : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T : RelativeBimodule f S.obj R.obj}
  {T' : RelativeBimodule f S'.obj R'.obj} {φ : S ≅ S'} {ψ : R ≅ R'}
  (e : SemilinearIso T T' (presheafIso φ) (presheafIso ψ)) (α : constRing Y k ⟶ R.obj)

/-- The sheafified tensor products correspond. -/
def SemilinearIso.sheafTensorIso :
    PresheafOfModules.restrictScalars (presheafIso ψ).hom ⋙ T.sheafTensor ≅
      T'.sheafTensor ⋙ SheafOfModules.restrictScalars φ.hom :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.tensorIso _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (sheafificationScalarsIso φ) ≪≫
    (Functor.associator _ _ _).symm

instance {P P' : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (θ : P ⟶ P') :
    (PresheafOfModules.restrictScalars.{u} θ).Additive where
  map_add := rfl

/-- The tensored resolutions correspond. -/
def SemilinearIso.tensorResolutionIso :
    tensorResolution (α ≫ (presheafIso ψ).hom) T' ⋙
        (SheafOfModules.restrictScalars φ.hom).mapHomologicalComplex _ ≅
      SheafOfModules.restrictScalars ψ.hom ⋙ tensorResolution α T :=
  let ξ := Abelian.LeftResolution.extendedExchangeIso (Λ := inducedResolution α)
    (Λ' := inducedResolution (α ≫ (presheafIso ψ).hom))
    (G := PresheafOfModules.restrictScalars (presheafIso ψ).hom)
    (inducedScalarsIso α (presheafIso ψ))
    (inducedScalarsIso_hom_inducedAction α (presheafIso ψ)) e.sheafTensorIso
  NatIso.ofComponents (fun M => (ξ.app M.val).symm) fun a => ξ.inv.naturality a.val

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} S')]

/-- The tensor complexes correspond. -/
def SemilinearIso.tensorComplexIso :
    tensorComplex (α ≫ (presheafIso ψ).hom) T' ⋙
        (SheafOfModules.restrictScalars φ.hom).mapHomologicalComplex _ ≅
      (SheafOfModules.restrictScalars ψ.hom).mapHomologicalComplex _ ⋙ tensorComplex α T :=
  (totalisationExchangeIso (SheafOfModules.restrictScalars φ.hom)
    (F := SheafOfModules.restrictScalars ψ.hom) (e.tensorResolutionIso α).symm).symm

/-- **The derived tensor products correspond.** -/
def SemilinearIso.derivedTensorIso :
    derivedTensor (α ≫ (presheafIso ψ).hom) T' ⋙
        (SheafOfModules.restrictScalars φ.hom).mapDerivedCategory ≅
      (SheafOfModules.restrictScalars ψ.hom).mapDerivedCategory ⋙ derivedTensor α T :=
  let F := SheafOfModules.restrictScalars.{u} ψ.hom
  let G := SheafOfModules.restrictScalars.{u} φ.hom
  let i : DerivedCategory.Q ⋙ derivedTensor (α ≫ (presheafIso ψ).hom) T' ⋙
        G.mapDerivedCategory ≅
      DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ derivedTensor α T :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedTensorFactors (α ≫ (presheafIso ψ).hom) T') _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (e.tensorComplexIso α) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (derivedTensorFactors α T).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors.symm _ ≪≫ Functor.associator _ _ _
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} R') (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ derivedTensor (α ≫ (presheafIso ψ).hom) T' ⋙ G.mapDerivedCategory)
      (derivedTensor (α ≫ (presheafIso ψ).hom) T' ⋙ G.mapDerivedCategory) := ⟨Iso.refl _⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} R') (ComplexShape.up ℤ))
      (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ derivedTensor α T)
      (F.mapDerivedCategory ⋙ derivedTensor α T) := ⟨Iso.refl _⟩
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R') (ComplexShape.up ℤ)) _ _ _ _ i

end Derived

end RelativeBimodule

end ClassicalLanglands

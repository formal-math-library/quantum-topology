import Canon.ClassicalLanglands.DModule.Resolution
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# Induced modules and direct images

For a continuous map `f : X ⟶ Y` and a map of presheaves of rings `R ⟶ f_* R'` compatible with
maps `k → R`, `k → R'` there is a natural map `R ⊗_k f_* M ⟶ f_* (R' ⊗_k M)` lying over `f_* M`.

## Main results

* `ClassicalLanglands.inducedExchange`, `ClassicalLanglands.inducedExchange_action`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands

section Tmul

variable {Y : TopCat.{u}} {k : Type u} [CommRing k] {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  (α : constRing Y k ⟶ R) (M : PresheafOfModules.{u} R) {U V : Opens Y} (h : U ≤ V)

lemma inducedTmul_add (r : R.obj (op U)) (m n : M.obj (op V)) :
    inducedTmul α M h r (m + n) = inducedTmul α M h r m + inducedTmul α M h r n :=
  (scalarBimodule α).tmul_add (M := (PresheafOfModules.restrictScalars α).obj M) ⟨V, h⟩ r m n

lemma add_inducedTmul (r r' : R.obj (op U)) (m : M.obj (op V)) :
    inducedTmul α M h (r + r') m = inducedTmul α M h r m + inducedTmul α M h r' m :=
  (scalarBimodule α).add_tmul (M := (PresheafOfModules.restrictScalars α).obj M) ⟨V, h⟩ r r' m

lemma smul_inducedTmul (s r : R.obj (op U)) (m : M.obj (op V)) :
    s • inducedTmul α M h r m = inducedTmul α M h (s * r) m :=
  (scalarBimodule α).smul_tmul (M := (PresheafOfModules.restrictScalars α).obj M) ⟨V, h⟩ s r m

lemma inducedTmul_scalar (r : R.obj (op U)) (c : k) (m : M.obj (op V)) :
    inducedTmul α M h (r * (α.app (op U)).hom c) m =
      inducedTmul α M h r ((α.app (op V)).hom c • m) :=
  (scalarBimodule α).act_tmul (M := (PresheafOfModules.restrictScalars α).obj M) ⟨V, h⟩ c r m

lemma inducedTmul_map {V' : Opens Y} (h' : U ≤ V') (j : V' ⟶ V) (r : R.obj (op U))
    (m : M.obj (op V)) : inducedTmul α M h' r (M.map j.op m) = inducedTmul α M h r m :=
  (scalarBimodule α).tmul_map (M := (PresheafOfModules.restrictScalars α).obj M) ⟨V, h⟩
    (V' := ⟨V', h'⟩) j r m

end Tmul

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ : R ⟶ (Opens.map f).op ⋙ R'} {α : constRing Y k ⟶ R} {α' : constRing X k ⟶ R'}
  (hφ : ∀ (U : Opens Y) (c : k),
    (φ.app (op U)).hom ((α.app (op U)).hom c) = (α'.app (op ((Opens.map f).obj U))).hom c)

include hφ

omit hφ in
lemma map_le_map {U V : Opens Y} (h : U ≤ V) :
    (Opens.map f).obj U ≤ (Opens.map f).obj V := fun _ hx => h hx

omit hφ in
/-- `(r, m) ↦ φ r ⊗ m`, biadditively. -/
def inducedExchangePairing (M : PresheafOfModules.{u} R') {U V : Opens Y} (h : U ≤ V) :
    R.obj (op U) →+ M.obj (op ((Opens.map f).obj V)) →+
      (scalarBimodule α').TensorObj ((PresheafOfModules.restrictScalars α').obj M)
        ((Opens.map f).obj U) :=
  AddMonoidHom.mk' (fun r => AddMonoidHom.mk'
      (fun m => inducedTmul α' M (map_le_map (f := f) h) ((φ.app (op U)).hom r) m)
      (inducedTmul_add α' M _ _))
    fun r r' => AddMonoidHom.ext fun m => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, map_add]
      exact add_inducedTmul α' M _ _ _ m

lemma inducedExchangePairing_scalar (M : PresheafOfModules.{u} R') {U V : Opens Y} (h : U ≤ V)
    (r : R.obj (op U)) (c : k) (m : M.obj (op ((Opens.map f).obj V))) :
    inducedExchangePairing (φ := φ) (α' := α') M h (r * (α.app (op U)).hom c) m =
      inducedExchangePairing (φ := φ) (α' := α') M h r
        ((φ.app (op V)).hom ((α.app (op V)).hom c) • m) := by
  simp only [inducedExchangePairing, AddMonoidHom.mk'_apply]
  rw [map_mul, hφ, hφ]
  exact inducedTmul_scalar α' M _ _ c m

/-- `r ⊗ m ↦ φ r ⊗ m` on one open. -/
def inducedExchangeApp (M : PresheafOfModules.{u} R') (U : Opens Y) :
    (scalarBimodule α).TensorObj ((PresheafOfModules.restrictScalars α).obj
        ((PresheafOfModules.pushforward φ).obj M)) U →ₛₗ[(φ.app (op U)).hom]
      (scalarBimodule α').TensorObj ((PresheafOfModules.restrictScalars α').obj M)
        ((Opens.map f).obj U) :=
  (scalarBimodule α).lift (φ.app (op U)).hom
    (fun V => inducedExchangePairing (φ := φ) (α' := α') M (U := U) (V := V.1) V.2)
    (fun V s t m => by
      change inducedTmul α' M _ ((φ.app (op U)).hom (s * (show R.obj (op U) from t)))
          (show M.obj (op ((Opens.map f).obj V.1)) from m) =
        (φ.app (op U)).hom s • inducedTmul α' M _ ((φ.app (op U)).hom t)
          (show M.obj (op ((Opens.map f).obj V.1)) from m)
      rw [map_mul]
      exact (smul_inducedTmul α' M _ _ _ _).symm)
    (fun V c t m => inducedExchangePairing_scalar hφ M (U := U) (V := V.1) V.2 t c m)
    (fun V V' j t m => (inducedTmul_map α' M (map_le_map (f := f) V.2) (map_le_map (f := f) V'.2)
      ((Opens.map f).map j) ((φ.app (op U)).hom t) m).symm)

lemma inducedExchangeApp_tmul (M : PresheafOfModules.{u} R') {U V : Opens Y} (h : U ≤ V)
    (r : R.obj (op U)) (m : ((PresheafOfModules.pushforward φ).obj M).obj (op V)) :
    inducedExchangeApp hφ M U (inducedTmul α _ h r m) =
      inducedTmul α' M (fun _ hx => h hx) ((φ.app (op U)).hom r)
        (show M.obj (op ((Opens.map f).obj V)) from m) := by
  unfold inducedExchangeApp inducedTmul
  exact RelativeBimodule.lift_tmul (scalarBimodule α) _ _ _ _ _ _ _ _

/-- The map `R ⊗_k f_* M ⟶ f_* (R' ⊗_k M)` at one presheaf of modules. -/
def inducedExchangeObj (M : PresheafOfModules.{u} R') :
    (induced α).obj ((PresheafOfModules.pushforward φ).obj M) ⟶
      (PresheafOfModules.pushforward φ).obj ((induced α').obj M) :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (inducedExchangeApp hφ M U.unop).toAddMonoidHom
      naturality := fun U U' i => AddCommGrpCat.hom_ext (inducedTmul_ext α fun V hV r m => by
        change inducedExchangeApp hφ M U'.unop
            ((scalarBimodule α).restrict i.unop (inducedTmul α _ hV r m)) =
          (scalarBimodule α').restrict ((Opens.map f).map i.unop)
            (inducedExchangeApp hφ M U.unop (inducedTmul α _ hV r m))
        rw [restrict_inducedTmul, inducedExchangeApp_tmul, inducedExchangeApp_tmul]
        refine Eq.trans ?_
          (restrict_inducedTmul α' M ((Opens.map f).map i.unop) _ _ _).symm
        exact congrArg (fun r => inducedTmul α' M _ r _)
          (DFunLike.congr_fun (congrArg RingCat.Hom.hom (φ.naturality i)) r)) }
    fun U s x => (inducedExchangeApp hφ M U.unop).map_smulₛₗ s x

/-- The map `R ⊗_k f_* M ⟶ f_* (R' ⊗_k M)`, natural in `M`. -/
def inducedExchange :
    PresheafOfModules.pushforward φ ⋙ induced α ⟶
      induced α' ⋙ PresheafOfModules.pushforward φ where
  app M := inducedExchangeObj hφ M
  naturality M N a := (PresheafOfModules.toPresheaf R).map_injective <| NatTrans.ext <|
    funext fun U => AddCommGrpCat.hom_ext (inducedTmul_ext α fun V hV r m => by
      change inducedExchangeApp hφ N U.unop ((scalarBimodule α).tensorMapApp
          ((PresheafOfModules.restrictScalars α).map ((PresheafOfModules.pushforward φ).map a)) _
          (inducedTmul α _ hV r m)) =
        (scalarBimodule α').tensorMapApp ((PresheafOfModules.restrictScalars α').map a) _
          (inducedExchangeApp hφ M U.unop (inducedTmul α _ hV r m))
      rw [map_inducedTmul, inducedExchangeApp_tmul, inducedExchangeApp_tmul]
      exact (map_inducedTmul α' a _ _ _).symm)

/-- The exchange of induced modules lies over the direct image. -/
theorem inducedExchange_action (M : PresheafOfModules.{u} R') :
    (inducedExchange hφ).app M ≫
        (PresheafOfModules.pushforward φ).map ((inducedAction α').app M) =
      (inducedAction α).app ((PresheafOfModules.pushforward φ).obj M) :=
  (PresheafOfModules.toPresheaf R).map_injective <| NatTrans.ext <|
    funext fun U => AddCommGrpCat.hom_ext (inducedTmul_ext α fun V hV r m => by
      change inducedActionApp α' M _ (inducedExchangeApp hφ M U.unop (inducedTmul α _ hV r m)) =
        inducedActionApp α _ _ (inducedTmul α _ hV r m)
      rw [inducedExchangeApp_tmul]
      exact ((inducedActionApp_tmul α' M _ _ _).trans rfl).trans
        (inducedActionApp_tmul α _ hV r m).symm)

end ClassicalLanglands

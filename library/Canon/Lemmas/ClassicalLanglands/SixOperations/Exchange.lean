import Canon.ClassicalLanglands.DModule.RelativeTensor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# Tensor products with relative bimodules and direct images

Let `f' : X' ⟶ Y'` and `f : X ⟶ Y` lie over each other along `g' : X' ⟶ X` and `g : Y' ⟶ Y`. A
bimodule `T` along `g` maps to a bimodule `T'` along `g'` over this square by maps
`T(U) → T'(f'⁻¹U)` compatible with both actions. Such a map gives the exchange map
`T ⊗ f_* M ⟶ f'_* (T' ⊗ M)`, natural in `M`: the projection map when `g` and `g'` are identities,
the base change map in general.

## Main results

* `ClassicalLanglands.RelativeBimodule.exchange`: the exchange map, as a natural transformation.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  {S : (Opens Y')ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {S' : (Opens X')ᵒᵖ ⥤ RingCat.{u}} {R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  (φ : R ⟶ (Opens.map f).op ⋙ R') (ψ : S ⟶ (Opens.map f').op ⋙ S')

/-- The preimage in `X` of an open of `Y` whose preimage contains `U`, as a neighbourhood of the
preimage of `U` in `X'`. -/
abbrev nhdsPreimage (w : f' ≫ g = g' ≫ f) {U : Opens Y'} (V : Nhds g U) :
    Nhds g' ((Opens.map f').obj U) :=
  ⟨(Opens.map f).obj V.1, fun x hx => by
    have h : g (f' x) = f (g' x) := congr($w x)
    exact show f (g' x) ∈ V.1 from h ▸ V.2 hx⟩

/-- The map of rings `S(U) → S'(f'⁻¹U)`. -/
abbrev scalarApp (U : Opens Y') : S.obj (op U) →+* S'.obj (op ((Opens.map f').obj U)) :=
  (ψ.app (op U)).hom

/-- A map of bimodules `T ⟶ T'` over a commutative square of spaces and maps of presheaves of
rings: additive maps `T(U) → T'(f'⁻¹U)` that commute with restriction and are linear over both
actions. -/
structure SquareHom (w : f' ≫ g = g' ≫ f) (T : RelativeBimodule g S R)
    (T' : RelativeBimodule g' S' R') where
  /-- The map on sections over `U`. -/
  app (U : Opens Y') : T.carrier.obj (op U) →+ T'.carrier.obj (op ((Opens.map f').obj U))
  /-- The map commutes with restriction. -/
  app_res {U U' : Opens Y'} (i : U' ⟶ U) (t : T.carrier.obj (op U)) :
    app U' (T.res i t) = T'.res ((Opens.map f').map i) (app U t)
  /-- The map is linear over the left actions. -/
  app_smul {U : Opens Y'} (s : S.obj (op U)) (t : T.carrier.obj (op U)) :
    app U (s • t) = scalarApp ψ U s • app U t
  /-- The map is linear over the right actions. -/
  app_act {U : Opens Y'} (V : Nhds g U) (r : R.obj (op V.1)) (t : T.carrier.obj (op U)) :
    app U (T.act V.2 (MulOpposite.op r) t) =
      T'.act (nhdsPreimage w V).2 (MulOpposite.op ((φ.app (op V.1)).hom r)) (app U t)

variable {φ ψ} {w : f' ≫ g = g' ≫ f} {T : RelativeBimodule g S R}
  {T' : RelativeBimodule g' S' R'} (θ : SquareHom φ ψ w T T') (M : PresheafOfModules.{u} R')

/-- The exchange map on one open: `t ⊗ m ↦ θ t ⊗ m`. -/
def exchangeApp (U : Opens Y') :
    T.TensorObj ((PresheafOfModules.pushforward φ).obj M) U →ₛₗ[scalarApp ψ U]
      T'.TensorObj M ((Opens.map f').obj U) :=
  T.lift (scalarApp ψ U)
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m : M.obj (op ((Opens.map f).obj V.1)) =>
          T'.tmul (nhdsPreimage w V) (θ.app U t) m)
        fun m n => T'.tmul_add (nhdsPreimage w V) _ m n)
      fun t t' => by
        ext m
        simp only [AddMonoidHom.add_apply, map_add]
        exact T'.add_tmul (nhdsPreimage w V) _ _ m)
    (fun V s t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [θ.app_smul]
      exact (T'.smul_tmul (nhdsPreimage w V) _ _ m).symm)
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [θ.app_act]
      exact T'.act_tmul (nhdsPreimage w V) _ _ m)
    (fun V V' j t m => (T'.tmul_map (nhdsPreimage w V) (V' := nhdsPreimage w V')
      ((Opens.map f).map j) (θ.app U t) m).symm)

@[simp]
lemma exchangeApp_tmul {U : Opens Y'} (V : Nhds g U) (t : T.carrier.obj (op U))
    (m : ((PresheafOfModules.pushforward φ).obj M).obj (op V.1)) :
    exchangeApp θ M U (T.tmul V t m) =
      T'.tmul (nhdsPreimage w V) (θ.app U t)
        (show M.obj (op ((Opens.map f).obj V.1)) from m) := by
  unfold exchangeApp
  exact RelativeBimodule.lift_tmul T _ _ _ _ _ V t m

/-- The exchange map `T ⊗ f_* M ⟶ f'_* (T' ⊗ M)` at one presheaf of modules. -/
def exchangeObj :
    T.tensorObj ((PresheafOfModules.pushforward φ).obj M) ⟶
      (PresheafOfModules.pushforward ψ).obj (T'.tensorObj M) :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (exchangeApp θ M U.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
        change exchangeApp θ M _ (T.restrict i.unop (T.tmul V t m)) =
          T'.restrict ((Opens.map f').map i.unop) (exchangeApp θ M _ (T.tmul V t m))
        rw [restrict_tmul, exchangeApp_tmul, exchangeApp_tmul, restrict_tmul, θ.app_res]) }
    fun U s x => (exchangeApp θ M U.unop).map_smulₛₗ s x

/-- The exchange map `T ⊗ f_* M ⟶ f'_* (T' ⊗ M)`, natural in `M`. -/
def exchange :
    PresheafOfModules.pushforward φ ⋙ T.tensor ⟶
      T'.tensor ⋙ PresheafOfModules.pushforward ψ where
  app M := exchangeObj θ M
  naturality M N a := (PresheafOfModules.toPresheaf S).map_injective <| NatTrans.ext <|
    funext fun U => AddCommGrpCat.hom_ext (T.tensor_ext fun V t m => by
      change exchangeApp θ N _ (T.tensorMapApp ((PresheafOfModules.pushforward φ).map a) _
          (T.tmul V t m)) =
        T'.tensorMapApp a _ (exchangeApp θ M _ (T.tmul V t m))
      rw [tensorMapApp_tmul, exchangeApp_tmul, exchangeApp_tmul, tensorMapApp_tmul]
      rfl)

end ClassicalLanglands.RelativeBimodule

import Canon.ClassicalLanglands.DModule.Resolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.Exchange
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# The exchange map on sheaves

A map of bimodules over a square of spaces gives, after sheafification, a natural map
`(T ⊗ f_* M)^sh ⟶ f'_* ((T' ⊗ M)^sh)`. It is the adjunct of the exchange map followed by the
direct image of the unit of sheafification.

## Main results

* `ClassicalLanglands.RelativeBimodule.sheafExchange`: the exchange map on sheaves.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y X' Y' : TopCat.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  {S : Sheaf (Opens.grothendieckTopology Y') RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X') RingCat.{u}}
  {R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ : R ⟶ (Opens.map f).op ⋙ R'}
  {ψ : S ⟶ ((Opens.map f').sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y') (Opens.grothendieckTopology X')).obj S'}
  {w : f' ≫ g = g' ≫ f} {T : RelativeBimodule g S.obj R} {T' : RelativeBimodule g' S'.obj R'}
  (θ : SquareHom φ ψ.hom w T T')

/-- The unit of sheafification at `T' ⊗ M`, pushed forward. -/
def pushforwardUnit (M : PresheafOfModules.{u} R') :
    (PresheafOfModules.pushforward ψ.hom).obj (T'.tensor.obj M) ⟶
      ((SheafOfModules.pushforward ψ).obj
        ((PresheafOfModules.sheafification (𝟙 S'.obj)).obj (T'.tensor.obj M))).val :=
  (PresheafOfModules.pushforward ψ.hom).map
    ((PresheafOfModules.sheafificationAdjunction (𝟙 S'.obj)).unit.app (T'.tensor.obj M))

/-- The exchange map on sheaves at one presheaf of modules. -/
def sheafExchangeApp (M : PresheafOfModules.{u} R') :
    (PresheafOfModules.sheafification (𝟙 S.obj)).obj
        (T.tensor.obj ((PresheafOfModules.pushforward φ).obj M)) ⟶
      (SheafOfModules.pushforward ψ).obj
        ((PresheafOfModules.sheafification (𝟙 S'.obj)).obj (T'.tensor.obj M)) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).homEquiv _ _).symm
    ((exchange θ).app M ≫ pushforwardUnit (T' := T') M)

/-- The exchange map `(T ⊗ f_* M)^sh ⟶ f'_* (T' ⊗ M)^sh`, natural in `M`. -/
def sheafExchange :
    PresheafOfModules.pushforward φ ⋙ T.tensor ⋙ PresheafOfModules.sheafification (𝟙 S.obj) ⟶
      T'.tensor ⋙ PresheafOfModules.sheafification (𝟙 S'.obj) ⋙ SheafOfModules.pushforward ψ where
  app M := sheafExchangeApp θ M
  naturality M N a := by
    dsimp only [sheafExchangeApp, Functor.comp_map]
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)
    refine (adj.homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg (adj.homEquiv _ _).symm ?_).trans (adj.homEquiv_naturality_right_symm _ _))
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((exchange θ).naturality a))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg ((exchange θ).app M ≫ ·) ?_
    exact ((PresheafOfModules.pushforward ψ.hom).map_comp _ _).symm.trans
      ((congrArg (PresheafOfModules.pushforward ψ.hom).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 S'.obj)).unit.naturality
          (T'.tensor.map a))).trans ((PresheafOfModules.pushforward ψ.hom).map_comp _ _))

end ClassicalLanglands.RelativeBimodule

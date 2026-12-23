/-
The open theory of an extended Calabi–Yau category.
-/
import Canon.ChainFactorization.OpenCategory
import Canon.ChainFactorization.FieldTheory
import Canon.Lemmas.ChainFactorization.OpenPresentation.GeneratorValues
import Canon.Lemmas.ChainFactorization.OpenPresentation.ValueMap

/-!
# The open theory of an extended category

An extended category gives a module over `O^d_Λ`: at an object the complex at its intervals, a
chain of cells acts by its value, and the pairing is the comparison map at a union.

## Main definitions

* `ChainFactorization.calabiYauModule`, `ChainFactorization.calabiYauModuleMap`: the module and
  its functoriality.

## Main results

* `ChainFactorization.isHSplit_calabiYauModule`: the module is an open theory.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open scoped TensorProduct
open CellList (boundaryChain glueChain)

variable {K : Type u} [Field K] [CharZero K] {L : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{u, u, u} K L dim) {α β γ : OpenClosedBoundary L}
  (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (hγ : γ.numClosed = 0)

/-- The value commutes with the differentials. -/
theorem d_valueChains {p : ℤ} {c : SurfaceChains K dim α β}
    (hc : c ∈ chainsOfDegree K dim α β p) (x : Φ.obj (openIntervals α)) :
    Φ.d _ (valueChains Φ hα hβ c x) =
      valueChains Φ hα hβ (boundaryChain K dim α β c) x +
        p.negOnePow • valueChains Φ hα hβ c (Φ.d _ x) := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (Φ.d _ ∘ₗ (valueChains Φ hα hβ).flip x -
      ((valueChains Φ hα hβ).flip x ∘ₗ boundaryChain K dim α β +
        ((p.negOnePow : ℤ) : K) • (valueChains Φ hα hβ).flip (Φ.d _ x)))
    ⊥ (fun l hl el => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hc))
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [valueChains_chainClass Φ hα hβ hl, boundaryChain_chainClass hl,
    d_value_eq_valueChains Φ hα hβ hl x, el, Units.smul_def, Int.cast_smul_eq_zsmul]

include hβ in
/-- The value of a composite of chains is the composite of the values. -/
theorem valueChains_glueChain (c : SurfaceChains K dim α β) (c' : SurfaceChains K dim β γ)
    (x : Φ.obj (openIntervals α)) :
    valueChains Φ hα hγ (glueChain K dim α β γ c c') x =
      valueChains Φ hβ hγ c' (valueChains Φ hα hβ c x) := by
  refine LinearMap.congr_fun
    (f := (valueChains Φ hα hγ).flip x ∘ₗ glueChain K dim α β γ c)
    (g := (valueChains Φ hβ hγ).flip (valueChains Φ hα hβ c x))
    (surfaceChains_ext fun r hr => ?_) c'
  refine LinearMap.congr_fun
    (f := (valueChains Φ hα hγ).flip x ∘ₗ (glueChain K dim α β γ).flip (chainClass K dim r))
    (g := valueChains Φ hβ hγ (chainClass K dim r) ∘ₗ (valueChains Φ hα hβ).flip x)
    (surfaceChains_ext fun l hl => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [glueChain_chainClass hl hr, valueChains_glueSum Φ hα hβ hγ hl hr,
    valueChains_chainClass Φ hα hβ hl, valueChains_chainClass Φ hβ hγ hr]
  rfl

/-- The module over `O^d_Λ` of an extended category. -/
@[reducible]
def calabiYauModule : LeftModule.{u, u, u, u} K (Open K dim L) where
  obj X := Φ.obj (openIntervals X.obj.boundary)
  deg X := Φ.deg (openIntervals X.obj.boundary)
  decomposition X := Φ.decomposition (openIntervals X.obj.boundary)
  d X := Φ.d (openIntervals X.obj.boundary)
  d_mem h := Φ.d_mem h
  d_d := Φ.d_d
  act {X Y} := valueChains Φ X.property Y.property ∘ₗ (fullHom _ X Y).toLinearMap
  act_mem {X Y _ _ _ _} hφ hx := valueChains_mem Φ X.property Y.property hφ hx
  d_act {X Y _ _} x hφ := d_valueChains Φ X.property Y.property hφ x
  act_id {X} x :=
    (valueChains_relabelling Φ X.property X.property (BoundaryIso.refl X.obj.boundary) x).trans
      (by rw [BoundaryIso.intervalPerm_refl, Φ.perm_refl])
  act_comp {X Y Z} φ ψ x :=
    valueChains_glueChain Φ X.property Y.property Z.property φ.hom ψ.hom x
  μ X Y := unionMap Φ X.obj.boundary Y.obj.boundary
  μ_mem hx hy := unionMap_mem Φ hx hy
  d_μ y hx := d_unionMap Φ y hx
  μ_act {X Y X' Y' _ _} φ {ψ} {x} y hx hψ :=
    unionMap_valueChains Φ X.property Y.property X'.property Y'.property
      (tensorObj X X').property (tensorObj Y Y').property φ.hom hψ hx y
  μ_assoc {X Y Z} x y z :=
    (valueChains_relabelling Φ (tensorObj (tensorObj X Y) Z).property
      (tensorObj X (tensorObj Y Z)).property _ _).trans (unionMap_assoc Φ x y z)
  μ_braiding {X Y _ _ _ _} hx hy :=
    (valueChains_relabelling Φ (tensorObj X Y).property (tensorObj Y X).property _ _).trans
      (unionMap_swap Φ hx hy)

/-- The module of an extended category is h-split. -/
theorem isHSplit_calabiYauModule : IsHSplit (calabiYauModule Φ) :=
  fun _ _ => isHomologyIso_unionMap Φ

variable {Φ} {Ψ : UnitalExtendedCalabiYau.{u, u, u} K L dim}

/-- The map of modules of a morphism of extended categories. -/
def calabiYauModuleMap (f : Φ ⟶ Ψ) : calabiYauModule Φ ⟶ calabiYauModule Ψ where
  app X := f.app (openIntervals X.obj.boundary)
  app_mem h := f.app_mem h
  d_app x := f.d_app x
  app_act {X Y} φ x := app_valueChains f X.property Y.property φ.hom x
  app_μ x y :=
    (f.app_perm _ _).trans (congrArg _ (f.app_comparison x y))

end ChainFactorization

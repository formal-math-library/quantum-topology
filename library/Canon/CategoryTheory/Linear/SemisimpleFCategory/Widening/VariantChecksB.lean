import Canon.CategoryTheory.Basic
import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Conj
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.LinearAlgebra.Complex.Module

universe w v u u₁

namespace CategoryTheory

open Limits TensorProduct

/-- The semisimple category attached to a `Γ`-set `N`, where `Γ = Aut(L/K)` (for `L` a separable
closure of `K`, `Γ = Gal(K^sep/K)`). An object is a finite-dimensional `K`-vector space `V`
together with a `Γ`-stable `N`-grading `L ⊗_K V = ⊕ₙ Vₙ` by `L`-subspaces, meaning
`(σ ⊗ 1)(Vₙ) = V_{σn}`. Morphisms are `K`-linear maps `f` with `(1 ⊗ f)(Vₙ) ⊆ Wₙ`.

Simple objects correspond to `Γ`-orbits in `N` (when stabilisers are open). For `N = X*(T)` this
is `Rep_K(T)`. Only the `Γ`-set structure of `N` is used.

The structure records the underlying finite-dimensional `K`-vector space and the grading of
`L ⊗_K V`. -/
structure GaloisGradedSpaceOld (K : Type u) (L : Type u₁) [Field K] [Field L] [Algebra K L]
    (N : Type*) [MulAction (L ≃ₐ[K] L) N] where
  /-- The underlying `K`-vector space. -/
  V : Type w
  [addCommGroup : AddCommGroup V]
  [module : Module K V]
  [finiteDimensional : FiniteDimensional K V]
  /-- The graded pieces of `L ⊗_K V`. -/
  grading : N → Submodule L (L ⊗[K] V)
  iSupIndep_grading : iSupIndep grading
  iSup_grading : ⨆ n, grading n = ⊤
  /-- `Γ` permutes the graded pieces as it permutes `N`. -/
  map_grading (σ : L ≃ₐ[K] L) (n : N) :
    ((grading n).restrictScalars K).map (σ.toLinearMap.rTensor V) =
      (grading (σ • n)).restrictScalars K

namespace GaloisGradedSpaceOld

attribute [instance] addCommGroup module finiteDimensional

variable {K : Type u} {L : Type u₁} [Field K] [Field L] [Algebra K L] {N : Type*}
  [MulAction (L ≃ₐ[K] L) N]

/-- Not the library's main version. The morphisms `A ⟶ B` of `GaloisGradedSpaceOld K L N`: the
`K`-linear maps `f : A.V → B.V` with `(1 ⊗ f)(Aₙ) ⊆ Bₙ` for every `n`. -/
def gradedHoms (A B : GaloisGradedSpaceOld.{w} K L N) : Submodule K (A.V →ₗ[K] B.V) where
  carrier := {f | ∀ n, ∀ x ∈ A.grading n, f.lTensor L x ∈ B.grading n}
  add_mem' {f g} hf hg n x hx := by
    rw [LinearMap.lTensor_add, LinearMap.add_apply]; exact add_mem (hf n x hx) (hg n x hx)
  zero_mem' n x _ := by rw [LinearMap.lTensor_zero, LinearMap.zero_apply]; exact zero_mem _
  smul_mem' c f hf n x hx := by
    rw [LinearMap.lTensor_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem _ c (hf n x hx)

/-- Not the library's main version. `GaloisGradedSpaceOld K L N` is a category under composition of
linear maps. -/
instance category : Category.{w} (GaloisGradedSpaceOld.{w} K L N) where
  Hom A B := gradedHoms A B
  id A := ⟨LinearMap.id, fun n x hx => by rwa [LinearMap.lTensor_id, LinearMap.id_apply]⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun n x hx => by
    rw [LinearMap.lTensor_comp_apply]; exact g.2 n _ (f.2 n x hx)⟩

/-- Not the library's main version. `GaloisGradedSpaceOld K L N` is preadditive. -/
instance preadditive : Preadditive (GaloisGradedSpaceOld.{w} K L N) where
  homGroup A B := inferInstanceAs (AddCommGroup (gradedHoms A B))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

end GaloisGradedSpaceOld

namespace VariantChecks

/-- As it stood:
The trivial action of `Aut(ℚ/ℚ)` on `Bool`. -/
@[instance_reducible]
def boolTrivialAction : MulAction (ℚ ≃ₐ[ℚ] ℚ) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] boolTrivialAction

/-- As it stood:
The line `ℚ` with `ℚ ⊗ ℚ` concentrated in degree `a`. -/
noncomputable abbrev line (a : Bool) : GaloisGradedSpaceOld.{0} ℚ ℚ Bool where
  V := ℚ
  grading n := if n = a then ⊤ else ⊥
  iSupIndep_grading := by
    rw [iSupIndep_def]
    intro i
    by_cases h : i = a
    · subst h
      rw [iSup₂_eq_bot.mpr fun j hj => if_neg hj]
      exact disjoint_bot_right
    · rw [if_neg h]
      exact disjoint_bot_left
  iSup_grading := eq_top_iff.mpr (le_iSup_of_le a (by rw [if_pos rfl]))
  map_grading σ n := by
    change _ = Submodule.restrictScalars ℚ (if n = a then ⊤ else ⊥)
    split_ifs
    · rw [Submodule.restrictScalars_top, Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.rTensor_surjective _ σ.surjective
    · rw [Submodule.restrictScalars_bot, Submodule.map_bot]

/-- Not the library's main version. Lines concentrated in different degrees have only the zero morphism:
morphisms preserve the grading. -/
theorem line_hom_eq_zero_old (f : line false ⟶ line true) : f = 0 := by
  have hx : f.1.lTensor ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ ⊗[ℚ] ℚ)) :=
    f.2 false _ Submodule.mem_top
  rw [Submodule.mem_bot, LinearMap.lTensor_tmul] at hx
  have h1 : f.1 1 = 0 := by simpa using congrArg (TensorProduct.lid ℚ ℚ) hx
  exact Subtype.ext (LinearMap.ext_ring h1)

/-- Not the library's main version. Every `ℚ`-linear map between lines in the same degree is a morphism:
the morphism condition is exactly preservation of the grading. -/
theorem gradedHoms_line_self_old (a : Bool) :
    GaloisGradedSpaceOld.gradedHoms (line a) (line a) = ⊤ := by
  refine eq_top_iff.mpr fun f _ n x hx => ?_
  simp only [line] at hx ⊢
  split_ifs at hx ⊢
  · exact Submodule.mem_top
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- As it stood:
The trivial action of `Γ = Aut(ℂ/ℝ)` on `ℤ`, the character group of the split
torus `𝔾_m` over `ℝ`. -/
@[instance_reducible]
def intTrivialActionComplex : MulAction (ℂ ≃ₐ[ℝ] ℂ) ℤ where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] intTrivialActionComplex

/-- Not the library's main version. The weight-one character of `𝔾_m` over `ℝ` as an object of the
Galois-graded category for `K = ℝ`, `L = ℂ` (a separable closure, `Γ = Aut(ℂ/ℝ)` of order
two), `N = ℤ`: the line `V = ℝ` with `ℂ ⊗_ℝ V` concentrated in degree `1`. -/
noncomputable def galoisGradedSpace_gmWeightOne_old : GaloisGradedSpaceOld.{0} ℝ ℂ ℤ where
  V := ℝ
  grading n := if n = 1 then ⊤ else ⊥
  iSupIndep_grading := by
    rw [iSupIndep_def]
    intro i
    by_cases h : i = 1
    · subst h
      rw [iSup₂_eq_bot.mpr fun j hj => if_neg hj]
      exact disjoint_bot_right
    · rw [if_neg h]
      exact disjoint_bot_left
  iSup_grading := eq_top_iff.mpr (le_iSup_of_le 1 (by rw [if_pos rfl]))
  map_grading σ n := by
    change _ = Submodule.restrictScalars ℝ (if n = 1 then ⊤ else ⊥)
    split_ifs
    · rw [Submodule.restrictScalars_top, Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.rTensor_surjective _ σ.surjective
    · rw [Submodule.restrictScalars_bot, Submodule.map_bot]

/-- Not the library's main version. The witness `galoisGradedSpace_gmWeightOne_old` is concentrated in
degree `1`: its degree-one piece is all of `ℂ ⊗_ℝ ℝ`. -/
theorem galoisGradedSpace_gmWeightOne_grading_one_old :
    galoisGradedSpace_gmWeightOne_old.grading 1 = ⊤ :=
  show (if (1 : ℤ) = 1 then ⊤ else ⊥) = ⊤ from if_pos rfl

end VariantChecks

end CategoryTheory

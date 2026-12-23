import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RingTheory.TensorProduct.Basic

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct
noncomputable section
universe u v
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

def standardCircles (n : ℕ) : Set ℝ² :=
  ⋃ k ∈ Finset.Icc 1 n, Metric.sphere (EuclideanSpace.single 0 (3 * k : ℝ)) 1

def ClosedOrientedManifold.IsStandardCircles (Y : ClosedOrientedManifold.{u} 1) (n : ℕ)
    (e : Y → ℝ²) : Prop :=
  IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ²) ∞ e ∧ range e = standardCircles n ∧
    ∀ y (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) y)),
      b.orientation = Y.orientation.toFun y ↔
        let w : ℝ² := mfderiv (𝓡 1) 𝓘(ℝ, ℝ²) e y (b 0)
        0 < (e y 0 - 3 * round (e y 0 / 3)) * w 1 - e y 1 * w 0

structure StandardCircles where
  obj : ℕ → ClosedOrientedManifold.{u} 1
  embed : ∀ n, obj n → ℝ²
  isStandardCircles : ∀ n, (obj n).IsStandardCircles n (embed n)

structure ClosedOrientedManifold.Cobordism.TwoMorphism {n : ℕ}
    {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W W' : Cobordism Y₀ Y₁) where
  toDiffeomorph : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) W.W W'.W ∞
  isPreservedBy : W.orientation.IsPreservedBy W'.orientation toDiffeomorph
  comp_inclIn : toDiffeomorph ∘ W.inclIn = W'.inclIn
  comp_inclOut : toDiffeomorph ∘ W.inclOut = W'.inclOut

def TwoCobord (_C : OrientedBordismCategory.{u} 1) (_c : StandardCircles.{u}) : Type := ℕ

instance TwoCobord.category (C : OrientedBordismCategory.{u} 1) (c : StandardCircles.{u}) :
    Category (TwoCobord C c) where
  Hom m n := CobordismClass (c.obj m) (c.obj n)
  id _ := C.id _
  comp := C.comp
  id_comp := C.id_comp
  comp_id := C.comp_id
  assoc := C.assoc

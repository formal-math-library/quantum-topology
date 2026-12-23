import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.AlgebraicTopology.TQFT.TwoDim.FrobeniusMonoidal
import Canon.RingTheory.Frobenius.Basic
import Canon.AlgebraicTopology.TQFT.TwoDim.Classification.Circles
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.AlgebraicTopology.TQFT.TwoDim.TQFTCategory

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct
noncomputable section
universe u v
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

structure TwoCobord.MonoidalStructure (C : OrientedBordismCategory.{u} 1)
    (c : StandardCircles.{u}) (S : DisjointUnionMonoidal C) where
  [monoidal : MonoidalCategory (TwoCobord C c)]
  tensorObj_eq : ∀ m n : ℕ, tensorObj (C := TwoCobord C c) m n = (m + n : ℕ)
  tensorUnit_eq : 𝟙_ (TwoCobord C c) = (0 : ℕ)
  incl : TwoCobord C c ⥤ S.Cob
  incl_obj : ∀ n : TwoCobord C c, incl.obj n = c.obj n
  incl_map : ∀ {m n : TwoCobord C c} (f : m ⟶ n), HEq (incl.map f) f
  [inclMonoidal : incl.Monoidal]
  μ_eq : ∀ m n : ℕ,
    ∃ (V : Cobordism (c.obj m ⊗ c.obj n : S.Cob) (c.obj (tensorObj (C := TwoCobord C c) m n)))
      (φ : _ → _), V.IsMappingCylinderFun φ ∧
      (∀ x, c.embed (tensorObj (C := TwoCobord C c) m n) (φ (S.inl _ _ x)) = c.embed m x) ∧
      (∀ y, c.embed (tensorObj (C := TwoCobord C c) m n) (φ (S.inr _ _ y)) =
        c.embed n y + EuclideanSpace.single 0 (3 * m : ℝ)) ∧
      HEq (μ incl m n) V.toClass

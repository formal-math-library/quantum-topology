import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.Lemmas.ComplementaryLemmas.MoravaCoefficients
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Objects of finite homology in degree zero and none in odd degrees

## Main definitions

* `ComplementaryLemmas.IsPerfectFor`: objects of finite homology in degree zero and none in odd degrees.
-/

noncomputable section

universe u v

open ComplementaryLemmas ComplementaryLemmas.MoravaCoefficients CategoryTheory ExtendedSupercohomology Limits
  MonoidalCategory Pretriangulated

/-- An object is perfect for a homology theory with values in modules if its homology in degree
zero is finitely generated and its homology in odd degrees vanishes. -/
def ComplementaryLemmas.IsPerfectFor {𝒮 : Type*} [Category* 𝒮] {R : Type*} [Ring R]
    (h : ℤ → 𝒮 ⥤ ModuleCat.{v} R) : ObjectProperty 𝒮 := fun X ↦
  Module.Finite R ((h 0).obj X) ∧ ∀ k, Odd k → Subsingleton ((h k).obj X)

/-
One torus for each component detects invertibility of once-extended field theories: statement.
-/
import Canon.Bordism.Higher.TangentialType
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.PicardFactor
import Canon.FurtherTheorems.ToriDetect

/-!
# One torus for each component detects invertibility

* `FurtherTheorems.ToriDetect.isInvertibleTheory_and_factorsThroughPicard`: in dimension at least 3 a
  once-extended field theory is invertible if for each component of `X` its value at one framed torus
  is invertible.
-/

open HigherBord HigherCat CategoryTheory

namespace FurtherTheorems.ToriDetect

/-- **One torus for each component detects invertibility** (Schommer-Pries).  Let
`d = 1 + (k + 1) ≥ 3`, let `ξ` be any type of tangential structure of rank `d`, and let `Z` be a
once-extended field theory: a symmetric monoidal functor from the bordisms of dimension `d` with
`ξ`-structures, cut along two directions, to a symmetric monoidal higher category `C` of category
number two.  Suppose that for each component `[x]` of the space of `ξ` the value of `Z` at the torus
`(T^(d-1), x_*(θ₊₁ × θ_Lie))` is invertible.  Then `Z` is invertible: it factors, up to equivalence,
through the maximal Picard subgroupoid of `C`.

Catalogue: qt-thm-w-part-tori-detect-invertibility-1
See more: schommer-pries-tori-detect-invertibility p.3
Convention: C is a symmetric monoidal complete 2-fold Segal space, as in the source's strongest form, a symmetric monoidal bicategory being the case of discrete 2-morphism spaces; the uncompleted bordisms have the same functors to C as their completion. -/
theorem isInvertibleTheory_and_factorsThroughPicard {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + (k + 1)))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + (k + 1)))) ξ.bundle.E
      (1 + (k + 1)) (1 + 1)) C).Obj)
    (hZ : HasInvertibleFramedTorusValues Z) :
    symmMonoidalFun.IsInvertibleTheory Z ∧ symmMonoidalFun.FactorsThroughPicard Z :=
  sorry

end FurtherTheorems.ToriDetect

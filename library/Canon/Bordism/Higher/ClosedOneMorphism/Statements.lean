/-
Tori detect invertibility of once-extended field theories: statements.
-/
import Canon.Bordism.Higher.Spherophilic
import Canon.Bordism.Higher.TangentialType
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.PicardFactor
import Canon.StandardForms.AnySize.TorusValues

/-!
# Tori and invertibility of once-extended field theories

For `d = 1 + k ≥ 3`, and for `d = 2` with a spherophilic tangential structure, a once-extended
field theory of dimension `d` with a tangential structure is invertible exactly when its values at
the `k`-dimensional tori are invertible (Schommer-Pries).  The target may lie in any universe, to
which the structured bordisms, which are small, are lifted; so it may be the bicategory of all
vector spaces or of all algebras.

* `HigherBord.hasInvertibleTorusValues_of_factorsThroughPicard`: an invertible theory has
  invertible torus values.
* `HigherBord.isInvertibleTheory_of_hasInvertibleTorusValues`: for `d ≥ 3`, and for `d = 2` with a
  spherophilic structure, a theory with invertible values at all structured tori is invertible.
-/

universe w

open CategoryTheory Bundle HigherCat CobordismLurie StandardForms.AnySize

namespace HigherBord

/-- **Invertible once-extended field theories have invertible torus values** (Schommer-Pries, the
easy direction of torus detection).  Let `d = 1 + k ≥ 2`, let `ξ` be a type of tangential structure of
rank `d`, let `C` be a symmetric monoidal higher category of category number two, of whatever
universe, and let `Z` be a once-extended field theory: a symmetric monoidal functor to `C` from the
bordisms of dimension `d` with `ξ`-structures, cut along two directions and lifted to the universe
of `C`.  If `Z` factors, up to equivalence, through the maximal Picard subgroupoid of `C`, then at
every 1-morphism that is the torus of dimension `k` with some structure its value is an invertible
1-morphism.

Catalogue: qt-thm-w-invertible-once-extended-field-theories-have-inv
Convention: C is a symmetric monoidal complete 2-fold Segal space, as in the source's strongest form, a symmetric monoidal bicategory being the case of discrete 2-morphism spaces, in any universe, to which the bordisms are lifted; the uncompleted bordisms have the same functors to C as their completion.
First proved or stated (we believe): Standard. -/
theorem hasInvertibleTorusValues_of_factorsThroughPicard {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : symmMonoidalFun.FactorsThroughPicard Z) :
    HasInvertibleTorusValues hC Z :=
  sorry

/-- **An invertible torus value implies invertibility** (Schommer-Pries).  Let `d = 1 + k ≥ 2`,
let `ξ` be a type of tangential structure of rank `d`, spherophilic if `d = 2`, and `Z` a
once-extended field theory on the bordisms with `ξ`-structures with values in a symmetric
monoidal higher category `C` of category number two, of whatever universe, to which the bordisms are
lifted.  If the value of `Z` at every 1-morphism that is the torus of dimension `k` with some
structure is invertible, then `Z` is invertible: its values at all objects are invertible objects
and its values at all 1- and 2-morphisms are invertible morphisms.

Catalogue: qt-thm-w-invertible-torus-value-implies-invertibility-of
Convention: at d = 2, X is assumed spherophilic, else the claim fails as we read it: on 2-framed surfaces a line per circle, 1 on a connected surface iff its boundary windings ≠ −1 sum to ≥ 0, else 0, has all circles invertible and a pair of pants 0. For d ≥ 3 X is arbitrary. C complete 2-fold Segal, any universe.
First proved or stated (we believe): Schommer-Pries (2015), Tori Detect Invertibility of Topological Field Theories; Freed, Teleman (unpublished) [oriented case d=2]. -/
theorem isInvertibleTheory_of_hasInvertibleTorusValues {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    (hd : 2 ≤ k ∨ IsSpherophilic (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : HasInvertibleTorusValues hC Z) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  sorry

end HigherBord

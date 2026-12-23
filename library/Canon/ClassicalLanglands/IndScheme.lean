/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Ind-schemes and ind-projective functors over a base scheme

A functor on commutative `k`-algebras is an ind-scheme when it is the filtered union of schemes
along closed immersions.  It is ind-projective over a scheme `Y` when these schemes can be chosen
projective over `Y`.

## Main definitions

* `AlgebraicGeometry.IsProjectiveOver`: a map of `k`-schemes is projective.
* `AlgebraicGeometry.IsIndPresentation`: schemes exhaust a functor on algebras as an ind-scheme.
* `AlgebraicGeometry.IsIndSchemeOnAlgebras`: a functor on algebras is an ind-scheme.
* `AlgebraicGeometry.IsIndProjectiveOnAlgebras`: a functor over `Y` is ind-projective over `Y`.
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : CommRingCat.{u}}

/-- A map `q : Z ⟶ Y` of schemes over `k` is **projective**: for some `n` there is a closed
immersion over `Y` of `Z` into `Y ×ₖ ℙⁿ_k`, the projective space of dimension `n` over `Y`.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 01W7, Definition 29.43.1(2))
Convention: projective means a closed immersion into one projective space over the whole target; over a quasi-projective target it agrees with the other usual definitions. -/
def IsProjectiveOver {Z Y : Over (Spec k)} (q : Z ⟶ Y) : Prop :=
  ∃ (n : ℕ) (i : Z.left ⟶ pullback Y.hom (projectiveSpaceToBase n k)),
    IsClosedImmersion i ∧ i ≫ pullback.fst _ _ = q.left

/-- Schemes `Z j` over `k`, indexed by a filtered category, **present** the functor `F` on
commutative `k`-algebras as an ind-scheme: the transition maps are closed immersions, and the maps
`ι j` from the functors of points to `F` are compatible, injective, and jointly surjective on the
points in every algebra, so that `F` is the colimit.  Here `k` may be any commutative ring, where
the source has a field.

See more: zhu-intro-affine-grassmannians p.6 -/
structure IsIndPresentation {F : CommAlgCat.{u} k ⥤ Type (max u w)} {J : Type u} [SmallCategory J]
    [IsFiltered J] (Z : J ⥤ Over (Spec k))
    (ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F) : Prop where
  /-- The transition maps are closed immersions. -/
  isClosedImmersion ⦃i j : J⦄ (f : i ⟶ j) : IsClosedImmersion (Z.map f).left
  /-- The maps to the functor are compatible. -/
  naturality ⦃i j : J⦄ (f : i ⟶ j) :
    Functor.whiskerRight ((Scheme.schemePoints k).map (Z.map f)) uliftFunctor.{w} ≫ ι j = ι i
  /-- Every member is a subfunctor. -/
  injective (j : J) (R : CommAlgCat.{u} k) : Function.Injective ((ι j).app R)
  /-- Every point comes from one member. -/
  exists_preimage (R : CommAlgCat.{u} k) (x : F.obj R) : ∃ j z, (ι j).app R z = x

/-- A functor on commutative `k`-algebras is an **ind-scheme** if it is a filtered union of schemes
over `k` along closed immersions.  Here `k` may be any commutative ring, where the source has a
field.

See more: zhu-intro-affine-grassmannians p.6
Convention: every point in an algebra lies in one of the schemes, so that the functor is their colimit pointwise. -/
def IsIndSchemeOnAlgebras (F : CommAlgCat.{u} k ⥤ Type (max u w)) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (Z : J ⥤ Over (Spec k))
    (ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F),
    IsIndPresentation Z ι

/-- A functor `F` on commutative `k`-algebras with a map `p` to the points of a `k`-scheme `Y` is
**ind-projective over `Y`**: it has a presentation as an ind-scheme by schemes that are projective
over `Y`, compatibly with `p`.  Over `Y = Spec k` the map `p` is no datum, and `F` is ind-projective
over `k`.  The Beilinson–Drinfeld Grassmannian of a finite set `I` is ind-projective in the relative
sense, over the power `X^I` of the curve.  Here `k` may be any commutative ring, where the source
has a field.

See more: zhu-intro-affine-grassmannians p.6
Convention: the schemes are projective over any scheme `Y` over `k`, as in the source's Theorem 3.1.3, where `Y = X^I`; the source's definition is the case `Y = Spec k`. -/
def IsIndProjectiveOnAlgebras {F : CommAlgCat.{u} k ⥤ Type (max u w)} {Y : Over (Spec k)}
    (p : F ⟶ (Scheme.schemePoints k).obj Y ⋙ uliftFunctor.{w}) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J) (Z : J ⥤ Over (Spec k))
    (ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F),
    IsIndPresentation Z ι ∧ ∀ j, ∃ q : Z.obj j ⟶ Y, IsProjectiveOver q ∧
      Functor.whiskerRight ((Scheme.schemePoints k).map q) uliftFunctor.{w} = ι j ≫ p

end AlgebraicGeometry

import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Canon.AlgebraicGeometry.Stack.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Bicategory.Grothendieck

noncomputable section

universe u u'

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

set_option quotPrecheck false in
/-- The constant diagram `Ho(C) → Ho(Fun(J, C))` of an E∞-model `M`: the functor
`Functor.const J` descended along the localisations (objectwise equivalences inverted), as in
`EInfinityModel.constLocalized`. -/
local notation "cst[" M ", " J "]" =>
  Localization.lift (Functor.const J ⋙ ((EInfinityModel.W M).functorCategory J).Q)
    (fun _ _ f hf => Localization.inverts ((EInfinityModel.W M).functorCategory J).Q
      ((EInfinityModel.W M).functorCategory J) ((Functor.const J).map f) fun _ => hf)
    (EInfinityModel.W M).Q

namespace CategoryTheory.Pseudofunctor

variable {Y : Scheme.{u}} (F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'})

/-- The affine étale site `(X)_et^aff` of a stack `X` over `Y`. It is the full subcategory of
Mathlib's `CoGrothendieck` construction `∫ᶜ F` on the pairs `(T, x)` with `T = Spec R → Y`
affine and `x ∈ F(T)`. The classified morphism `T → X` must be representable and étale: every
fibre product `T ×_X T'` is a scheme étale over `T'`. A morphism `(T, x) → (T', x')` is a
morphism `f : T → T'` over `Y` together with `x ⟶ f^* x'`, an isomorphism when `F` has groupoid
fibres. It is the site on which `O^top` lives (Behrens writes `(X_{V,L})_et` and evaluates
`O^top` on affine étale opens `Spec R → X_{V,L}`).
See more: Behrens, Topological automorphic forms, p. 36, prose.
Catalogue: ht-def-topological-automorphic-forms. -/
abbrev AffineEtaleSite : Type _ :=
  ObjectProperty.FullSubcategory fun X : CoGrothendieck F =>
    IsAffine X.base.left ∧ F.IsRepresentableWith @Etale X.fiber

variable (M : EInfinityModel.{u})

end CategoryTheory.Pseudofunctor

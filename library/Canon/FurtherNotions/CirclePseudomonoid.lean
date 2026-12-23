/-
The circle as a balanced pseudomonoid of the oriented bordism bicategory.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.CircleCells.PlanarModels
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# The circle pseudomonoid of the oriented bordism bicategory

The circle is a balanced pseudomonoid of the bicategory `BordismB.BordismBicat 1` of closed
oriented 1-manifolds, oriented surfaces and classes of oriented 3-manifolds with corners.  Its
product is the pair of pants and its unit is the disc.  The associator and the unitors are induced
by isotopies of the plane: the surfaces on their two sides are drawn in the plane, and the isotopy
moves the legs along the real axis.  The braiding and the twist are the classes of the mapping
cylinders of the half twist of the pair of pants and of the Dehn twist of the cylinder.

## Main definitions

* `FurtherNotions.IsCirclePseudomonoid P`: the balanced pseudomonoid `P` is the circle.
* `FurtherNotions.IsCirclePseudomonoid.IsInducedByIsotopy p q a`: an isotopy of the plane carries the
  picture `p` of a surface to the picture `q` of another one and induces the class `a`.

## Implementation notes

Pairs of pants and discs are drawn by their models, the small ones in the holes of the large ones,
and cylinders as round rings with radial segments.  So no picture turns about a cylinder, and the
isotopies, which commute with complex conjugation, turn about none.
-/

open CategoryTheory Bicategory BordismB Set
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions

namespace IsCirclePseudomonoid

variable {A : ClosedOrientedManifold 1}

/-- The map `e` to the plane is the inclusion of the unit circle: the manifold `A` is the circle. -/
def IsUnitCircle (e : A.carrier → ℂ) : Prop :=
  A = circle ∧ HEq e fun x : Circle => (x : ℂ)

variable (A) in
/-- The cylinder over `A`: the identity of `A`. -/
abbrev tube : BordismB A A :=
  CategoryStruct.id (obj := (BordismBicat 1).carrier) A

variable (A) in
/-- The cylinders which bracket three copies of `A` anew: the associator of the disjoint union. -/
abbrev rebracket : BordismB ((A.sum A).sum A) (A.sum (A.sum A)) :=
  (BordismBicat 1).monoidal.assocApp A A A

variable (A) in
/-- The cylinders which exchange two copies of `A`: the braiding of the disjoint union. -/
abbrev exchange : BordismB (A.sum A) (A.sum A) :=
  (BordismBicat 1).symmetric.braiding.bApp A A

variable (A) in
/-- The cylinder which drops the empty manifold on the left of `A`. -/
abbrev dropLeft : BordismB ((ClosedOrientedManifold.empty 1).sum A) A :=
  (BordismBicat 1).monoidal.tensorUnit.lApp A

variable (A) in
/-- The cylinder which drops the empty manifold on the right of `A`. -/
abbrev dropRight : BordismB (A.sum (ClosedOrientedManifold.empty 1)) A :=
  (BordismBicat 1).monoidal.tensorUnit.rApp A

/-- The cylinder over the circle drawn as a round ring about `0`, for the inclusion `e` of the unit
circle: the circle at height `u` has the radius `r u`, and the segment over `x` is radial, in the
direction `e x`. -/
def roundRing (e : A.carrier → ℂ) (r : ℝ → ℝ) : (tube A).carrier → ℂ :=
  fun p : Icc (0 : ℝ) 1 × A.carrier => r p.1 * e p.2

/-- The map `p` *draws* the surface which is glued from the pair of pants `W` and the surfaces
`W₁` and `W₂` in its legs: the pair of pants by its model `ι`, and the pictures `ι₁` and `ι₂` of
the other two, smaller by the factor `12`, in its left hole and in its right hole. -/
def DrawsLegs {K₁ K₂ : ClosedOrientedManifold 1} {W₁ : BordismB K₁ A} {W₂ : BordismB K₂ A}
    {W : BordismB (A.sum A) A} (ι₁ : W₁.carrier → ℂ) (ι₂ : W₂.carrier → ℂ) (ι : W.carrier → ℂ)
    (p : ((W₁.sum W₂).glue W).carrier → ℂ) : Prop :=
  (∀ w, p (glueInl _ _ (Sum.inl w)) = -1 / 4 + ι₁ w / 12) ∧
    (∀ w, p (glueInl _ _ (Sum.inr w)) = 1 / 4 + ι₂ w / 12) ∧ ∀ w, p (glueInr _ _ w) = ι w

/-- The class `a` of bordisms from the surface `X` to the surface `Z` is *induced by an isotopy*
from the picture `p` of `X` to the picture `q` of `Z`: an isotopy `Φ` of the plane, which starts at
the identity and commutes with complex conjugation, carries the first picture to the second at its
end, and `a` is the class of the mapping cylinder of the diffeomorphism from `X` to `Z` which this
gives. -/
def IsInducedByIsotopy {M N : ClosedOrientedManifold 1} {X Z : BordismB M N} (p : X.carrier → ℂ)
    (q : Z.carrier → ℂ) (a : TwoBordism.Class X Z) : Prop :=
  X.IsPlanarEmbedding p ∧ Z.IsPlanarEmbedding q ∧
    ∃ (Φ Ψ : ℝ × ℂ → ℂ) (ψ : X.carrier → Z.carrier), ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
      (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧ a.IsMappingCylinder ψ ∧
      ∀ x, q (ψ x) = Φ (1, p x)

variable {W : BordismB (A.sum A) A} {D : BordismB (ClosedOrientedManifold.empty 1) A}

/-- The 2-cell `α` is the *associator* of the pair of pants `W` with the model `ι`.  On its first
side a small pair of pants lies in the left leg of `W` and a cylinder in the right leg.  On its
second side the cylinder lies in the left leg and the small pair of pants in the right leg, behind
the cylinders over three circles which bracket these anew.  The isotopy moves the three circles
along the real axis. -/
def IsAssociator (e : A.carrier → ℂ) (ι : W.carrier → ℂ)
    (α : TwoBordism.Class ((W.sum (tube A)).glue W)
      ((rebracket A).glue (((tube A).sum W).glue W))) : Prop :=
  ∃ (r s : ℝ → ℝ) (p : _ → ℂ) (q : _ → ℂ), DrawsLegs ι (roundRing e r) ι p ∧
    DrawsLegs (roundRing e r) ι ι (fun y => q (glueInr _ _ y)) ∧
    (∀ (u : Icc (0 : ℝ) 1) (x : A.carrier),
      q (glueInl _ _ (u, Sum.inl (Sum.inl x))) = -1 / 4 + roundRing e s (u, x) ∧
      q (glueInl _ _ (u, Sum.inl (Sum.inr x))) = 11 / 48 + roundRing e s (u, x) ∧
      q (glueInl _ _ (u, Sum.inr x)) = 13 / 48 + roundRing e s (u, x)) ∧
    IsInducedByIsotopy p q α

/-- The 2-cell `l` is the *left unitor* of the pair of pants `W` and the disc `D` with the models
`ι` and `κ`: on its first side the disc fills the left leg of `W`, and the isotopy moves the circle
of the right leg to the centre. -/
def IsLeftUnitor (e : A.carrier → ℂ) (ι : W.carrier → ℂ) (κ : D.carrier → ℂ)
    (l : TwoBordism.Class ((D.sum (tube A)).glue W) (dropLeft A)) : Prop :=
  ∃ (r s : ℝ → ℝ) (p : _ → ℂ) (q : _ → ℂ), DrawsLegs κ (roundRing e r) ι p ∧
    (∀ (u : Icc (0 : ℝ) 1) (x : A.carrier), q (u, Sum.inr x) = roundRing e s (u, x)) ∧
    IsInducedByIsotopy p q l

/-- The 2-cell `l` is the *right unitor* of the pair of pants `W` and the disc `D` with the models
`ι` and `κ`: on its first side the disc fills the right leg of `W`, and the isotopy moves the
circle of the left leg to the centre. -/
def IsRightUnitor (e : A.carrier → ℂ) (ι : W.carrier → ℂ) (κ : D.carrier → ℂ)
    (l : TwoBordism.Class (((tube A).sum D).glue W) (dropRight A)) : Prop :=
  ∃ (r s : ℝ → ℝ) (p : _ → ℂ) (q : _ → ℂ), DrawsLegs (roundRing e r) κ ι p ∧
    (∀ (u : Icc (0 : ℝ) 1) (x : A.carrier), q (u, Sum.inl x) = roundRing e s (u, x)) ∧
    IsInducedByIsotopy p q l

/-- The 2-cell `β` is the *braiding* of the pair of pants `W` with the model `ι`: the class of the
mapping cylinder of the half twist, which exchanges the two legs of `W` clockwise without turning
them (`BordismB.IsLegExchange`). -/
def IsBraiding (ι : W.carrier → ℂ) (β : TwoBordism.Class W ((exchange A).glue W)) : Prop :=
  ∃ ψ, β.IsMappingCylinder ψ ∧ IsLegExchange ι W.inCollar Sum.swap
    (fun c => glueInl (exchange A) W c) (glueInr (exchange A) W) ψ

end IsCirclePseudomonoid

open IsCirclePseudomonoid in
/-- The balanced pseudomonoid `P` of the oriented bordism bicategory is the **circle
pseudomonoid**: the geometric realisation of the balanced presentation.

Convention: the balanced presentation of p.16, realised as on p.6 (so only circle, pants, cup, α, λ, ρ, β, θ; no copants, cap, handles); isotopies move incoming circles along the real axis, diffeomorphisms keep boundary parametrisations; β clockwise, θ positive, as balance needs; any standard models, collars. 

Its object is the circle, its product is a pair of pants and its unit is a disc, and with standard
models of these two in the plane

* the associator and the two unitors are the classes which are induced by isotopies of the plane
  that move the legs of the drawn surfaces along the real axis,
* the braiding is the class of the mapping cylinder of the half twist of the legs,
* the twist is the class of the mapping cylinder of the Dehn twist of the cylinder over the circle.

A circle pseudomonoid exists (`FurtherNotions.exists_isCirclePseudomonoid`), and in place of the
isotopies one can ask that the associator and the unitors commute with the reflection in the real
axis (`FurtherNotions.isCirclePseudomonoid_iff_isCircleCells`).  The choices do not matter: every pair
of pants and disc with standard models belong to a circle pseudomonoid, and exactly one associator,
left unitor, right unitor, braiding and twist fit the models
(`FurtherNotions.exists_isCirclePseudomonoid_of_models`); the cells of any two circle pseudomonoids are
conjugate by invertible 2-cells of their products and units
(`FurtherNotions.CirclePseudomonoidSanity.conjugate`).

See more: bdsv-modular-categories-bordism p.16
See more: bdsv-extended-3d-bordism-modular-objects p.6 -/
def IsCirclePseudomonoid (P : BalancedPseudomonoid (BordismBicat 1)) : Prop :=
  ∃ (e : (Oriented.CobBicat.as P.carrier).carrier → ℂ) (ι : P.mul.carrier → ℂ)
    (κ : P.one.carrier → ℂ),
    IsUnitCircle e ∧ IsPantsModel P.mul ι ∧ IsDiscModel P.one κ ∧
      IsAssociator e ι P.assoc.hom ∧ IsLeftUnitor e ι κ P.leftUnit.hom ∧
      IsRightUnitor e ι κ P.rightUnit.hom ∧ IsBraiding ι P.braid.hom ∧ P.twist.hom.IsDehnTwist

end FurtherNotions

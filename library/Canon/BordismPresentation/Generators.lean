/-
The bordisms which the generators of the anomaly-free modular presentation stand for.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Bordism.CircleCells
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation

/-!
# Standard values of the generators

The generators of the anomaly-free modular presentation stand for manifolds and bordisms: the
object for the circle, the four 1-morphisms for the pair of pants, the pair of pants read
backwards, and the disc in both directions, the five invertible 2-morphisms for mapping cylinders
and the other eight for the attachment of one handle.  This file says when a model of the
presentation in the oriented bordism bicategory has these values.

For the five invertible 2-morphisms the classes are those of the circle pseudomonoid
(`BordismB.MonoidalCells.IsCirclePseudomonoid`).  A handle attachment is described as a folded
product.  Let `P` be one of the four elementary surfaces and `Q` be `P` read backwards.  The
product of `P` with a segment has as boundary a copy of `P`, a copy of `Q`, and a cylinder over
each end of `P`.  Collapsing the cylinders over the far end to circles makes the two copies one
surface `P ≫ Q`, and the cylinders over the near end are the identity 1-morphism, so the product
becomes a bordism between the identity and `P ≫ Q`.  Times the segment, an arc of `P` with both
ends on the far end becomes a disc bounded by two copies of the arc.  For the pants, with an arc
separating the legs, and for the copants, with an arc joining the legs, this bordism is meant
as a handle: of index two along that circle read from `P ≫ Q`, and of index one with that disc
as cocore read towards it.  For the disc it is meant as the ball, and for the cap as the join
of two discs to a cylinder, or back.

## Main definitions

* `BordismPresentation.IsReversal P Q R`: the diffeomorphism `R` identifies the bordism `Q` with
  `P` read backwards.
* `BordismPresentation.IsFoldUnit P Q R a`: the class `a`, from the cylinder to `P ≫ Q`, is the
  class of the folded product of `P`.
* `BordismPresentation.IsFoldCounit P Q R a`: the class `a`, from `P ≫ Q` to the cylinder, is
  the class of the folded product of `P`.
* `BordismPresentation.AreFoldedHandles P Q η ε η' ε'`: the four classes are the folded products
  of `P` and of `Q`, which is `P` read backwards.
* `BordismPresentation.IsStandard D`: the values `D` give every generator the manifold or
  bordism it stands for.
-/

open CategoryTheory Bicategory BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation

variable {X Y : ClosedOrientedManifold 1}

/-- The diffeomorphism `R` identifies the bordism `Q` from `Y` to `X` with the bordism `P` from
`X` to `Y` read backwards: it reverses orientation and, near the boundary, carries the incoming
collar of `Q` to the outgoing collar of `P` and the outgoing collar of `Q` to the incoming collar
of `P`. -/
def IsReversal (P : BordismB X Y) (Q : BordismB Y X)
    (R : Q.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ P.carrier) : Prop :=
  Q.orientation.Reverses P.orientation R ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < ε →
      R (Q.inCollar p) = P.outCollar p) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 < ε →
      R (Q.outCollar p) = P.inCollar p

/-- The point `(v, x)` of the cylinder over `X`. -/
abbrev cylinderPoint (v : Set.Icc (0 : ℝ) 1) (x : X.carrier) : (cylinder X).carrier :=
  (cylinderDiffeomorph X).symm (v, x)

/-- The map `k` folds the product `[-1, 2] × P` onto the space `Ω`, whose part away from the
boundary is `Ω₀` and in whose boundary lies the surface `P ≫ Q`, by the map `double`: the map `k`
is continuous, it is a bijection from the interior of the product to `Ω₀`, it carries the copy
of `P` at `-1` to the piece `P` and the copy at `2`, read through `R`, to the piece `Q`, and it
collapses each segment over a point of the outgoing end of `P` to that point of the seam. -/
def IsFoldMap (P : BordismB X Y) (Q : BordismB Y X) (R : Q.carrier → P.carrier) {Ω : Type}
    [TopologicalSpace Ω] (Ω₀ : Set Ω) (double : (glue P Q).carrier → Ω)
    (k : ℝ × P.carrier → Ω) : Prop :=
  ContinuousOn k (Set.Icc (-1) 2 ×ˢ Set.univ) ∧
    Set.BijOn k (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier) Ω₀ ∧
    (∀ p, k (-1, p) = double (glueInl P Q p)) ∧
    (∀ q, k (2, R q) = double (glueInr P Q q)) ∧
    ∀ u ∈ Set.Icc (-1 : ℝ) 2, ∀ y : Y.carrier,
      k (u, P.outCollar (0, y)) = double (glueInl P Q (P.outCollar (0, y)))

/-- The class `a` from the cylinder over `X` to `P ≫ Q` is the class of the *folded product* of
`P`: of a bordism `W` onto which `[-1, 2] × P` folds (`BordismPresentation.IsFoldMap`), the
segments `[-1, 0]`, `[0, 1]` and `[1, 2]` over the incoming end of `P` going to the segments of
the incoming side, of the source cylinder and of the outgoing side. -/
def IsFoldUnit (P : BordismB X Y) (Q : BordismB Y X) (R : Q.carrier → P.carrier)
    (a : TwoBordism.Class (cylinder X) (glue P Q)) : Prop :=
  ∃ (W : TwoBordism (cylinder X) (glue P Q)) (k : ℝ × P.carrier → W.carrier),
    TwoBordism.Class.mk W = a ∧
      IsFoldMap P Q R (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier)
        (fun p => W.targetCollar (0, p)) k ∧
      ∀ (v : Set.Icc (0 : ℝ) 1) (x : X.carrier),
        k (-v, P.inCollar (0, x)) = W.inCollar (0, cylinderPoint v x) ∧
        k (v, P.inCollar (0, x)) = W.sourceCollar (0, cylinderPoint v x) ∧
        k (1 + v, P.inCollar (0, x)) = W.outCollar (0, cylinderPoint v x)

/-- The class `a` from `P ≫ Q` to the cylinder over `X` is the class of the *folded product* of
`P`, read backwards in time: of a bordism `W` onto which `[-1, 2] × P` folds
(`BordismPresentation.IsFoldMap`), the segments `[-1, 0]`, `[0, 1]` and `[1, 2]` over the
incoming end of `P` going to the segments of the incoming side, of the target cylinder and of
the outgoing side. -/
def IsFoldCounit (P : BordismB X Y) (Q : BordismB Y X) (R : Q.carrier → P.carrier)
    (a : TwoBordism.Class (glue P Q) (cylinder X)) : Prop :=
  ∃ (W : TwoBordism (glue P Q) (cylinder X)) (k : ℝ × P.carrier → W.carrier),
    TwoBordism.Class.mk W = a ∧
      IsFoldMap P Q R (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier)
        (fun p => W.sourceCollar (0, p)) k ∧
      ∀ (v : Set.Icc (0 : ℝ) 1) (x : X.carrier),
        k (v - 1, P.inCollar (0, x)) = W.inCollar (0, cylinderPoint v x) ∧
        k (v, P.inCollar (0, x)) = W.targetCollar (0, cylinderPoint v x) ∧
        k (2 - v, P.inCollar (0, x)) = W.outCollar (0, cylinderPoint v x)

/-- The bordism `Q` is `P` read backwards, and the classes `η`, `ε`, `η'`, `ε'` are the four
folded products which they give: `η` and `η'` that of `P`, from the cylinder over `X` to
`P ≫ Q` and back, `ε` and `ε'` that of `Q`, from `Q ≫ P` to the cylinder over `Y` and back, all
four through one identification of `Q` with `P` read backwards. -/
def AreFoldedHandles (P : BordismB X Y) (Q : BordismB Y X)
    (η : TwoBordism.Class (cylinder X) (glue P Q)) (ε : TwoBordism.Class (glue Q P) (cylinder Y))
    (η' : TwoBordism.Class (glue P Q) (cylinder X))
    (ε' : TwoBordism.Class (cylinder Y) (glue Q P)) : Prop :=
  ∃ R : Q.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ P.carrier,
    IsReversal P Q R ∧ IsFoldUnit P Q R η ∧ IsFoldCounit Q P R.symm ε ∧
      IsFoldCounit P Q R η' ∧ IsFoldUnit Q P R.symm ε'

/-- The values `D` for the generators of the presentation in the oriented bordism bicategory are
*standard* when each generator is given what it stands for.

* The generating object goes to the circle.
* The pants and the cup go to a pair of pants `m` and a disc `u` with standard planar models,
  the copants and the cap to bordisms `Δ` and `e` which are `m` and `u` read backwards, through
  diffeomorphisms `R` and `C` which reverse orientation and respect the collars.
* The associator, the two unitors, the braiding and the twist are those of a circle pseudomonoid
  (`BordismB.MonoidalCells.IsCirclePseudomonoid`) whose multiplication and unit are `m` and `u`,
  so they satisfy its equations; their inverses are the inverse classes.
* The eight other generators go to handle attachments, written as folded products
  (`BordismPresentation.AreFoldedHandles`).  The folded products of the pants are `η`, which adds
  a handle of index one to two cylinders, and `η†`, which adds a handle of index two along the
  circle made of an arc of the pants and an arc of the copants, each from waist to waist and
  separating the two legs.  Those of the copants are `ε`, which adds a handle of index two along
  the circle made of two arcs from leg to leg, turning the torus with two holes into the annulus,
  and `ε†`, the handle of index one in the other direction.  Those of the disc are the ball as
  `ν`, from the empty surface, and as `ν†`, to it.  Those of the cap are `μ`, which joins two
  discs by a handle of index one, and `μ†`, which adds a handle of index two along the core of
  the cylinder.

See more: bdsv-extended-3d-bordism-modular-objects p.6
Convention: handle attachments as folded products, fixing the identification with the target, the map only a homeomorphism inside; copants and cap are pants and disc reversed; α, λ, ρ are the isotopies along the real axis of the models; β clockwise, matching θ positive. -/
def IsStandard (D : ModularObjectData (BordismBicat 1)) : Prop :=
  D.obj = circle ∧
    (∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = D.obj ∧
        HEq P.mul D.mul ∧ HEq P.one D.unit ∧ HEq P.assoc D.assoc ∧
        HEq (P.leftUnit : _ ≅ (BordismBicat 1).monoidal.tensorUnit.lApp P.carrier) D.leftUnit ∧
        HEq P.rightUnit D.rightUnit ∧ HEq P.braid D.braid ∧
        HEq P.twist D.twist) ∧
    AreFoldedHandles D.mul D.comul D.eta D.epsilon D.etaDagger D.epsilonDagger ∧
    AreFoldedHandles D.unit D.counit D.nu D.mu D.nuDagger D.muDagger

end BordismPresentation

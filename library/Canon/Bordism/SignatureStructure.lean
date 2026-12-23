/-
Signature structures on closed oriented 1-manifolds, oriented surfaces with boundary and oriented
3-dimensional bordisms with corners.
-/
import Canon.Bordism.Signature

/-!
# Signature structures on bordisms

A bordism of the bordism bicategory of dimensions one, two and three is a closed oriented
1-manifold, an oriented surface between two of them, or an oriented 3-dimensional bordism with
corners between two such surfaces.  A signature structure on it is a bounding manifold: a
compact oriented manifold of one dimension more whose boundary is the bordism, closed up by the
bounding manifolds of its boundary pieces.

## Main definitions

* `BordismB.Sig.Obj`, `BordismB.Sig.Hom A B`, `BordismB.Sig.TwoHom f g`: the bordisms of
  dimensions one, two and three together with a bounding manifold.
* `BordismB.Sig.IsClosedUpBordism X C iS iIn iX iOut iT`: the closed 3-manifold `C` is made of a
  3-dimensional bordism `X` and of the bounding manifolds of its boundary pieces.
* `BordismB.Sig.PlainBordism`: the bordisms of the three dimensions, which have not yet been
  given bounding manifolds of their own; those of their boundary pieces are given.
* `BordismB.Sig.StructureOn W`: the signature structures on the bordism `W`.

## Implementation notes

One bounding manifold is chosen for the whole bordism.  Its connected components are not
matched with those of the bordism, as they are for the componentwise signature structures of
`BordismB.CSig.StructureOn`: a componentwise signature structure is a signature structure, and
an annulus is a signature structure on two circles which is not componentwise.

As for the componentwise structures, bounding manifolds carry collars, the closed-up manifolds
are recognised by the gluings of `BordismB.IsGluing`, `BordismB.TwoBordism.IsHorizontalGluing`,
`BordismB.TwoBordism.IsVerticalGluing` and `BordismB.IsSeamGluing`, and a bordism with signature
structure carries its closed-up manifold together with the inclusions of the pieces.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

namespace Sig

open ClosedOrientedManifold (empty)

/-- A closed oriented 1-manifold with signature structure: a closed oriented 1-manifold `Y`
together with a **bounding surface**, a compact oriented surface with boundary `Y`, given as a
bordism from the empty 1-manifold to `Y`.

See more: bdsv-modular-categories-bordism p.1
See more: bdsv-modular-categories-bordism p.1
Convention: the bounding surface is one surface for the whole 1-manifold and need not be connected; it is a collared bordism from the empty manifold, whose boundary, oriented with the outward normal first, is `Y`; it is a fixed choice, not taken up to bordism. -/
structure Obj where
  /-- The closed oriented 1-manifold. -/
  manifold : ClosedOrientedManifold 1
  /-- The bounding surface. -/
  bounding : BordismB (empty 1) manifold

/-- An oriented surface with signature structure, from `A` to `B`: an oriented surface `S` from
the 1-manifold of `A` to the 1-manifold of `B`, a closed-up surface `Ŝ = F₀ ∪ S ∪ -F₁` of `S`
(`BordismB.CSig.IsClosedUpSurface`, with `F₀`, `F₁` the bounding surfaces of `A`, `B`), and a
**bounding 3-manifold** of `Ŝ`: a compact oriented 3-manifold with boundary `Ŝ`, given as a
bordism with corners from the empty surface to `Ŝ`.

See more: bdsv-modular-categories-bordism p.1
See more: bdsv-modular-categories-bordism p.1
Convention: the boundary of the 3-manifold, oriented with the outward normal first, is the surface glued along its boundary to the bounding surfaces of its two ends, that of the target reversed; this closed surface is given with the structure and recognised by gluings. -/
structure Hom (A B : Obj) where
  /-- The oriented surface. -/
  bordism : BordismB A.manifold B.manifold
  /-- The closed-up surface. -/
  closed : BordismB (empty 1) (empty 1)
  /-- The inclusion of the bounding surface of `A`. -/
  inclIn : A.bounding.carrier → closed.carrier
  /-- The inclusion of the surface. -/
  inclBordism : bordism.carrier → closed.carrier
  /-- The inclusion of the bounding surface of `B`. -/
  inclOut : B.bounding.reverse.carrier → closed.carrier
  /-- The closed surface is made of these three pieces. -/
  isClosedUp :
    CSig.IsClosedUpSurface A.bounding bordism B.bounding closed inclIn inclBordism inclOut
  /-- The bounding 3-manifold of the closed-up surface. -/
  bounding : TwoBordism (emptyBordism (empty 1) (empty 1)) closed

variable {A B : Obj}

/-- The closed oriented 3-manifold `C`, with the maps `iS`, `iIn`, `iX`, `iOut`, `iT`, is the
closed-up 3-manifold of a 3-dimensional bordism `X` from the surface of `f` to the surface of
`g`: it is made of five pieces glued along their faces,

* `X` itself;
* the cylinders `[0, 1] × F₀` and `[0, 1] × F₁` over the bounding surfaces of `A` and `B`,
  glued to the two sides `[0, 1] × Y₀` and `[0, 1] × Y₁` of `X`: the cylinder over `F₀` and
  `X` form a bordism `P` between the surfaces `F₀ ∪ S` and `F₀ ∪ S'`, and `P` and the cylinder
  over `F₁` reversed form a bordism `Q` from the closed-up surface of `f` to the closed-up
  surface of `g`, whose inclusions of `F₀`, of the surfaces and of `F₁` are those of `f` and
  `g` (`BordismB.TwoBordism.IsHorizontalGluing`, twice);
* the bounding 3-manifold of `f`, glued to `Q` along the closed-up surface of `f`
  (`BordismB.TwoBordism.IsVerticalGluing`);
* the bounding 3-manifold of `g` with the opposite orientation, glued along the closed-up
  surface of `g` (`BordismB.IsSeamGluing`).

The maps are the inclusions of the bounding 3-manifold of `f`, of the cylinder over `F₀`, of
`X`, of the cylinder over `F₁` and of the bounding 3-manifold of `g`. -/
def IsClosedUpBordism {f g : Hom A B} (X : TwoBordism f.bordism g.bordism)
    (C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
    (iS : f.bounding.carrier → C.carrier)
    (iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier)
    (iX : X.carrier → C.carrier)
    (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier)
    (iT : g.bounding.carrier → C.carrier) : Prop :=
  ∃ (G G' : BordismB (empty 1) B.manifold) (P : TwoBordism G G')
    (Q : TwoBordism f.closed g.closed)
    (R : TwoBordism (emptyBordism (empty 1) (empty 1)) g.closed)
    (a₁ : A.bounding.carrier → G.carrier) (a₂ : f.bordism.carrier → G.carrier)
    (b₁ : A.bounding.carrier → G'.carrier) (b₂ : g.bordism.carrier → G'.carrier)
    (c : G.carrier → f.closed.carrier) (d : G'.carrier → g.closed.carrier)
    (j₁ : (TwoBordism.cylinder A.bounding).carrier → P.carrier) (j₂ : X.carrier → P.carrier)
    (k₁ : P.carrier → Q.carrier)
    (k₂ : (TwoBordism.cylinder B.bounding.reverse).carrier → Q.carrier)
    (l₁ : f.bounding.carrier → R.carrier) (l₂ : Q.carrier → R.carrier)
    (n : R.carrier → C.carrier),
    TwoBordism.IsHorizontalGluing (TwoBordism.cylinder A.bounding) X P a₁ a₂ b₁ b₂ j₁ j₂ ∧
    TwoBordism.IsHorizontalGluing P (TwoBordism.cylinder B.bounding.reverse) Q c f.inclOut
      d g.inclOut k₁ k₂ ∧
    (c ∘ a₁ = f.inclIn ∧ c ∘ a₂ = f.inclBordism ∧ d ∘ b₁ = g.inclIn ∧ d ∘ b₂ = g.inclBordism) ∧
    TwoBordism.IsVerticalGluing f.bounding Q R l₁ l₂ ∧
    IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) R.targetCollar g.bounding.targetCollar
      R.orientation (-g.bounding.orientation) C.orientation n iT ∧
    iS = n ∘ l₁ ∧ iIn = n ∘ l₂ ∘ k₁ ∘ j₁ ∧ iX = n ∘ l₂ ∘ k₁ ∘ j₂ ∧ iOut = n ∘ l₂ ∘ k₂

/-- An oriented 3-dimensional bordism with signature structure, from `f` to `g`: an oriented
3-dimensional bordism with corners `X` from the surface of `f` to the surface of `g`, a
closed-up 3-manifold `X̂` of `X` (`BordismB.Sig.IsClosedUpBordism`: `X` with the bounding
3-manifolds of `f` and, reversed, of `g`, and the cylinders over the bounding surfaces of the
two ends), and a **bounding 4-manifold** of `X̂`: a compact oriented 4-manifold with boundary
`X̂`.

See more: bdsv-modular-categories-bordism p.1
See more: bdsv-modular-categories-bordism p.1
Convention: the closed 3-manifold is given with the structure, as a bordism with corners from the empty surface to itself, and recognised by gluings; the boundary of the 4-manifold, oriented with the outward normal first, is this closed 3-manifold; the 4-manifold is not taken up to bordism. -/
structure TwoHom (f g : Hom A B) where
  /-- The oriented 3-dimensional bordism with corners. -/
  bordism : TwoBordism f.bordism g.bordism
  /-- The closed-up 3-manifold. -/
  closed : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))
  /-- The inclusion of the bounding 3-manifold of the source. -/
  inclSource : f.bounding.carrier → closed.carrier
  /-- The inclusion of the cylinder over the bounding surface of `A`. -/
  inclIn : (TwoBordism.cylinder A.bounding).carrier → closed.carrier
  /-- The inclusion of the bordism. -/
  inclBordism : bordism.carrier → closed.carrier
  /-- The inclusion of the cylinder over the bounding surface of `B`. -/
  inclOut : (TwoBordism.cylinder B.bounding.reverse).carrier → closed.carrier
  /-- The inclusion of the bounding 3-manifold of the target. -/
  inclTarget : g.bounding.carrier → closed.carrier
  /-- The closed 3-manifold is made of these five pieces. -/
  isClosedUp : IsClosedUpBordism bordism closed inclSource inclIn inclBordism inclOut inclTarget
  /-- The bounding 4-manifold of the closed-up 3-manifold. -/
  bounding : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) closed.carrier closed.orientation

/-- The bordisms of dimension one, two or three, before they are given bounding manifolds of
their own: a closed oriented 1-manifold; or an oriented surface between two closed oriented
1-manifolds; or an oriented 3-dimensional bordism with corners between two oriented surfaces
with the same ends.  The boundary pieces of a surface, and of a 3-dimensional bordism, are given
with their bounding manifolds: the two ends of the surface are 1-manifolds with bounding
surfaces `A` and `B`, and the two surfaces are surfaces with bounding 3-manifolds `f` and `g`
between them. -/
def PlainBordism : Type 1 :=
  ClosedOrientedManifold 1 ⊕ (Σ A B : Obj, BordismB A.manifold B.manifold) ⊕
    Σ (A B : Obj) (f g : Hom A B), TwoBordism f.bordism g.bordism

/-- A closed oriented 1-manifold, as a bordism of dimension one. -/
def PlainBordism.curve (Y : ClosedOrientedManifold 1) : PlainBordism :=
  .inl Y

/-- An oriented surface from the 1-manifold of `A` to the 1-manifold of `B`, as a bordism of
dimension two. -/
def PlainBordism.surface (S : BordismB A.manifold B.manifold) : PlainBordism :=
  .inr (.inl ⟨A, B, S⟩)

/-- An oriented 3-dimensional bordism with corners from the surface of `f` to the surface of
`g`, as a bordism of dimension three. -/
def PlainBordism.threefold {f g : Hom A B} (X : TwoBordism f.bordism g.bordism) :
    PlainBordism :=
  .inr (.inr ⟨A, B, f, g, X⟩)

/-- The 1-manifold with a bounding surface `A` is the closed oriented 1-manifold `Y` with a
bounding surface. -/
def Obj.IsOver (A : Obj) (Y : ClosedOrientedManifold 1) : Prop :=
  A.manifold = Y

/-- The surface with a bounding 3-manifold `f` is the oriented surface `S` with a bounding
3-manifold. -/
def Hom.IsOver (f : Hom A B) (S : BordismB A.manifold B.manifold) : Prop :=
  f.bordism = S

/-- The 3-dimensional bordism with a bounding 4-manifold `x` is the 3-dimensional bordism `X`
with a bounding 4-manifold. -/
def TwoHom.IsOver {f g : Hom A B} (x : TwoHom f g) (X : TwoBordism f.bordism g.bordism) : Prop :=
  x.bordism = X

/-- A **signature structure** on a bordism `W` of dimension `n = 1`, `2` or `3` of the bordism
bicategory of dimensions one, two and three: a bounding manifold of `W`, a compact oriented
manifold of dimension `n + 1` whose boundary is `W` glued along its boundary to the bounding
manifolds of its boundary pieces.

* On a closed oriented 1-manifold `Y`: a compact oriented surface with boundary `Y`.  With it
  `Y` is a 1-manifold with a bounding surface, `BordismB.Sig.Obj`.
* On an oriented surface `S` between the 1-manifolds of `A` and `B`: a compact oriented
  3-manifold whose boundary is the closed surface made of `S` and of the bounding surfaces of
  `A` and `B` (`BordismB.CSig.IsClosedUpSurface`).  With it `S` is a surface with a bounding
  3-manifold, `BordismB.Sig.Hom A B`.
* On a 3-dimensional bordism with corners `X` between the surfaces of `f` and `g`: a compact
  oriented 4-manifold whose boundary is the closed 3-manifold made of `X`, of the bounding
  3-manifolds of `f` and `g` and of the cylinders over the bounding surfaces of `A` and `B`
  (`BordismB.Sig.IsClosedUpBordism`).  With it `X` is a 3-dimensional bordism with a bounding
  4-manifold, `BordismB.Sig.TwoHom f g`.

See more: bdsv-modular-categories-bordism p.1
See more: bdsv-modular-categories-bordism p.1
Convention: the bounding manifold is smooth with a collar of its boundary, the bordism closed up by the bounding manifolds of its boundary pieces: a closed manifold given with it, recognised by gluings; boundaries are oriented with the outward normal first; target pieces are glued reversed. -/
def StructureOn : PlainBordism → Type 1
  | .inl Y => {A : Obj // A.IsOver Y}
  | .inr (.inl ⟨A, B, S⟩) => {f : Hom A B // f.IsOver S}
  | .inr (.inr ⟨_, _, f, g, X⟩) => {x : TwoHom f g // x.IsOver X}

end Sig

end BordismB

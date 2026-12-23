/-
Componentwise signature structures on closed oriented 1-manifolds, oriented surfaces with
boundary and oriented 3-dimensional bordisms with corners.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Bordism.Reverse
import Canon.Bordism.DisjointUnion
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.ClosedBordism

/-!
# Componentwise signature structures

The cells of the componentwise-signature bordism bicategory of Bartlett, Douglas, Schommer-Pries
and Vicary.  Every manifold in it carries a bounding manifold of one dimension more, one
connected piece for each connected component: a closed oriented 1-manifold is bounded by a
surface, the closed surface obtained by capping off an oriented surface with boundary is bounded
by a 3-manifold, and the closed 3-manifold obtained by capping off a 3-dimensional bordism with
corners is bounded by a 4-manifold.  The 4-manifolds count up to bordism.

## Main definitions

* `BordismB.Bounding I P o`: a compact oriented manifold whose boundary is the oriented manifold
  `P`, with a collar of the boundary.
* `BordismB.IsComponentwise i`: every connected component of a manifold contains exactly one
  connected component of its boundary, included by `i`.
* `BordismB.Bounding.IsCobordant W W' φ`: the closed manifold made of `W` and of `W'` reversed,
  glued along their boundaries by `φ`, bounds a compact oriented manifold, component by
  component.
* `BordismB.CSig.Obj`: a closed oriented 1-manifold with a componentwise bounding surface.
* `BordismB.CSig.IsClosedUpSurface F₀ S F₁ C iIn iS iOut`: the closed surface `C` is made of a
  surface `S` with boundary and of the bounding surfaces of its two ends.
* `BordismB.CSig.Hom A B`: an oriented surface from `A` to `B` with a componentwise bounding
  3-manifold of its closed-up surface.
* `BordismB.CSig.IsClosedUpBordism X C iS iIn iX iOut iT`: the closed 3-manifold `C` is made of
  a bordism `X` between surfaces, of the bounding 3-manifolds of the two surfaces and of the
  cylinders over the bounding surfaces of their ends.
* `BordismB.CSig.TwoHom f g`: a 3-dimensional bordism from `f` to `g` with a componentwise
  bounding 4-manifold of its closed-up 3-manifold.
* `BordismB.CSig.TwoHom.Equiv x y`, `BordismB.CSig.TwoClass f g`: the equivalence of such
  bordisms, and their classes.

## Implementation notes

Bounding manifolds carry collars, like the bordisms of `BordismB`.  A bounding surface of a
closed 1-manifold `Y` is a bordism from the empty 1-manifold to `Y`, and a bounding 3-manifold
of a closed surface is a bordism with corners from the empty surface to it, so that the
gluings of `BordismB.IsGluing`, `BordismB.TwoBordism.IsVerticalGluing` and
`BordismB.TwoBordism.IsHorizontalGluing` apply to them.  The closed-up manifolds are recognised,
not constructed: a cell carries its closed-up manifold together with the inclusions of the
pieces.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

section Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A **bounding manifold** of the oriented manifold `P`: a compact oriented smooth manifold
`W`, of one dimension more, with a collar `[0, ∞) × P → W` of its boundary.  The collar is a
diffeomorphism onto an open subset of `W`, and the boundary of `W` consists of the points of the
collar at half-line coordinate `0`.  The collar reverses the product orientation of
`[0, ∞) × P`, half-line first: the boundary of `W`, oriented with the outward normal first, is
`P`.  Such a `W` exists only if `P` is compact and has no boundary.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: `P` is closed. For a bordism `M` with boundary the source's `∂W` is `M` glued along `∂M` to the bounding manifolds of the pieces of `∂M`: its `W` is a bounding manifold of that closed manifold, taken as `P`. One null-bordism, not a class up to bordism; collar as for `BordismB`, half-line first. -/
structure Bounding (I : ModelWithCorners ℝ E H) (P : Type) [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold I ∞ P] (o : Manifold.Orientation I P) where
  /-- The set of points of the bounding manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) carrier]
  [isManifold : IsManifold ((𝓡∂ 1).prod I) ∞ carrier]
  /-- The orientation of the bounding manifold. -/
  orientation : Manifold.Orientation ((𝓡∂ 1).prod I) carrier
  /-- The collar of the boundary; the first coordinate points into the bounding manifold. -/
  collar : EuclideanHalfSpace 1 × P → carrier
  isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ collar
  injective_collar : Function.Injective collar
  reverses_collar : (BordismB.halfLine.prod o).Reverses orientation collar
  boundary_eq : ((𝓡∂ 1).prod I).boundary carrier = collar '' {p | p.1.1 0 = 0}

namespace Bounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) W.carrier := W.chartedSpace

instance : IsManifold ((𝓡∂ 1).prod I) ∞ W.carrier := W.isManifold

end Bounding

end Bounding

/-- For a map `i : P → W`, read as the inclusion of the boundary `P` of a manifold `W`: every
connected component of `W` contains exactly one connected component of the boundary.  That is,
every point of `W` lies in the connected component of some boundary point, and two boundary
points in the same connected component of `W` lie in the same connected component of `P`.  Then
`W` is the disjoint union of connected pieces, one for each connected component of `P`, and the
boundary of each piece is that component. -/
def IsComponentwise {P W : Type*} [TopologicalSpace P] [TopologicalSpace W] (i : P → W) : Prop :=
  (∀ w : W, ∃ x : P, i x ∈ connectedComponent w) ∧
    ∀ x y : P, i y ∈ connectedComponent (i x) → y ∈ connectedComponent x

section Cobordant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}

/-- The bounding manifold `W` of `P` and the bounding manifold `W'` of `P'` are **cobordant**
along the map `φ : P → P'`, in use an orientation-preserving diffeomorphism: there are an
oriented manifold `V` and maps `W → V` and `W' → V` which present `V` as `W` and `W'` with the
opposite orientation glued along their boundaries, the point `x` of `P` to the point `φ x` of
`P'` (`BordismB.IsSeamGluing`, for the collar of `W` and the collar of `W'` read through `φ`),
and `V` has a bounding manifold each of whose connected components contains exactly one
connected component of `V`.  In short, the closed manifold `W ∪ -W'` bounds a compact oriented
manifold, component by component. -/
def Bounding.IsCobordant (W : Bounding I P o) (W' : Bounding I P' o') (φ : P → P') : Prop :=
  ∃ (V : Type) (_ : TopologicalSpace V)
    (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V)
    (_ : IsManifold ((𝓡∂ 1).prod I) ∞ V) (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V)
    (k : W.carrier → V) (k' : W'.carrier → V),
    IsSeamGluing ((𝓡∂ 1).prod I) I W.collar (W'.collar ∘ Prod.map id φ) W.orientation
        (-W'.orientation) oV k k' ∧
      ∃ Z : Bounding ((𝓡∂ 1).prod I) V oV,
        IsComponentwise fun v : V => Z.collar (Manifold.halfLineMk 0, v)

end Cobordant

namespace CSig

open ClosedOrientedManifold (empty)

/-- An object of the componentwise-signature bordism bicategory: a closed oriented 1-manifold
`Y` together with a **componentwise bounding surface**, a compact oriented surface `F` with
boundary `Y` (a bordism from the empty 1-manifold to `Y`) each of whose connected components
contains exactly one connected component of `Y`.  So each connected component of `Y` is
assigned a connected compact oriented surface whose oriented boundary is that component.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-modular-categories-bordism p.2
Convention: the bounding surface is a fixed choice, part of the object, not a class up to bordism; the surfaces of the components are given as one surface, each of whose components contains exactly one component of `Y`; it is a collared bordism from the empty manifold with boundary `Y`, outward normal first. -/
structure Obj where
  /-- The closed oriented 1-manifold. -/
  manifold : ClosedOrientedManifold 1
  /-- The bounding surface. -/
  bounding : BordismB (empty 1) manifold
  /-- Every component of the bounding surface contains exactly one component of the
  1-manifold. -/
  componentwise : IsComponentwise bounding.outEnd

/-- The closed oriented surface `C`, with the maps `iIn`, `iS`, `iOut`, is the **closed-up
surface** of an oriented surface `S` from `Y₀` to `Y₁`, for bounding surfaces `F₀` of `Y₀` and
`F₁` of `Y₁`: it is made of three pieces, `C = F₀ ∪ S ∪ -F₁`.  The surface `F₀` is glued to `S`
along `Y₀`, and `F₁` with the opposite orientation is glued to the result along `Y₁`
(`BordismB.IsGluing`, twice); the maps are the inclusions of `F₀`, of `S` and of `F₁`.  The
closed surface is given as a bordism from the empty 1-manifold to itself.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: a recognition principle, as `BordismB.IsGluing`: `C` is determined up to a unique diffeomorphism compatible with the three inclusions; it carries the orientations of `F₀` and `S` and the opposite of that of `F₁`, so each glued piece meets `S` with the opposite orientation of the common boundary. -/
def IsClosedUpSurface {Y₀ Y₁ : ClosedOrientedManifold 1} (F₀ : BordismB (empty 1) Y₀)
    (S : BordismB Y₀ Y₁) (F₁ : BordismB (empty 1) Y₁) (C : BordismB (empty 1) (empty 1))
    (iIn : F₀.carrier → C.carrier) (iS : S.carrier → C.carrier)
    (iOut : F₁.reverse.carrier → C.carrier) : Prop :=
  ∃ (G : BordismB (empty 1) Y₁) (a₁ : F₀.carrier → G.carrier) (a₂ : S.carrier → G.carrier)
    (c : G.carrier → C.carrier),
    IsGluing F₀ S G a₁ a₂ ∧ IsGluing G F₁.reverse C c iOut ∧ iIn = c ∘ a₁ ∧ iS = c ∘ a₂

/-- A 1-morphism of the componentwise-signature bordism bicategory from `A` to `B`: an oriented
surface `S` from the 1-manifold of `A` to the 1-manifold of `B`, a closed-up surface
`Ŝ = F₀ ∪ S ∪ -F₁` of `S` (`BordismB.CSig.IsClosedUpSurface`, with `F₀`, `F₁` the bounding
surfaces of `A`, `B`), and a **componentwise bounding 3-manifold** of `Ŝ`: a compact oriented
3-manifold `H` with boundary `Ŝ`, given as a bordism with corners from the empty surface to
`Ŝ`, each of whose connected components contains exactly one connected component of `Ŝ`.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-modular-categories-bordism p.2
Convention: the bounding 3-manifold is a fixed choice, part of the 1-morphism, not a class up to bordism; the 3-manifolds of the components are given as one 3-manifold `H`, each of whose components contains exactly one component of the closed-up surface `Ŝ`; the boundary of `H`, outward normal first, is `Ŝ`. -/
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
  isClosedUp : IsClosedUpSurface A.bounding bordism B.bounding closed inclIn inclBordism inclOut
  /-- The bounding 3-manifold of the closed-up surface. -/
  bounding : TwoBordism (emptyBordism (empty 1) (empty 1)) closed
  /-- Every component of the bounding 3-manifold contains exactly one component of the
  closed-up surface. -/
  componentwise : IsComponentwise fun p : closed.carrier =>
    bounding.targetCollar (Manifold.halfLineMk 0, p)

variable {A B : Obj}

/-- The closed oriented 3-manifold `C`, with the maps `iS`, `iIn`, `iX`, `iOut`, `iT`, is the
**closed-up 3-manifold** of a 3-dimensional bordism `X` from the surface of `f` to the surface
of `g`: it is made of five pieces glued along their faces,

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
`X`, of the cylinder over `F₁` and of the bounding 3-manifold of `g`.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: a recognition principle, as `BordismB.IsGluing`; the bounding 3-manifolds of `f` and `g` are glued to each other along the bounding surfaces of `A` and `B` through the cylinders over them, which fill the sides of `X`; `C` has the orientations of `X` and of that of `f`, the opposite of that of `g`. -/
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

/-- A representative of a 2-morphism of the componentwise-signature bordism bicategory from `f`
to `g`: an oriented 3-dimensional bordism with corners `X` from the surface of `f` to the
surface of `g`, a closed-up 3-manifold `X̂` of `X` (`BordismB.CSig.IsClosedUpBordism`: `X` with
the bounding 3-manifolds of `f` and, reversed, of `g`, and the cylinders over the bounding
surfaces of the two ends), and a **componentwise bounding 4-manifold** of `X̂`: a compact
oriented 4-manifold with boundary `X̂` each of whose connected components contains exactly one
connected component of `X̂`.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-modular-categories-bordism p.2
Convention: a representative carries one bounding 4-manifold; 2-morphisms are classes under diffeomorphism and bordism of the 4-manifolds (`BordismB.CSig.TwoClass`); the 4-manifolds of the components form one, each component of which contains one component of `X̂`; its boundary, outward normal first, is `X̂`. -/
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
  /-- Every component of the bounding 4-manifold contains exactly one component of the
  closed-up 3-manifold. -/
  componentwise : IsComponentwise fun p : closed.carrier =>
    bounding.collar (Manifold.halfLineMk 0, p)

/-- Two representatives `x`, `y` of 2-morphisms from `f` to `g` are **equivalent** when

* there is an orientation-preserving diffeomorphism `ψ` between their 3-dimensional bordisms
  which agrees with the four collars near the boundary, as in `BordismB.TwoBordism.Equiv`;
* there is an orientation-preserving diffeomorphism `φ` between their closed-up 3-manifolds
  which is `ψ` on the bordisms and the identity on the four other pieces;
* the two bounding 4-manifolds are cobordant along `φ` (`BordismB.Bounding.IsCobordant`): the
  closed 4-manifold made of one and of the other reversed bounds a compact oriented
  5-manifold, component by component.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: the datum is a 4-manifold for each component of `X̂`, so two data are compared component by component: for each component, `W ∪ −W'` bounds a compact oriented 5-manifold, and the signature of each component is recorded (csig). Diffeomorphisms fix the boundary as in `BordismB.TwoBordism.Equiv`. -/
def TwoHom.Equiv {f g : Hom A B} (x y : TwoHom f g) : Prop :=
  ∃ (ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier)
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.closed.carrier),
    (x.bordism.orientation.Preserves y.bordism.orientation ψ ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.sourceCollar p) = y.bordism.sourceCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × g.bordism.carrier, p.1.1 0 < ε →
          ψ (x.bordism.targetCollar p) = y.bordism.targetCollar p) ∧
        (∀ p : EuclideanHalfSpace 1 × (cylinder A.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.inCollar p) = y.bordism.inCollar p) ∧
        ∀ p : EuclideanHalfSpace 1 × (cylinder B.manifold).carrier, p.1.1 0 < ε →
          ψ (x.bordism.outCollar p) = y.bordism.outCollar p) ∧
    (x.closed.orientation.Preserves y.closed.orientation φ ∧
      (∀ p, φ (x.inclBordism p) = y.inclBordism (ψ p)) ∧
      (∀ p, φ (x.inclSource p) = y.inclSource p) ∧ (∀ p, φ (x.inclIn p) = y.inclIn p) ∧
      (∀ p, φ (x.inclOut p) = y.inclOut p) ∧ ∀ p, φ (x.inclTarget p) = y.inclTarget p) ∧
    x.bounding.IsCobordant y.bounding φ

/-- The 2-morphisms of the componentwise-signature bordism bicategory from `f` to `g`: the
classes of the representatives `BordismB.CSig.TwoHom f g`, oriented 3-dimensional bordisms with
a componentwise bounding 4-manifold, under the equivalence relation generated by
`BordismB.CSig.TwoHom.Equiv`.  Two representatives have the same class when they are joined by
a chain of orientation-preserving diffeomorphisms which fix the boundary and the bounding
manifolds of the lower cells, the bounding 4-manifolds being bordant at each step.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: bdsv-extended-3d-bordism-modular-objects p.7
Convention: the quotient by the equivalence relation generated by the relation, so that no proof that the relation is reflexive, symmetric and transitive is needed to form it. -/
def TwoClass (f g : Hom A B) : Type 1 :=
  Quot (TwoHom.Equiv (f := f) (g := g))

/-- The class of a representative of a 2-morphism. -/
def TwoClass.mk {f g : Hom A B} (x : TwoHom f g) : TwoClass f g :=
  Quot.mk _ x

end CSig

end BordismB

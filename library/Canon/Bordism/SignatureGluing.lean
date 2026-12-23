/-
Gluings of oriented surfaces and of 3-dimensional bordisms together with their bounding
manifolds; the compositions of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.Bicategory
import Canon.Bordism.Signature
import Canon.Bordism.SignatureGluing.Piece
import Canon.Manifold.Signature
import Canon.Lemmas.Bordism.SignatureClass
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Gluing bordisms with bounding manifolds

A cell of the componentwise-signature bordism bicategory is a manifold given with one that it
bounds, and both are glued in a composite.  Two surfaces with a common end are glued along
it, and their bounding 3-manifolds are glued along the bounding surface of that end.  Two
3-dimensional bordisms are glued along a common surface, or along a common side, and their
bounding 4-manifolds are glued along the bounding 3-manifold of that surface, or along the
cylinder over the bounding surface of the end under that side.

The pieces along which bounding manifolds are glued have a boundary, so the gluing has a crease
along it; `BordismB.IsPieceGluing` recognises such a gluing and asks nothing of the smooth
structure at the crease.

## Main definitions

* `BordismB.Bounding.HasZeroSignature W`: every connected component of the bounding
  4-manifold `W` has signature zero.
* `BordismB.CSig.Hom.IsGluing f g h a₁ a₂ k₁ k₂`: the 1-morphism `h` is `f` and `g` glued.
* `BordismB.CSig.Hom.IsProductOver h Φ`: the 1-morphism `h` is a product `[0, 1] × A`, with its
  bounding 3-manifold the product over the bounding surface of `A`.
* `BordismB.CSig.TwoHom.IsVerticalGluing x y z`,
  `BordismB.CSig.TwoHom.IsHorizontalGluing x y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂`: the representative
  `z` of a 2-morphism is `x` and `y` glued along a surface, respectively along a side.
* `BordismB.CSig.TwoClass.bordismClass c`: the class of 3-dimensional bordisms under a
  2-morphism.
* `BordismB.CSig.TwoClass.IsVComp a b c`, `BordismB.CSig.TwoClass.IsHComp`: the two gluings,
  for classes.
* `BordismB.CSig.TwoClass.HasZeroSignature c`: the 2-morphism `c` has signature weight zero.
* `BordismB.CSig.BicategoryCells C obj hom hom₂ cells`: the cells of the bicategory `C` are,
  bijectively, the manifolds with bounding manifolds, its composites carry gluings, its
  identities carry products, and its associators and unitors have signature weight zero.
-/

open scoped Manifold ContDiff
open Set Function CategoryTheory Bicategory

noncomputable section

namespace BordismB

section ZeroSignature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}

/-- Every connected component of the bounding manifold `W`, a manifold of dimension 4, has
signature zero: each subset of `W` which is open and closed, with the restricted orientation,
has signature `0` (`Manifold.IsSignature`).  The open and closed subsets of `W` are the unions
of connected components of `W`. -/
def Bounding.HasZeroSignature (W : Bounding I P o) : Prop :=
  ∀ U : TopologicalSpace.Opens W.carrier, IsClosed (U : Set W.carrier) →
    Manifold.IsSignature 1 (W.orientation.restrictOpens U) 0

end ZeroSignature

namespace CSig

variable {A B C : Obj}

/-- The inclusion of the closed-up surface of a 1-morphism `h` as the boundary of its bounding
3-manifold. -/
def Hom.boundaryIncl (h : Hom A B) (p : h.closed.carrier) : h.bounding.carrier :=
  h.bounding.targetCollar (Manifold.halfLineMk 0, p)

/-- The collar, in the bounding 3-manifold of a 1-morphism `h` from `A` to `B`, of the bounding
surface of `A`: the collar of the boundary at the points of that surface. -/
def Hom.collarIn (h : Hom A B) (p : EuclideanHalfSpace 1 × A.bounding.carrier) :
    h.bounding.carrier :=
  h.bounding.targetCollar (p.1, h.inclIn p.2)

/-- The collar, in the bounding 3-manifold of a 1-morphism `h` from `A` to `B`, of the bounding
surface of `B`: the collar of the boundary at the points of that surface. -/
def Hom.collarOut (h : Hom A B) (p : EuclideanHalfSpace 1 × B.bounding.carrier) :
    h.bounding.carrier :=
  h.bounding.targetCollar (p.1, h.inclOut p.2)

/-- The 1-morphism `h` from `A` to `C`, with the maps `a₁`, `a₂` of surfaces and `k₁`, `k₂` of
bounding 3-manifolds, is a **gluing** of the 1-morphism `f` from `A` to `B` and the 1-morphism
`g` from `B` to `C`:

* the surface of `h` is a gluing of the surfaces of `f` and `g` along the 1-manifold of `B`
  (`BordismB.IsGluing`);
* the bounding 3-manifold of `h` is a gluing of the bounding 3-manifolds of `f` and `g` along
  the bounding surface of `B`, which lies in the boundary of both (`BordismB.IsPieceGluing`);
* the boundary of the glued 3-manifold is the closed-up surface of `h`: the bounding surface of
  `A` and the surface of `f` lie in the boundary of the bounding 3-manifold of `h` as they lie
  in that of `f`, followed by `k₁`, and the surface of `g` and the bounding surface of `C` as
  they lie in that of `g`, followed by `k₂`. -/
def Hom.IsGluing (f : Hom A B) (g : Hom B C) (h : Hom A C)
    (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) : Prop :=
  BordismB.IsGluing f.bordism g.bordism h.bordism a₁ a₂ ∧
  IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) f.collarOut g.collarIn
    f.bounding.orientation g.bounding.orientation h.bounding.orientation k₁ k₂ ∧
  (∀ p, h.boundaryIncl (h.inclIn p) = k₁ (f.boundaryIncl (f.inclIn p))) ∧
  (∀ p, h.boundaryIncl (h.inclBordism (a₁ p)) = k₁ (f.boundaryIncl (f.inclBordism p))) ∧
  (∀ p, h.boundaryIncl (h.inclBordism (a₂ p)) = k₂ (g.boundaryIncl (g.inclBordism p))) ∧
  ∀ p, h.boundaryIncl (h.inclOut p) = k₂ (g.boundaryIncl (g.inclOut p))

/-- The 1-morphism `h` from `A` to `B` is a **product** `[0, 1] × A` whose outgoing end is read
through the map `Φ` from the bounding surface of `A` to the bounding surface of `B`:

* its surface is the product `[0, 1] × Y` over the 1-manifold `Y` of `A`, through a
  diffeomorphism `c`, with the outgoing end read through a map `φ` (`BordismB.IsProduct`);
* its bounding 3-manifold is the product `[0, 1] × F` over the bounding surface `F` of `A`,
  through a homeomorphism `e` which is a local diffeomorphism away from the corners
  `{0, 1} × ∂F`;
* the boundary of the product is the closed-up surface of `h`: the point `(0, p)` is the point
  `p` of the bounding surface of `A`, the point `(1, p)` is the point `Φ p` of the bounding
  surface of `B`, and the point `(u, y)` with `y` on the boundary `Y` of `F` is the point
  `c (u, y)` of the surface. -/
def Hom.IsProductOver (h : Hom A B) (Φ : A.bounding.carrier → B.bounding.carrier) : Prop :=
  ∃ (φ : A.manifold.carrier → B.manifold.carrier)
    (c : (Set.Icc (0 : ℝ) 1 × A.manifold.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
      h.bordism.carrier)
    (e : Set.Icc (0 : ℝ) 1 × A.bounding.carrier ≃ₜ h.bounding.carrier),
    IsProduct h.bordism φ c ∧
    (∀ q : Set.Icc (0 : ℝ) 1 × A.bounding.carrier,
      (q.1 ≠ 0 ∧ q.1 ≠ 1) ∨ q.2 ∉ (𝓡∂ (1 + 1)).boundary A.bounding.carrier →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ e q) ∧
    (∀ p, e (0, p) = h.boundaryIncl (h.inclIn p)) ∧
    (∀ p, e (1, p) = h.boundaryIncl (h.inclOut (Φ p))) ∧
    ∀ (u : Set.Icc (0 : ℝ) 1) (y : A.manifold.carrier),
      e (u, A.bounding.outEnd y) = h.boundaryIncl (h.inclBordism (c (u, y)))

namespace TwoHom

variable {f g h : Hom A B}

/-- The inclusion of the closed-up 3-manifold of a representative `x` of a 2-morphism as the
boundary of its bounding 4-manifold. -/
def boundaryIncl (x : TwoHom f g) (p : x.closed.carrier) : x.bounding.carrier :=
  x.bounding.collar (Manifold.halfLineMk 0, p)

/-- The collar, in the bounding 4-manifold of `x`, of the bounding 3-manifold of the source. -/
def collarSource (x : TwoHom f g) (p : EuclideanHalfSpace 1 × f.bounding.carrier) :
    x.bounding.carrier :=
  x.bounding.collar (p.1, x.inclSource p.2)

/-- The collar, in the bounding 4-manifold of `x`, of the bounding 3-manifold of the target. -/
def collarTarget (x : TwoHom f g) (p : EuclideanHalfSpace 1 × g.bounding.carrier) :
    x.bounding.carrier :=
  x.bounding.collar (p.1, x.inclTarget p.2)

/-- The collar, in the bounding 4-manifold of `x`, of the cylinder over the bounding surface of
`A`. -/
def collarIn (x : TwoHom f g)
    (p : EuclideanHalfSpace 1 × (TwoBordism.cylinder A.bounding).carrier) : x.bounding.carrier :=
  x.bounding.collar (p.1, x.inclIn p.2)

/-- The collar, in the bounding 4-manifold of `x`, of the cylinder over the bounding surface of
`B`. -/
def collarOut (x : TwoHom f g)
    (p : EuclideanHalfSpace 1 × (TwoBordism.cylinder B.bounding).carrier) : x.bounding.carrier :=
  x.bounding.collar (p.1, x.inclOut p.2)

/-- The representative `z` of a 2-morphism from `f` to `h` is a **vertical gluing** of the
representatives `x`, from `f` to `g`, and `y`, from `g` to `h`: there are maps `j₁`, `j₂` of
bordisms and `i₁`, `i₂` of bounding 4-manifolds such that

* the bordism of `z` is a vertical gluing of the bordisms of `x` and `y` along the surface of
  `g` (`BordismB.TwoBordism.IsVerticalGluing`);
* the bounding 4-manifold of `z` is a gluing of the bounding 4-manifolds of `x` and `y` along
  the bounding 3-manifold of `g`, which lies in the boundary of both
  (`BordismB.IsPieceGluing`);
* the boundary of the glued 4-manifold is the closed-up 3-manifold of `z`: the bounding
  3-manifold of `f` and the bordism of `x` lie in the boundary of the bounding 4-manifold of
  `z` as they lie in that of `x`, followed by `i₁`, the bordism of `y` and the bounding
  3-manifold of `h` as they lie in that of `y`, followed by `i₂`, and the cylinders
  `[0, 1] × F` over the bounding surfaces of `A` and `B` in the closed-up 3-manifolds of `x`
  and of `y` are stacked: for two maps `κ₁`, `κ₂` of the segment `[0, 1]` to itself, the point
  `(u, p)` of the cylinder of `x` is the point `(κ₁ u, p)` of the cylinder of `z`, and the
  point `(u, p)` of the cylinder of `y` is the point `(κ₂ u, p)`. -/
def IsVerticalGluing (x : TwoHom f g) (y : TwoHom g h) (z : TwoHom f h) : Prop :=
  ∃ (j₁ : x.bordism.carrier → z.bordism.carrier) (j₂ : y.bordism.carrier → z.bordism.carrier)
    (i₁ : x.bounding.carrier → z.bounding.carrier) (i₂ : y.bounding.carrier → z.bounding.carrier)
    (κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
    TwoBordism.IsVerticalGluing x.bordism y.bordism z.bordism j₁ j₂ ∧
    IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarTarget y.collarSource x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i₁ i₂ ∧
    (∀ p, z.boundaryIncl (z.inclSource p) = i₁ (x.boundaryIncl (x.inclSource p))) ∧
    (∀ p, z.boundaryIncl (z.inclTarget p) = i₂ (y.boundaryIncl (y.inclTarget p))) ∧
    (∀ p, z.boundaryIncl (z.inclBordism (j₁ p)) = i₁ (x.boundaryIncl (x.inclBordism p))) ∧
    (∀ p, z.boundaryIncl (z.inclBordism (j₂ p)) = i₂ (y.boundaryIncl (y.inclBordism p))) ∧
    (∀ (u : Set.Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      z.boundaryIncl (z.inclIn (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclIn (u, p))) ∧
        z.boundaryIncl (z.inclIn (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclIn (u, p)))) ∧
    ∀ (u : Set.Icc (0 : ℝ) 1) (p : B.bounding.carrier),
      z.boundaryIncl (z.inclOut (κ₁ u, p)) = i₁ (x.boundaryIncl (x.inclOut (u, p))) ∧
        z.boundaryIncl (z.inclOut (κ₂ u, p)) = i₂ (y.boundaryIncl (y.inclOut (u, p)))

/-- The representative `z` of a 2-morphism from `h` to `h'`, 1-morphisms from `A` to `C`, is a
**horizontal gluing** of the representatives `x`, from `f` to `f'` between `A` and `B`, and
`y`, from `g` to `g'` between `B` and `C`, where `h` is a gluing of `f` and `g` by the maps
`a₁`, `a₂`, `k₁`, `k₂` and `h'` is a gluing of `f'` and `g'` by the maps `b₁`, `b₂`, `l₁`,
`l₂` (`BordismB.CSig.Hom.IsGluing`): there are maps `j`, `j'` of bordisms and `i`, `i'` of
bounding 4-manifolds such that

* the bordism of `z` is a horizontal gluing of the bordisms of `x` and `y` along the side over
  the 1-manifold of `B` (`BordismB.TwoBordism.IsHorizontalGluing`);
* the bounding 4-manifold of `z` is a gluing of the bounding 4-manifolds of `x` and `y` along
  the cylinder over the bounding surface of `B`, which lies in the boundary of both
  (`BordismB.IsPieceGluing`);
* the boundary of the glued 4-manifold is the closed-up 3-manifold of `z`: the bounding
  3-manifolds of `f` and `f'`, the bordism of `x` and the cylinder over the bounding surface
  of `A` lie in the boundary of the bounding 4-manifold of `z` as they lie in that of `x`,
  followed by `i`, and the bounding 3-manifolds of `g` and `g'`, the bordism of `y` and the
  cylinder over the bounding surface of `C` as they lie in that of `y`, followed by `i'`. -/
def IsHorizontalGluing {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C} (x : TwoHom f f')
    (y : TwoHom g g') (z : TwoHom h h')
    (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
    (b₁ : f'.bordism.carrier → h'.bordism.carrier) (b₂ : g'.bordism.carrier → h'.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) : Prop :=
  ∃ (j : x.bordism.carrier → z.bordism.carrier) (j' : y.bordism.carrier → z.bordism.carrier)
    (i : x.bounding.carrier → z.bounding.carrier) (i' : y.bounding.carrier → z.bounding.carrier),
    TwoBordism.IsHorizontalGluing x.bordism y.bordism z.bordism a₁ a₂ b₁ b₂ j j' ∧
    IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))
      x.collarOut y.collarIn x.bounding.orientation y.bounding.orientation
      z.bounding.orientation i i' ∧
    (∀ p, z.boundaryIncl (z.inclSource (k₁ p)) = i (x.boundaryIncl (x.inclSource p))) ∧
    (∀ p, z.boundaryIncl (z.inclSource (k₂ p)) = i' (y.boundaryIncl (y.inclSource p))) ∧
    (∀ p, z.boundaryIncl (z.inclTarget (l₁ p)) = i (x.boundaryIncl (x.inclTarget p))) ∧
    (∀ p, z.boundaryIncl (z.inclTarget (l₂ p)) = i' (y.boundaryIncl (y.inclTarget p))) ∧
    (∀ p, z.boundaryIncl (z.inclBordism (j p)) = i (x.boundaryIncl (x.inclBordism p))) ∧
    (∀ p, z.boundaryIncl (z.inclBordism (j' p)) = i' (y.boundaryIncl (y.inclBordism p))) ∧
    (∀ p, z.boundaryIncl (z.inclIn p) = i (x.boundaryIncl (x.inclIn p))) ∧
    ∀ p, z.boundaryIncl (z.inclOut p) = i' (y.boundaryIncl (y.inclOut p))

end TwoHom

namespace TwoClass

variable {f g h : Hom A B}

/-- The class of oriented 3-dimensional bordisms under a 2-morphism: the class of the bordism of
any of its representatives, the bounding 4-manifold being forgotten. -/
def bordismClass (c : TwoClass f g) : TwoBordism.Class f.bordism g.bordism :=
  Quot.lift (fun x : TwoHom f g => TwoBordism.Class.mk x.bordism)
    (fun _ _ hxy => TwoBordism.Class.mk_eq_mk_iff.2 hxy.bordism_equiv) c

/-- The 2-morphism `c` is a vertical composite of the 2-morphisms `a` and `b`: some
representative of `c` is a vertical gluing of a representative of `a` and a representative of
`b`. -/
def IsVComp (a : TwoClass f g) (b : TwoClass g h) (c : TwoClass f h) : Prop :=
  ∃ (x : TwoHom f g) (y : TwoHom g h) (z : TwoHom f h),
    mk x = a ∧ mk y = b ∧ mk z = c ∧ x.IsVerticalGluing y z

/-- The 2-morphism `c` is a horizontal composite of the 2-morphisms `a` and `b`, for the
presentations of its source and of its target as gluings by the given maps: some representative
of `c` is a horizontal gluing of a representative of `a` and a representative of `b`. -/
def IsHComp {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
    (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
    (b₁ : f'.bordism.carrier → h'.bordism.carrier) (b₂ : g'.bordism.carrier → h'.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier)
    (a : TwoClass f f') (b : TwoClass g g') (c : TwoClass h h') : Prop :=
  ∃ (x : TwoHom f f') (y : TwoHom g g') (z : TwoHom h h'),
    mk x = a ∧ mk y = b ∧ mk z = c ∧ x.IsHorizontalGluing y z a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂

/-- The 2-morphism `c` has **signature weight zero**: it has a representative every connected
component of whose bounding 4-manifold has signature zero (`BordismB.Bounding.HasZeroSignature`).
For a closed connected 3-manifold, seen as a 2-morphism between empty surfaces, this says that
the 3-manifold is given with a connected bounding 4-manifold of signature `0`. The weight may be
read off from any representative (`BordismB.CSig.TwoClass.hasZeroSignature_mk_iff`). Exactly one
2-morphism over each class has weight zero (`BordismB.CSig.existsUnique_hasZeroSignature`).

See more: standard textbooks
Convention: the weight of a 3-dimensional bordism with a bounding 4-manifold is the signature of that 4-manifold, one integer for each connected component; bordant bounding 4-manifolds have the same signatures, so the weight belongs to the class, and it is asked here of one representative. -/
def HasZeroSignature (c : TwoClass f g) : Prop :=
  ∃ x : TwoHom f g, mk x = c ∧ x.bounding.HasZeroSignature

end TwoClass

/-- The bicategory `C` is a componentwise-signature bordism bicategory.  The bijection `obj`
takes its objects to the closed oriented 1-manifolds with a componentwise bounding surface, `hom`
takes the 1-cells `a ⟶ b` to the oriented surfaces from `obj a` to `obj b` with a componentwise
bounding 3-manifold, and `hom₂` takes the 2-cells `f ⟶ g` to the classes of oriented 3-dimensional
bordisms from `hom f` to `hom g` with a componentwise bounding 4-manifold.  Without the bounding
manifolds this is an oriented bordism bicategory, by `cells`.  One exists, and any two are
equivalent (`FurtherNotions.SignatureBicategory.exists_bicategoryCells`).

Convention: gluing needs choices: `C` is described by bijections and laws; one exists, any two are equivalent; 1-cells compose diagrammatically; a 2-morphism is determined by bordism class and signatures, so identities, associators and unitors, with product 4-manifolds, are named by class and signature zero. 

For inclusions `boundInl f g` and `boundInr f g` of the bounding 3-manifolds of `f` and of `g` in
that of `f ≫ g`:

* the 1-morphism of `f ≫ g` is a gluing of those of `f` and `g`, the bounding 3-manifolds being
  glued along the bounding surface of the middle object (`BordismB.CSig.Hom.IsGluing`);
* the 1-morphism of an identity is a product `[0, 1] × A`, with bounding 3-manifold `[0, 1] × F`
  for the bounding surface `F` of `A`;
* `η ≫ θ` and `(η ▷ g) ≫ (f' ◁ θ)` carry a vertical and a horizontal composite of the classes of
  `η` and `θ`, the bounding 4-manifolds being glued along the bounding 3-manifold of the middle
  1-cell, respectively along the cylinder over the bounding surface of the middle object;
* identity 2-cells, associators and unitors have signature weight zero.

Signature weight zero names the bordisms whose bounding 4-manifold is a product with the segment
(`BordismB.CSig.TwoClass.mk_eq_iff_of_homeomorph_prod`).

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: standard textbooks -/
structure BicategoryCells (C : Type 1) [Bicategory.{1, 1} C] (obj : C ≃ Obj)
    (hom : ∀ {a b : C}, (a ⟶ b) ≃ Hom (obj a) (obj b))
    (hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ TwoClass (hom f) (hom g))
    (cells : BordismB.BicategoryCells 1 C (fun a => (obj a).manifold) (fun f => (hom f).bordism)
      (fun η => (hom₂ η).bordismClass)) where
  /-- The inclusion of the bounding 3-manifold of `f` in that of `f ≫ g`. -/
  boundInl : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
    (hom f).bounding.carrier → (hom (f ≫ g)).bounding.carrier
  /-- The inclusion of the bounding 3-manifold of `g` in that of `f ≫ g`. -/
  boundInr : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
    (hom g).bounding.carrier → (hom (f ≫ g)).bounding.carrier
  isGluing : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
    (hom f).IsGluing (hom g) (hom (f ≫ g)) (cells.inl f g) (cells.inr f g) (boundInl f g)
      (boundInr f g)
  hom_id : ∀ a : C, (hom (𝟙 a)).IsProductOver id
  hom₂_id : ∀ {a b : C} (f : a ⟶ b), (hom₂ (𝟙 f)).HasZeroSignature
  isVComp : ∀ {a b : C} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
    (hom₂ η).IsVComp (hom₂ θ) (hom₂ (η ≫ θ))
  isHComp : ∀ {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g'),
    TwoClass.IsHComp (cells.inl f g) (cells.inr f g) (cells.inl f' g') (cells.inr f' g')
      (boundInl f g) (boundInr f g) (boundInl f' g') (boundInr f' g') (hom₂ η) (hom₂ θ)
      (hom₂ ((η ▷ g) ≫ (f' ◁ θ)))
  associator : ∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    (hom₂ (α_ f g h).hom).HasZeroSignature
  leftUnitor : ∀ {a b : C} (f : a ⟶ b), (hom₂ (λ_ f).hom).HasZeroSignature
  rightUnitor : ∀ {a b : C} (f : a ⟶ b), (hom₂ (ρ_ f).hom).HasZeroSignature

end CSig

end BordismB

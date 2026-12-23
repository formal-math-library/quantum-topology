/-
The componentwise-signature bordism bicategory, as a structure on a symmetric monoidal
bicategory.
-/
import Canon.Bordism.Bicategory
import Canon.Bordism.SignatureGluing

/-!
# The componentwise-signature bordism bicategory

The symmetric monoidal bicategory of Bartlett, Douglas, Schommer-Pries and Vicary whose objects
are the closed oriented 1-manifolds, whose 1-cells are the oriented surfaces between them and
whose 2-cells are the classes of oriented 3-dimensional bordisms with corners between those,
every manifold carrying a componentwise bounding manifold of one dimension more
(`BordismB.CSig.Obj`, `BordismB.CSig.Hom`, `BordismB.CSig.TwoClass`).

The surfaces and the bordisms are composed as in the oriented bordism bicategory, but the bounding
3-manifold of a composite of two surfaces depends on a further choice of gluing.  So the bicategory
is characterised, for every system of choices at once: it is a symmetric monoidal bicategory with
three bijections, from its cells onto the manifolds with their bounding manifolds, such that:
forgetting the bounding manifolds is a strict symmetric monoidal homomorphism to the oriented
bordism bicategory `BordismB.BordismBicat 1`, which is built by gluing (`BordismB.MonoidalCells`);
its compositions glue the bounding manifolds (`BordismB.CSig.BicategoryCells`); and the bounding
manifolds of tensor products and of the structure cells are the canonical ones.  Every system of
choices gives such a bicategory, and any two of them are equivalent as symmetric monoidal
bicategories.

## Main definitions

* `BordismB.IsDisjointUnion I oA oB oX j₁ j₂`: the maps `j₁ : A → X` and `j₂ : B → X` present
  the oriented manifold `X` as the disjoint union of `A` and `B`.
* `BordismB.CSig.Obj.IsDisjointUnion A B C s₁ s₂`, `BordismB.CSig.Hom.IsDisjointUnion f g h …`:
  the object `C`, the 1-morphism `h`, is the disjoint union of two others.
* `BordismB.CSig.TwoHom.IsDisjointUnion x y z …`: the representative `z` of a 2-morphism is the
  disjoint union of `x` and `y`; `BordismB.CSig.TwoClass.IsDisjointUnion` is the same for
  classes.
* `BordismB.IsSummandSwap`, `BordismB.IsSummandMatch`: the canonical maps between disjoint
  unions, which exchange two summands or match three.
* `BordismB.CSig.IsTensorUnion`, `BordismB.CSig.HasProductCells`,
  `BordismB.CSig.HasZeroWeightCells`: the laws of the bicategory on the tensor product and on
  the structure cells.
* `Bordism.ComponentwiseSignatureBordismBicategory`: a symmetric monoidal bicategory whose
  objects, 1-cells and 2-cells are, bijectively, the closed oriented 1-manifolds, the oriented
  surfaces and the classes of oriented 3-dimensional bordisms, with their bounding manifolds,
  whose compositions are gluings, whose tensor product is the disjoint union and whose
  structure cells are the canonical ones.
-/

open CategoryTheory Bicategory Set Function

open scoped Manifold ContDiff CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismB

section DisjointUnion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The oriented manifold `X`, with the maps `j₁ : A → X` and `j₂ : B → X`, is the disjoint
union of the oriented manifolds `A` and `B`: the two maps are injective orientation-preserving
local diffeomorphisms, and every point of `X` lies in the image of exactly one of them.  So
`j₁` and `j₂` are diffeomorphisms onto two complementary open and closed parts of `X`. -/
def IsDisjointUnion (I : ModelWithCorners ℝ E H) [IsManifold I 1 A] [IsManifold I 1 B]
    [IsManifold I 1 X] (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B)
    (oX : Manifold.Orientation I X) (j₁ : A → X) (j₂ : B → X) : Prop :=
  (Injective j₁ ∧ Injective j₂) ∧ IsCompl (range j₁) (range j₂) ∧
  (IsLocalDiffeomorph I I ∞ j₁ ∧ oA.Preserves oX j₁) ∧
  IsLocalDiffeomorph I I ∞ j₂ ∧ oB.Preserves oX j₂

end DisjointUnion

namespace CSig

variable {A B C : Obj}

/-- The object `C` is the **disjoint union** of the objects `A` and `B`, for the inclusions
`s₁` and `s₂` of the bounding surfaces of `A` and of `B` in that of `C`: the bounding surface
of `C` is the disjoint union of the bounding surfaces of `A` and of `B`
(`BordismB.IsDisjointUnion`), the points of the 1-manifold of `C` are those of the 1-manifold
of `A` and those of the 1-manifold of `B`, and the inclusions carry the collar of the boundary
of each bounding surface to the matching part of the collar of the boundary of the bounding
surface of `C`, at every half-line coordinate. -/
def Obj.IsDisjointUnion (A B C : Obj) (s₁ : A.bounding.carrier → C.bounding.carrier)
    (s₂ : B.bounding.carrier → C.bounding.carrier) : Prop :=
  BordismB.IsDisjointUnion (𝓡∂ (1 + 1)) A.bounding.orientation B.bounding.orientation
      C.bounding.orientation s₁ s₂ ∧
    ∃ (ι₁ : A.manifold.carrier → C.manifold.carrier)
      (ι₂ : B.manifold.carrier → C.manifold.carrier),
      HEq ι₁ (Sum.inl : A.manifold.carrier → A.manifold.carrier ⊕ B.manifold.carrier) ∧
      HEq ι₂ (Sum.inr : B.manifold.carrier → A.manifold.carrier ⊕ B.manifold.carrier) ∧
      (∀ t x, C.bounding.outCollar (t, ι₁ x) = s₁ (A.bounding.outCollar (t, x))) ∧
      ∀ t y, C.bounding.outCollar (t, ι₂ y) = s₂ (B.bounding.outCollar (t, y))

/-- The 1-morphism `h`, from `A''` to `B''`, is the **disjoint union** of the 1-morphisms `f`,
from `A` to `B`, and `g`, from `A'` to `B'`.  So `h` is `f.sum g`, up to diffeomorphism
(`BordismB.CSig.Hom.isDisjointUnion_iff`).  Given are the inclusions of the manifolds of `f` and of
`g` in those of `h`: `s₁`, `s₂` of the bounding surfaces of the sources, `t₁`, `t₂` of those of the
targets, `j₁`, `j₂` of the surfaces and `k₁`, `k₂` of the bounding 3-manifolds.  Each of the four
manifolds of `h` is the disjoint union of those of `f` and of `g` by these inclusions
(`BordismB.IsDisjointUnion`), and the boundary identifications are those of `f` and of `g`:

* over each of the three pieces of the closed-up surfaces, the collar of the bounding 3-manifold
  of `h` is that of `f`, followed by `k₁`, and that of `g`, followed by `k₂`; so the three pieces
  lie in the boundary as they do for `f` and `g`;
* the collar of each end of the surface of `h` is that of `f`, followed by `j₁`, over the points
  of the 1-manifold which lie over the end of `f` in the bounding surfaces, and that of `g`,
  followed by `j₂`, over the others.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: standard textbooks
See more: standard textbooks
Convention: a recognition principle: the disjoint union of two 1-morphisms is determined up to a unique diffeomorphism compatible with the inclusions; the 1-manifolds of the ends are the boundaries of the bounding surfaces, so that they are disjoint unions as well. -/
def Hom.IsDisjointUnion {A' B' A'' B'' : Obj} (f : Hom A B) (g : Hom A' B') (h : Hom A'' B'')
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (j₁ : f.bordism.carrier → h.bordism.carrier) (j₂ : g.bordism.carrier → h.bordism.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier)
    (k₂ : g.bounding.carrier → h.bounding.carrier) : Prop :=
  (BordismB.IsDisjointUnion (𝓡∂ (1 + 1)) A.bounding.orientation A'.bounding.orientation
      A''.bounding.orientation s₁ s₂ ∧
    BordismB.IsDisjointUnion (𝓡∂ (1 + 1)) B.bounding.orientation B'.bounding.orientation
      B''.bounding.orientation t₁ t₂) ∧
    BordismB.IsDisjointUnion (𝓡∂ (1 + 1)) f.bordism.orientation g.bordism.orientation
      h.bordism.orientation j₁ j₂ ∧
    BordismB.IsDisjointUnion ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) f.bounding.orientation
      g.bounding.orientation h.bounding.orientation k₁ k₂ ∧
    (∀ t p, h.bounding.targetCollar (t, h.inclBordism (j₁ p)) =
      k₁ (f.bounding.targetCollar (t, f.inclBordism p))) ∧
    (∀ t q, h.bounding.targetCollar (t, h.inclBordism (j₂ q)) =
      k₂ (g.bounding.targetCollar (t, g.inclBordism q))) ∧
    (∀ t p, h.bounding.targetCollar (t, h.inclIn (s₁ p)) =
      k₁ (f.bounding.targetCollar (t, f.inclIn p))) ∧
    (∀ t q, h.bounding.targetCollar (t, h.inclIn (s₂ q)) =
      k₂ (g.bounding.targetCollar (t, g.inclIn q))) ∧
    (∀ t p, h.bounding.targetCollar (t, h.inclOut (t₁ p)) =
      k₁ (f.bounding.targetCollar (t, f.inclOut p))) ∧
    (∀ t q, h.bounding.targetCollar (t, h.inclOut (t₂ q)) =
      k₂ (g.bounding.targetCollar (t, g.inclOut q))) ∧
    ((∀ (t : EuclideanHalfSpace 1) (a : A.manifold.carrier) (c : A''.manifold.carrier),
        A''.bounding.outEnd c = s₁ (A.bounding.outEnd a) →
          h.bordism.inCollar (t, c) = j₁ (f.bordism.inCollar (t, a))) ∧
      ∀ (t : EuclideanHalfSpace 1) (a : A'.manifold.carrier) (c : A''.manifold.carrier),
        A''.bounding.outEnd c = s₂ (A'.bounding.outEnd a) →
          h.bordism.inCollar (t, c) = j₂ (g.bordism.inCollar (t, a))) ∧
    (∀ (t : EuclideanHalfSpace 1) (b : B.manifold.carrier) (c : B''.manifold.carrier),
      B''.bounding.outEnd c = t₁ (B.bounding.outEnd b) →
        h.bordism.outCollar (t, c) = j₁ (f.bordism.outCollar (t, b))) ∧
    ∀ (t : EuclideanHalfSpace 1) (b : B'.manifold.carrier) (c : B''.manifold.carrier),
      B''.bounding.outEnd c = t₂ (B'.bounding.outEnd b) →
        h.bordism.outCollar (t, c) = j₂ (g.bordism.outCollar (t, b))

/-- The representative `z` of a 2-morphism from `h` to `h'`, 1-morphisms from `A''` to `B''`,
is the **disjoint union** of the representatives `x`, from `f` to `f'` between `A` and `B`, and
`y`, from `g` to `g'` between `A'` and `B'`.  So `z` is `x.sum y`, up to diffeomorphism
(`BordismB.CSig.TwoHom.isDisjointUnion_iff`).  Given are the inclusions of the bounding surfaces of
the objects (`s₁`, `s₂` and `t₁`, `t₂`), of the bounding 3-manifolds (`k₁`, `k₂` in that of `h`,
`l₁`, `l₂` in that of `h'`), of the bordisms (`j₁`, `j₂`) and of the bounding 4-manifolds (`i₁`,
`i₂`).

* `h` is the disjoint union of `f` and `g`, and `h'` of `f'` and `g'`
  (`BordismB.CSig.Hom.IsDisjointUnion`).
* The bordism and the bounding 4-manifold of `z` are the disjoint unions of those of `x` and `y`
  (`BordismB.IsDisjointUnion`).
* The four collars of the bordism, and the collar of the bounding 4-manifold over each of the five
  pieces of the closed-up 3-manifold, are those of `x` over the part of `x` and those of `y` over
  the part of `y`; so these pieces lie in the boundary as they do for `x` and `y`.

See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: standard textbooks
See more: standard textbooks
Convention: a recognition principle: the disjoint union of two representatives is determined up to a unique diffeomorphism compatible with the inclusions; a point of the 1-manifold of `A''` lies over `A` when its image in the bounding surface is the image by `s₁` of a boundary point, and so on. -/
def TwoHom.IsDisjointUnion {A' B' A'' B'' : Obj} {f f' : Hom A B} {g g' : Hom A' B'}
    {h h' : Hom A'' B''} (x : TwoHom f f') (y : TwoHom g g') (z : TwoHom h h')
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier)
    (j₁ : x.bordism.carrier → z.bordism.carrier) (j₂ : y.bordism.carrier → z.bordism.carrier)
    (i₁ : x.bounding.carrier → z.bounding.carrier)
    (i₂ : y.bounding.carrier → z.bounding.carrier) : Prop :=
  (∃ (m₁ : f.bordism.carrier → h.bordism.carrier) (m₂ : g.bordism.carrier → h.bordism.carrier),
      f.IsDisjointUnion g h s₁ s₂ t₁ t₂ m₁ m₂ k₁ k₂ ∧
      (∀ u p, z.bordism.sourceCollar (u, m₁ p) = j₁ (x.bordism.sourceCollar (u, p))) ∧
      ∀ u q, z.bordism.sourceCollar (u, m₂ q) = j₂ (y.bordism.sourceCollar (u, q))) ∧
    (∃ (n₁ : f'.bordism.carrier → h'.bordism.carrier)
      (n₂ : g'.bordism.carrier → h'.bordism.carrier),
      f'.IsDisjointUnion g' h' s₁ s₂ t₁ t₂ n₁ n₂ l₁ l₂ ∧
      (∀ u p, z.bordism.targetCollar (u, n₁ p) = j₁ (x.bordism.targetCollar (u, p))) ∧
      ∀ u q, z.bordism.targetCollar (u, n₂ q) = j₂ (y.bordism.targetCollar (u, q))) ∧
    BordismB.IsDisjointUnion ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.bordism.orientation
      y.bordism.orientation z.bordism.orientation j₁ j₂ ∧
    (∀ (v : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (a : A.manifold.carrier)
      (c : A''.manifold.carrier), A''.bounding.outEnd c = s₁ (A.bounding.outEnd a) →
      z.bordism.inCollar (v, (u, c)) = j₁ (x.bordism.inCollar (v, (u, a)))) ∧
    (∀ (v : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (a : A'.manifold.carrier)
      (c : A''.manifold.carrier), A''.bounding.outEnd c = s₂ (A'.bounding.outEnd a) →
      z.bordism.inCollar (v, (u, c)) = j₂ (y.bordism.inCollar (v, (u, a)))) ∧
    (∀ (v : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (b : B.manifold.carrier)
      (c : B''.manifold.carrier), B''.bounding.outEnd c = t₁ (B.bounding.outEnd b) →
      z.bordism.outCollar (v, (u, c)) = j₁ (x.bordism.outCollar (v, (u, b)))) ∧
    (∀ (v : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (b : B'.manifold.carrier)
      (c : B''.manifold.carrier), B''.bounding.outEnd c = t₂ (B'.bounding.outEnd b) →
      z.bordism.outCollar (v, (u, c)) = j₂ (y.bordism.outCollar (v, (u, b)))) ∧
    BordismB.IsDisjointUnion ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) x.bounding.orientation
      y.bounding.orientation z.bounding.orientation i₁ i₂ ∧
    (∀ v p, z.bounding.collar (v, z.inclBordism (j₁ p)) =
      i₁ (x.bounding.collar (v, x.inclBordism p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclBordism (j₂ p)) =
      i₂ (y.bounding.collar (v, y.inclBordism p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclSource (k₁ p)) =
      i₁ (x.bounding.collar (v, x.inclSource p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclSource (k₂ p)) =
      i₂ (y.bounding.collar (v, y.inclSource p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclTarget (l₁ p)) =
      i₁ (x.bounding.collar (v, x.inclTarget p))) ∧
    (∀ v p, z.bounding.collar (v, z.inclTarget (l₂ p)) =
      i₂ (y.bounding.collar (v, y.inclTarget p))) ∧
    (∀ v (u : Set.Icc (0 : ℝ) 1) (p : A.bounding.carrier),
      z.bounding.collar (v, z.inclIn (u, s₁ p)) = i₁ (x.bounding.collar (v, x.inclIn (u, p)))) ∧
    (∀ v (u : Set.Icc (0 : ℝ) 1) (p : A'.bounding.carrier),
      z.bounding.collar (v, z.inclIn (u, s₂ p)) = i₂ (y.bounding.collar (v, y.inclIn (u, p)))) ∧
    (∀ v (u : Set.Icc (0 : ℝ) 1) (p : B.bounding.carrier),
      z.bounding.collar (v, z.inclOut (u, t₁ p)) = i₁ (x.bounding.collar (v, x.inclOut (u, p)))) ∧
    ∀ v (u : Set.Icc (0 : ℝ) 1) (p : B'.bounding.carrier),
      z.bounding.collar (v, z.inclOut (u, t₂ p)) = i₂ (y.bounding.collar (v, y.inclOut (u, p)))

/-- The 2-morphism `κ` is the **disjoint union** of the 2-morphisms `η` and `θ`, for the given
inclusions of the bounding manifolds of their ends: some representative of `κ` is the disjoint
union of a representative of `η` and a representative of `θ`
(`BordismB.CSig.TwoHom.IsDisjointUnion`). -/
def TwoClass.IsDisjointUnion {A' B' A'' B'' : Obj} {f f' : Hom A B} {g g' : Hom A' B'}
    {h h' : Hom A'' B''} (η : TwoClass f f') (θ : TwoClass g g') (κ : TwoClass h h')
    (s₁ : A.bounding.carrier → A''.bounding.carrier)
    (s₂ : A'.bounding.carrier → A''.bounding.carrier)
    (t₁ : B.bounding.carrier → B''.bounding.carrier)
    (t₂ : B'.bounding.carrier → B''.bounding.carrier)
    (k₁ : f.bounding.carrier → h.bounding.carrier) (k₂ : g.bounding.carrier → h.bounding.carrier)
    (l₁ : f'.bounding.carrier → h'.bounding.carrier)
    (l₂ : g'.bounding.carrier → h'.bounding.carrier) : Prop :=
  ∃ (x : TwoHom f f') (y : TwoHom g g') (z : TwoHom h h'),
    mk x = η ∧ mk y = θ ∧ mk z = κ ∧
    ∃ j₁ j₂ i₁ i₂, x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂

end CSig

/-- The map `Φ` **exchanges the summands**: `X` contains `P` by `i₁` and `Q` by `i₂`, `Y`
contains `Q` by `i₁'` and `P` by `i₂'`, and `Φ` carries each of `P` and `Q` to itself.  This is
the map `P ⊔ Q → Q ⊔ P` of two disjoint unions. -/
def IsSummandSwap {P Q X Y : Type} (i₁ : P → X) (i₂ : Q → X) (i₁' : Q → Y) (i₂' : P → Y)
    (Φ : X → Y) : Prop :=
  (∀ p, Φ (i₁ p) = i₂' p) ∧ ∀ q, Φ (i₂ q) = i₁' q

/-- The map `Φ` **matches the three summands** `P`, `Q`, `R` of `X` and of `Y`, included by
`i₁`, `i₂`, `i₃` and by `i₁'`, `i₂'`, `i₃'`: it carries each to itself.  This is the
reassociation of two disjoint unions of three manifolds. -/
def IsSummandMatch {P Q R X Y : Type} (i₁ : P → X) (i₂ : Q → X) (i₃ : R → X) (i₁' : P → Y)
    (i₂' : Q → Y) (i₃' : R → Y) (Φ : X → Y) : Prop :=
  (∀ p, Φ (i₁ p) = i₁' p) ∧ (∀ q, Φ (i₂ q) = i₂' q) ∧ ∀ r, Φ (i₃ r) = i₃' r

namespace CSig

universe w v u

/-- The tensor product of `M`, seen through `hom` and `hom₂`, is the **disjoint union**: the
1-morphism of `f ⊗ g` is the disjoint union of those of `f` and of `g`
(`BordismB.CSig.Hom.IsDisjointUnion`), by the inclusions `sumInl`, `sumInr` of the surfaces and
`boundTensorInl`, `boundTensorInr` of the bounding 3-manifolds, and the 2-morphism of `η ⊗ θ`
has a representative which is the disjoint union of a representative of `η` and a
representative of `θ` (`BordismB.CSig.TwoClass.IsDisjointUnion`). -/
def IsTensorUnion (M : SymMonBicat.{w, v, u}) (obj : M.carrier → Obj)
    (hom : ∀ {a b : M.carrier}, (a ⟶ b) → Hom (obj a) (obj b))
    (hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoClass (hom f) (hom g))
    (boundSumInl : ∀ a b : M.carrier,
      (obj a).bounding.carrier → (obj (M.monoidal.tensorObj a b)).bounding.carrier)
    (boundSumInr : ∀ a b : M.carrier,
      (obj b).bounding.carrier → (obj (M.monoidal.tensorObj a b)).bounding.carrier)
    (sumInl : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
      (hom f).bordism.carrier → (hom (M.monoidal.tensorHom f g)).bordism.carrier)
    (sumInr : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
      (hom g).bordism.carrier → (hom (M.monoidal.tensorHom f g)).bordism.carrier)
    (boundTensorInl : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
      (hom f).bounding.carrier → (hom (M.monoidal.tensorHom f g)).bounding.carrier)
    (boundTensorInr : ∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
      (hom g).bounding.carrier → (hom (M.monoidal.tensorHom f g)).bounding.carrier) : Prop :=
  (∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    (hom f).IsDisjointUnion (hom g) (hom (M.monoidal.tensorHom f g))
      (boundSumInl a b) (boundSumInr a b) (boundSumInl a' b') (boundSumInr a' b')
      (sumInl f g) (sumInr f g) (boundTensorInl f g) (boundTensorInr f g)) ∧
  ∀ {a a' b b' : M.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (η : f ⟶ f') (θ : g ⟶ g'),
    TwoClass.IsDisjointUnion (hom₂ η) (hom₂ θ)
      (hom₂ (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))))
      (boundSumInl a b) (boundSumInr a b) (boundSumInl a' b') (boundSumInr a' b')
      (boundTensorInl f g) (boundTensorInr f g) (boundTensorInl f' g') (boundTensorInr f' g')

/-- The 1-morphisms of the components of the associator, of the two unitors and of the symmetry
of `M`, and of their inverses, are **products** `[0, 1] × A`
(`BordismB.CSig.Hom.IsProductOver`), the bounding surface at the outgoing end being read through
a map which matches the summands. -/
def HasProductCells (M : SymMonBicat.{w, v, u}) (obj : M.carrier → Obj)
    (hom : ∀ {a b : M.carrier}, (a ⟶ b) → Hom (obj a) (obj b))
    (boundSumInl : ∀ a b : M.carrier,
      (obj a).bounding.carrier → (obj (M.monoidal.tensorObj a b)).bounding.carrier)
    (boundSumInr : ∀ a b : M.carrier,
      (obj b).bounding.carrier → (obj (M.monoidal.tensorObj a b)).bounding.carrier) : Prop :=
  (∀ a b c : M.carrier,
    (∃ Φ : (obj (M.monoidal.tensorObj
          (M.monoidal.tensorObj a b) c)).bounding.carrier →
        (obj (M.monoidal.tensorObj a
          (M.monoidal.tensorObj b c))).bounding.carrier,
      IsSummandMatch (boundSumInl _ c ∘ boundSumInl a b) (boundSumInl _ c ∘ boundSumInr a b)
        (boundSumInr _ c) (boundSumInl a _) (boundSumInr a _ ∘ boundSumInl b c)
        (boundSumInr a _ ∘ boundSumInr b c) Φ ∧
      (hom (M.monoidal.assocApp a b c)).IsProductOver Φ) ∧
    ∃ Ψ : (obj (M.monoidal.tensorObj a
          (M.monoidal.tensorObj b c))).bounding.carrier →
        (obj (M.monoidal.tensorObj
          (M.monoidal.tensorObj a b) c)).bounding.carrier,
      IsSummandMatch (boundSumInl a _) (boundSumInr a _ ∘ boundSumInl b c)
        (boundSumInr a _ ∘ boundSumInr b c) (boundSumInl _ c ∘ boundSumInl a b)
        (boundSumInl _ c ∘ boundSumInr a b) (boundSumInr _ c) Ψ ∧
      (hom (M.monoidal.assocInvApp a b c)).IsProductOver Ψ) ∧
  (∀ a : M.carrier,
    (∃ Φ : (obj (M.monoidal.tensorObj
          M.monoidal.tensorUnit.unit a)).bounding.carrier → (obj a).bounding.carrier,
      (∀ p, Φ (boundSumInr _ a p) = p) ∧
      (hom (M.monoidal.tensorUnit.lApp a)).IsProductOver Φ) ∧
    (hom (M.monoidal.tensorUnit.leftUnitor.inv.app a)).IsProductOver
      (boundSumInr M.monoidal.tensorUnit.unit a)) ∧
  (∀ a : M.carrier,
    (∃ Φ : (obj (M.monoidal.tensorObj a
          M.monoidal.tensorUnit.unit)).bounding.carrier → (obj a).bounding.carrier,
      (∀ p, Φ (boundSumInl a _ p) = p) ∧
      (hom (M.monoidal.tensorUnit.rApp a)).IsProductOver Φ) ∧
    (hom (M.monoidal.tensorUnit.rightUnitor.inv.app a)).IsProductOver
      (boundSumInl a M.monoidal.tensorUnit.unit)) ∧
  ∀ a b : M.carrier,
    (∃ Φ : (obj (M.monoidal.tensorObj a b)).bounding.carrier →
        (obj (M.monoidal.tensorObj b a)).bounding.carrier,
      IsSummandSwap (boundSumInl a b) (boundSumInr a b) (boundSumInl b a) (boundSumInr b a) Φ ∧
      (hom (M.symmetric.braiding.bApp a b)).IsProductOver Φ) ∧
    ∃ Ψ : (obj (M.monoidal.tensorObj b a)).bounding.carrier →
        (obj (M.monoidal.tensorObj a b)).bounding.carrier,
      IsSummandSwap (boundSumInl b a) (boundSumInr b a) (boundSumInl a b) (boundSumInr a b) Ψ ∧
      (hom (M.symmetric.braiding.bInvApp a b)).IsProductOver Ψ

/-- The structure 2-cells of the symmetric monoidal structure of `M`, seen through `hom₂`, have
**signature weight zero**: the comparison 2-cells of the tensor product, the naturality 2-cells
of the associator, of the two unitors and of the symmetry, the units and counits of these four
adjoint equivalences, the pentagonator, the three 2-unitors, the two hexagonators and the
syllepsis. -/
def HasZeroWeightCells (M : SymMonBicat.{w, v, u}) (obj : M.carrier → Obj)
    (hom : ∀ {a b : M.carrier}, (a ⟶ b) → Hom (obj a) (obj b))
    (hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoClass (hom f) (hom g)) : Prop :=
  (∀ a b : M.carrier,
    (hom₂ (M.monoidal.tensorIdIso a b).hom).HasZeroSignature) ∧
  (∀ {a a' a'' b b' b'' : M.carrier} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') (g' : b' ⟶ b''),
    (hom₂ (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom).HasZeroSignature) ∧
  (∀ {a a' b b' c c' : M.carrier} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    (hom₂ (M.monoidal.assocNat f g h).hom).HasZeroSignature) ∧
  (∀ a b c : M.carrier,
    (hom₂ (M.monoidal.assocUnitIso a b c).hom).HasZeroSignature ∧
    (hom₂ (M.monoidal.assocCounitIso a b c).hom).HasZeroSignature) ∧
  (∀ a b c d : M.carrier,
    (hom₂ (M.monoidal.pentagonator.app a b c d).hom).HasZeroSignature) ∧
  (∀ {a a' : M.carrier} (f : a ⟶ a'),
    (hom₂ (M.monoidal.tensorUnit.lNat f).hom).HasZeroSignature) ∧
  (∀ a : M.carrier,
    (hom₂ (M.monoidal.tensorUnit.leftUnitor.unit.hom.as.app a)).HasZeroSignature ∧
    (hom₂ (M.monoidal.tensorUnit.leftUnitor.counit.hom.as.app a)).HasZeroSignature) ∧
  (∀ {a a' : M.carrier} (f : a ⟶ a'),
    (hom₂ (M.monoidal.tensorUnit.rNat f).hom).HasZeroSignature) ∧
  (∀ a : M.carrier,
    (hom₂ (M.monoidal.tensorUnit.rightUnitor.unit.hom.as.app a)).HasZeroSignature ∧
    (hom₂ (M.monoidal.tensorUnit.rightUnitor.counit.hom.as.app a)).HasZeroSignature) ∧
  (∀ a b : M.carrier,
    (hom₂ (M.monoidal.twoUnitors.leftApp a b).hom).HasZeroSignature ∧
    (hom₂ (M.monoidal.twoUnitors.middleApp a b).hom).HasZeroSignature ∧
    (hom₂ (M.monoidal.twoUnitors.rightApp a b).hom).HasZeroSignature) ∧
  (∀ {a a' b b' : M.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    (hom₂ (M.symmetric.braiding.bNat f g).hom).HasZeroSignature) ∧
  (∀ a b : M.carrier,
    (hom₂ (M.symmetric.braiding.unit.hom.as.app (a, b))).HasZeroSignature ∧
    (hom₂ (M.symmetric.braiding.bCounitIso a b).hom).HasZeroSignature) ∧
  (∀ a b c : M.carrier,
    (hom₂ (M.symmetric.hexagonators.hexR a b c).hom).HasZeroSignature ∧
    (hom₂ (M.symmetric.hexagonators.hexS a b c).hom).HasZeroSignature) ∧
  ∀ a b : M.carrier,
    (hom₂ (M.symmetric.syllepsis.app a b).hom).HasZeroSignature

end CSig

end BordismB

namespace Bordism

open BordismB BordismB.CSig

/-- A *componentwise-signature bordism bicategory*: a symmetric monoidal bicategory whose
objects are the closed oriented 1-manifolds with a componentwise bounding surface
(`BordismB.CSig.Obj`), whose 1-cells from `a` to `b` are the oriented surfaces from the
1-manifold of `a` to the 1-manifold of `b` with a componentwise bounding 3-manifold of the
closed-up surface (`BordismB.CSig.Hom`), and whose 2-cells from `f` to `g` are the classes of
oriented 3-dimensional bordisms with corners from the surface of `f` to the surface of `g` with
a componentwise bounding 4-manifold of the closed-up 3-manifold (`BordismB.CSig.TwoClass`).  The
three correspondences `obj`, `hom` and `hom₂` are bijections.

See more: standard textbooks
See more: bdsv-extended-3d-bordism-modular-objects p.7
See more: standard textbooks
Convention: gluing needs choices: the bicategory is described, up to symmetric monoidal equivalence, by bijections and laws; one exists, any two are equivalent; a structure 2-cell is named by bordism class and weight zero, which determine it; lower bounding manifolds are fixed, 4-manifolds count up to bordism.

One exists, built from any choice of gluings
(`BordismPresentation.Signature.nonempty_componentwiseSignatureBordismBicategory`), and any two are
equivalent as symmetric monoidal bicategories
(`FurtherNotions.SignatureBicategory.exists_isEquivalence`), as each is equivalent to the free one on
the modular presentation (`FurtherNotions.SignatureBicategory.exists_isEquivalence_of_isFree`).
Each agrees with the bicategory glued by any one system of gluings: reading every cell as its
manifolds is a pseudofunctor to that bicategory (`FurtherTheory.SignatureBicategory.toSigBicat`). So
one bicategory receives from each of them a pseudofunctor that is bijective on objects, on 1-cells
and on 2-cells (`FurtherNotions.SignatureBicategory.exists_pseudofunctor_bijective`).

Two bordisms with bounding 4-manifolds are in one class when an orientation-preserving
diffeomorphism respects the collars and the bounding manifolds of the lower cells, and the
bounding 4-manifolds are bordant.  The operations are the following.

* Forgetting the bounding manifolds is a strict symmetric monoidal homomorphism to the oriented
  bordism bicategory `BordismB.BordismBicat 1` (`cells`).  So the surfaces and the bordisms are
  composed by gluing along collars, the identities are cylinders, the tensor product is the disjoint
  union, the unit is the empty manifold, the symmetry is the swap of the summands and the coherence
  cells are the canonical classes of mapping cylinders.
* Composition glues the bounding manifolds along the pieces they share, the bounding
  3-manifold of an identity 1-cell is a product, and the identity 2-cells, the associators and
  the unitors of the compositions have signature weight zero (`bicategoryCells`).
* The object `a ⊗ b` is the disjoint union of `a` and of `b` with their bounding surfaces, by
  the inclusions `boundSumInl a b` and `boundSumInr a b` (`BordismB.CSig.Obj.IsDisjointUnion`).
  The 1-cell `f ⊗ g` is the disjoint union of `f` and of `g` with their bounding 3-manifolds,
  by the inclusions `boundTensorInl f g` and `boundTensorInr f g`
  (`BordismB.CSig.Hom.IsDisjointUnion`).  The 2-morphism of `η ⊗ θ` has a representative which
  is the disjoint union of a representative of `η` and a representative of `θ`
  (`BordismB.CSig.IsTensorUnion`).
* The components of the associator, of the two unitors and of the symmetry, and of their
  inverses, are products `[0, 1] × A` (`BordismB.CSig.HasProductCells`), the bounding surface
  at the outgoing end being read through the map which matches the summands:
  `(A ⊔ B) ⊔ C → A ⊔ (B ⊔ C)`, `∅ ⊔ A → A`, `A ⊔ ∅ → A`, the swap `A ⊔ B → B ⊔ A`, or its
  inverse.
* The remaining structure 2-cells have signature weight zero
  (`BordismB.CSig.HasZeroWeightCells`): the comparison 2-cells
  `𝟙 ⊗ 𝟙 ⟶ 𝟙` and `(f ≫ f') ⊗ (g ≫ g') ⟶ (f ⊗ g) ≫ (f' ⊗ g')` of the tensor product, the
  naturality 2-cells of the associator, of the two unitors and of the symmetry, the units and
  counits of these four adjoint equivalences, the pentagonator, the three 2-unitors, the two
  hexagonators and the syllepsis.  Over every class of bordisms there is exactly one 2-cell of
  signature weight zero (`BordismB.CSig.existsUnique_hasZeroSignature`). -/
structure ComponentwiseSignatureBordismBicategory extends SymMonBicat.{1, 1, 1} where
  /-- The closed oriented 1-manifold of an object, with its bounding surface. -/
  obj : toSymMonBicat.carrier ≃ CSig.Obj
  /-- The surface of a 1-cell, with its bounding 3-manifold. -/
  hom : ∀ {a b : toSymMonBicat.carrier}, (a ⟶ b) ≃ CSig.Hom (obj a) (obj b)
  /-- The class of 3-dimensional bordisms with bounding 4-manifolds of a 2-cell. -/
  hom₂ : ∀ {a b : toSymMonBicat.carrier} {f g : a ⟶ b},
    (f ⟶ g) ≃ CSig.TwoClass (hom f) (hom g)
  /-- Forgetting the bounding manifolds is a strict symmetric monoidal homomorphism to the oriented
  bordism bicategory `BordismB.BordismBicat 1`. -/
  cells : MonoidalCells 1 toSymMonBicat (fun a => (obj a).manifold) (fun f => (hom f).bordism)
    (fun η => (hom₂ η).bordismClass)
  /-- The compositions glue the bounding manifolds. -/
  bicategoryCells : CSig.BicategoryCells toSymMonBicat.carrier obj hom hom₂
    cells.toBicategoryCells
  /-- The inclusion of the bounding surface of `a` in that of `a ⊗ b`. -/
  boundSumInl : ∀ a b : toSymMonBicat.carrier,
    (obj a).bounding.carrier → (obj (toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier
  /-- The inclusion of the bounding surface of `b` in that of `a ⊗ b`. -/
  boundSumInr : ∀ a b : toSymMonBicat.carrier,
    (obj b).bounding.carrier → (obj (toSymMonBicat.monoidal.tensorObj a b)).bounding.carrier
  obj_tensor : ∀ a b : toSymMonBicat.carrier,
    (obj a).IsDisjointUnion (obj b) (obj (toSymMonBicat.monoidal.tensorObj a b))
      (boundSumInl a b) (boundSumInr a b)
  /-- The inclusion of the bounding 3-manifold of `f` in that of `f ⊗ g`. -/
  boundTensorInl : ∀ {a a' b b' : toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    (hom f).bounding.carrier → (hom (toSymMonBicat.monoidal.tensorHom f g)).bounding.carrier
  /-- The inclusion of the bounding 3-manifold of `g` in that of `f ⊗ g`. -/
  boundTensorInr : ∀ {a a' b b' : toSymMonBicat.carrier} (f : a ⟶ a') (g : b ⟶ b'),
    (hom g).bounding.carrier → (hom (toSymMonBicat.monoidal.tensorHom f g)).bounding.carrier
  /-- The tensor product of 1-cells and of 2-cells is the disjoint union. -/
  isTensorUnion : CSig.IsTensorUnion toSymMonBicat obj hom hom₂ boundSumInl boundSumInr
    cells.sumInl cells.sumInr boundTensorInl boundTensorInr
  /-- The associator, the unitors and the symmetry are products. -/
  productCells : CSig.HasProductCells toSymMonBicat obj hom boundSumInl boundSumInr
  /-- The structure 2-cells have signature weight zero. -/
  zeroWeightCells : CSig.HasZeroWeightCells toSymMonBicat obj hom hom₂

end Bordism

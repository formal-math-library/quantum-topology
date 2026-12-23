/-
Recognition of vertical and horizontal gluings of collared bordisms between bordisms.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.TwoClass
import Canon.Bordism.Gluing
import Canon.Manifold.HalfLine

/-!
# Gluings of bordisms between bordisms: the recognition principles

Bordisms between bordisms are glued in two ways.  A bordism `W₁` from `S` to `T` and a bordism
`W₂` from `T` to `U` are glued *vertically*, along the bordism `T`, to a bordism from `S` to
`U`.  For bordisms `S, T` from `M` to `N` and `S', T'` from `N` to `P`, a bordism `W` from `S` to
`T` and a bordism `W'` from `S'` to `T'` are glued *horizontally*, along the side `[0, 1] × N`,
to a bordism from a gluing of `S` and `S'` to a gluing of `T` and `T'`.

## Main definitions

* `BordismB.seamBicollar c₁ c₂ j₁ j₂`: the map `ℝ × F → X` made of the collar `c₁` of a face `F`
  in `A` on `s ≤ 0` and of the collar `c₂` of `F` in `B` on `0 < s`.
* `BordismB.IsFaceCollar I J c`: the map `c : [0, ∞) × F → A` is, near `{0} × F`, a collar
  of the face `F` of `A`.
* `BordismB.IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂`: the maps `j₁ : A → X` and `j₂ : B → X`
  present the oriented manifold `X` as `A` and `B` glued along the face `F`.
* `BordismB.TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂`, and
  `BordismB.TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j'`: the two recognition
  principles.
* `BordismB.TwoBordism.Class.IsVComp a b c`, `BordismB.TwoBordism.Class.IsHComp`: the same for
  classes.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

/-- The two-sided collar of a face `F` determined by maps `j₁ : A → X` and `j₂ : B → X`, for a
collar `c₁` of `F` in `A` and a collar `c₂` of `F` in `B`: the point `(s, y)` of `ℝ × F` goes
to `j₁ (c₁ (-s, y))` when `s ≤ 0` and to `j₂ (c₂ (s, y))` when `0 < s`. -/
def seamBicollar {F A B X : Type*} (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → B) (j₁ : A → X) (j₂ : B → X) (p : ℝ × F) : X :=
  if p.1 ≤ 0 then j₁ (c₁ (Manifold.halfLineMk (-p.1), p.2))
  else j₂ (c₂ (Manifold.halfLineMk p.1, p.2))

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `c : [0, ∞) × F → A` is, near `{0} × F`, a collar of the face `F` of `A`: its values
`c (0, y)` embed `F` as a closed subset of `A`, and some open neighbourhood `U` of `{0} × F` is
carried by `c` diffeomorphically onto an open subset of `A`, which is then a neighbourhood of the
face: `c` is injective on `U` and a local diffeomorphism at each of its points.  Only the germ of
`c` along `{0} × F` matters. -/
def IsFaceCollar (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (c : EuclideanHalfSpace 1 × F → A) : Prop :=
  Topology.IsClosedEmbedding (fun y : F => c (Manifold.halfLineMk 0, y)) ∧
  ∃ U : Set (EuclideanHalfSpace 1 × F), IsOpen U ∧ (∀ y : F, (Manifold.halfLineMk 0, y) ∈ U) ∧
    InjOn c U ∧ IsLocalDiffeomorphOn ((𝓡∂ 1).prod J) I ∞ c U

/-- The oriented manifold `X`, with the maps `j₁ : A → X` and `j₂ : B → X`, is a gluing of the
oriented manifolds `A` and `B` along a common face `F`, which has the collar `c₁` in `A` and the
collar `c₂` in `B` (`BordismB.IsFaceCollar`):

* `j₁` and `j₂` are continuous and injective, and their images cover `X`;
* `j₁ a = j₂ b` exactly when `a` and `b` are the same point `y` of the face, `a = c₁ (0, y)`
  and `b = c₂ (0, y)`;
* off the face, `j₁` and `j₂` are orientation-preserving local diffeomorphisms;
* the two-sided collar `ℝ × F → X` is a local diffeomorphism at the points `(0, y)`;
* `c₁` and `c₂` are, near `{0} × F`, collars of the face: `y ↦ c (0, y)` is a closed embedding,
  and `c` is a diffeomorphism of an open neighbourhood of `{0} × F` onto an open subset.

`A`, `B`, `X` and `F` are smooth manifolds, possibly with boundary and corners, `A` and `B`
Hausdorff; `X` is then Hausdorff too.  `I` is the model of `A`, `B` and `X`, and `J` the
model of the face.

See more: schommer-pries-thesis-2d-extended-tqft p.204
See more: lauda-pfeiffer-open-closed-strings p.15
Convention: oriented manifolds glued along a face with orientations that match, as in the second source. The first source's `X ∪_Y X'` is recognised, not constructed: `j₁`, `j₂` are the inclusions and the two collars form a smooth two-sided collar. A collar is taken as a germ along `Y`. -/
def IsSeamGluing (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    [IsManifold J ∞ F] [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X]
    [T2Space A] [T2Space B]
    (c₁ : EuclideanHalfSpace 1 × F → A) (c₂ : EuclideanHalfSpace 1 × F → B)
    (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B)
    (oX : Manifold.Orientation I X) (j₁ : A → X) (j₂ : B → X) : Prop :=
  (Continuous j₁ ∧ Continuous j₂) ∧ (Injective j₁ ∧ Injective j₂) ∧
  (range j₁ ∪ range j₂ = univ ∧
    ∀ a b, j₁ a = j₂ b ↔ ∃ y : F,
      a = c₁ (Manifold.halfLineMk 0, y) ∧ b = c₂ (Manifold.halfLineMk 0, y)) ∧
  (∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt I I ∞ j₁ a ∧ oA.PreservesAt oX j₁ a) ∧
  (∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} →
    IsLocalDiffeomorphAt I I ∞ j₂ b ∧ oB.PreservesAt oX j₂ b) ∧
  (∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂) (0, y)) ∧
  IsFaceCollar I J c₁ ∧ IsFaceCollar I J c₂

end Seam

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The bordism `X` from `S` to `U`, with the maps `j₁ : W₁ → X` and `j₂ : W₂ → X`, is a
vertical gluing of the bordism `W₁` from `S` to `T` and the bordism `W₂` from `T` to `U` along
`T`:

* the maps present `X` as `W₁` and `W₂` glued along the face `T`, through the collar of the
  target of `W₁` and the collar of the source of `W₂` (`BordismB.IsSeamGluing`);
* near the boundary, the collar of the source of `X` is that of `W₁` followed by `j₁`, and the
  collar of the target of `X` is that of `W₂` followed by `j₂`;
* the sides of `X` are the sides of `W₁` and of `W₂`, one above the other: there are two maps
  `κ₁` and `κ₂` of the segment `[0, 1]` to itself such that, near the boundary, the collars of
  the sides of `W₁` and `W₂` at a point `(u, x)` of `[0, 1] × M` or `[0, 1] × N`, followed by
  `j₁` and `j₂`, are the collars of the sides of `X` at `(κ₁ u, x)` and at `(κ₂ u, x)`.

See more: schommer-pries-thesis-2d-extended-tqft p.208
See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: the first source's vertical composite `S' ∘ S`, glued along the middle 1-bordism through collars, is recognised up to `TwoBordism.Equiv`, not constructed; orientations and collars as in `BordismB.TwoBordism`; `κ₁`, `κ₂` need only exist: a non-empty side forces `κ₁ 0 = 0`, `κ₁ 1 = κ₂ 0`, `κ₂ 1 = 1`. -/
def IsVerticalGluing {S T U : BordismB M N} (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)
    (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier) : Prop :=
  IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (𝓡∂ (m + 1)) W₁.targetCollar W₂.sourceCollar
    W₁.orientation W₂.orientation X.orientation j₁ j₂ ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
    j₁ (W₁.sourceCollar p) = X.sourceCollar p) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
    j₂ (W₂.targetCollar p) = X.targetCollar p) ∧
  ∃ κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
    (∀ (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
      j₁ (W₁.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X.inCollar (t, (cylinderDiffeomorph M).symm (κ₁ u, x)) ∧
        j₂ (W₂.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X.inCollar (t, (cylinderDiffeomorph M).symm (κ₂ u, x))) ∧
    ∀ (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (y : N.carrier), t.1 0 < ε →
      j₁ (W₁.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
          X.outCollar (t, (cylinderDiffeomorph N).symm (κ₁ u, y)) ∧
        j₂ (W₂.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
          X.outCollar (t, (cylinderDiffeomorph N).symm (κ₂ u, y))

/-- The bordism `X` from `A` to `B`, with the maps `j : W → X` and `j' : W' → X`, is a
horizontal gluing of the bordism `W` from `S` to `T` and the bordism `W'` from `S'` to `T'`
along the side `[0, 1] × N`, where `S, T` are bordisms from `M` to `N` and `S', T'` bordisms
from `N` to `P`:

* `A`, with the maps `a₁` and `a₂`, is a gluing of `S` and `S'` along `N`, and `B`, with the
  maps `b₁` and `b₂`, is a gluing of `T` and `T'` along `N` (`BordismB.IsGluing`);
* the maps `j` and `j'` present `X` as `W` and `W'` glued along the face `[0, 1] × N`, through
  the collar of the side of `W` over `N` and the collar of the side of `W'` over `N`
  (`BordismB.IsSeamGluing`);
* near the boundary, the collar of the side of `X` over `M` is that of `W` followed by `j`, and
  the collar of the side of `X` over `P` is that of `W'` followed by `j'`;
* near the boundary, the collar of the source of `X` at the points `a₁ p` and `a₂ p'` is the
  collar of the source of `W` at `p` followed by `j` and the collar of the source of `W'` at
  `p'` followed by `j'`, and likewise for the targets, with `b₁` and `b₂`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
See more: carqueville-runkel-introductory-lectures-tqft p.33
Convention: the first source's horizontal composite `S' ∗ S`, glued along collars of `Y₁ × I`, is recognised up to `BordismB.TwoBordism.Equiv`, not constructed; orientations and collars as in `BordismB.TwoBordism`; the composed 1-bordisms are any gluings in the sense of `BordismB.IsGluing`, with inclusions. -/
def IsHorizontalGluing {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    (W : TwoBordism S T) (W' : TwoBordism S' T') (X : TwoBordism A B)
    (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
    (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier)
    (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier) : Prop :=
  IsGluing S S' A a₁ a₂ ∧ IsGluing T T' B b₁ b₂ ∧
  IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
    (𝓡∂ (m + 1)) W.outCollar W'.inCollar
    W.orientation W'.orientation X.orientation j j' ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
    j (W.inCollar p) = X.inCollar p) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < ε →
    j' (W'.outCollar p) = X.outCollar p) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
    (∀ p : S.carrier, j (W.sourceCollar (t, p)) = X.sourceCollar (t, a₁ p)) ∧
      ∀ p : S'.carrier, j' (W'.sourceCollar (t, p)) = X.sourceCollar (t, a₂ p)) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
    (∀ p : T.carrier, j (W.targetCollar (t, p)) = X.targetCollar (t, b₁ p)) ∧
      ∀ p : T'.carrier, j' (W'.targetCollar (t, p)) = X.targetCollar (t, b₂ p)

namespace Class

/-- The class `c` is a vertical composite of the classes `a` and `b`: some bordism in `c` is a
vertical gluing, along `T`, of a bordism in `a` and a bordism in `b`. -/
def IsVComp {S T U : BordismB M N} (a : Class S T) (b : Class T U) (c : Class S U) : Prop :=
  ∃ (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) (X : TwoBordism S U)
    (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
    mk W₁ = a ∧ mk W₂ = b ∧ mk X = c ∧ IsVerticalGluing W₁ W₂ X j₁ j₂

/-- The class `c`, of bordisms from `A` to `B`, is a horizontal composite of the classes `a` and
`b`, for the presentations of `A` and `B` as gluings by the maps `a₁, a₂` and `b₁, b₂`: some
bordism in `c` is a horizontal gluing, along `[0, 1] × N`, of a bordism in `a` and a bordism in
`b`, over these two gluings. -/
def IsHComp {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    (a₁ : S.carrier → A.carrier) (a₂ : S'.carrier → A.carrier)
    (b₁ : T.carrier → B.carrier) (b₂ : T'.carrier → B.carrier)
    (a : Class S T) (b : Class S' T') (c : Class A B) : Prop :=
  ∃ (W : TwoBordism S T) (W' : TwoBordism S' T') (X : TwoBordism A B)
    (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
    mk W = a ∧ mk W' = b ∧ mk X = c ∧ IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j'

end Class

end TwoBordism

end BordismB

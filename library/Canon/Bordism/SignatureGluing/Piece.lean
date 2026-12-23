/-
Gluings of oriented manifolds along a common piece of their boundaries.
-/
import Canon.Bordism.TwoGluing

/-!
# Gluings along a piece of the boundary

Two oriented manifolds are glued along a common piece of their boundaries, a manifold which may
itself have a boundary.  The gluing has a crease along the boundary of the piece, where nothing is
asked of its smooth structure.

* `BordismB.IsCollarOfPiece I J c`: the map `c : [0, ∞) × F → A` is, near the interior points of
  `{0} × F`, a collar of the piece `F` of the boundary of `A`.
* `BordismB.IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂`: the maps `j₁ : A → X` and `j₂ : B → X`
  present the oriented manifold `X` as `A` and `B` glued along a common piece of their
  boundaries.
-/

open scoped Manifold ContDiff
open Set Function

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `c : [0, ∞) × F → A` is, away from the boundary of `F`, a collar of the piece `F` of
the boundary of `A`: its values `c (0, y)` embed `F` as a closed subset of `A`, and `c` carries
some open set `U`, which contains the points `(0, y)` with `y` not on the boundary of `F`,
diffeomorphically onto an open subset of `A`.

This is `BordismB.IsFaceCollar` with the second condition asked at the interior points of the
piece only. -/
def IsCollarOfPiece (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (c : EuclideanHalfSpace 1 × F → A) : Prop :=
  Topology.IsClosedEmbedding (fun y : F => c (Manifold.halfLineMk 0, y)) ∧
  ∃ U : Set (EuclideanHalfSpace 1 × F), IsOpen U ∧
    (∀ y : F, y ∉ J.boundary F → (Manifold.halfLineMk 0, y) ∈ U) ∧
    InjOn c U ∧ IsLocalDiffeomorphOn ((𝓡∂ 1).prod J) I ∞ c U

/-- The oriented manifold `X`, with the maps `j₁ : A → X` and `j₂ : B → X`, is a gluing of the
oriented manifolds `A` and `B` along a common piece `F` of their boundaries, a manifold which
may itself have a boundary, with the collar `c₁` in `A` and the collar `c₂` in `B`
(`BordismB.IsCollarOfPiece`):

* `j₁` and `j₂` are continuous and injective, and their images cover `X`;
* `j₁ a = j₂ b` exactly when `a` and `b` are the same point `y` of the piece, `a = c₁ (0, y)`
  and `b = c₂ (0, y)`;
* off the piece, `j₁` and `j₂` are orientation-preserving local diffeomorphisms;
* the two-sided collar `ℝ × F → X` (`BordismB.seamBicollar`) is a local diffeomorphism at the
  points `(0, y)` with `y` not on the boundary of `F`;
* `c₁` and `c₂` are collars of the piece, away from the boundary of `F`.

This is `BordismB.IsSeamGluing` with the last two conditions asked at the interior points of the
piece only.  Along the boundary of `F` the two manifolds meet at a crease, and nothing is asked
of the smooth structure of `X` there.  Here `I` is the model of `A`, `B` and `X`, and `J` the
model of the piece. -/
def IsPieceGluing (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 X]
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
  (∀ y : F, y ∉ J.boundary F →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂) (0, y)) ∧
  IsCollarOfPiece I J c₁ ∧ IsCollarOfPiece I J c₂

end BordismB

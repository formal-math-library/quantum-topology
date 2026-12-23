import Canon.Geometry.Manifold.Bordism.TwoBordism.Core
import Canon.Geometry.Manifold.QuadrantBoundaryOrientation
import Mathlib.Topology.UnitInterval

/-!
# Bordisms between cobordisms, as manifolds with corners

A 2-bordism from a cobordism `W₀` to a cobordism `W₁`, both from `Y₀` to `Y₁`, is a compact
⟨2⟩-manifold whose first face consists of `W₀` and `W₁` and whose second face consists of the
sides `Y₀ × [0, 1]` and `Y₁ × [0, 1]`.  The closed manifolds and the cobordisms are oriented here,
and the 2-bordism can be oriented so that its boundary orientation agrees with theirs.

## Main definitions

* `ClosedOrientedManifold.TwoBordism W₀ W₁`: the 2-bordisms from `W₀` to `W₁`.
* `ClosedOrientedManifold.TwoBordism.Isomorphic`, `ClosedOrientedManifold.TwoBordismClass`: their
  isomorphism classes.
* `ClosedOrientedManifold.TwoBordism.IsVerticalGluing`,
  `ClosedOrientedManifold.TwoBordism.IsHorizontalGluing`: the two kinds of composite.
-/

open Set Topology Manifold
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace ClosedOrientedManifold

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}

/-- A *2-bordism* from `W₀` to `W₁`, two cobordisms from `Y₀` to `Y₁`: a compact Hausdorff smooth
manifold with corners `S` of dimension `n + 2`, with the structure of an ⟨2⟩-manifold with faces
`∂₀ S` and `∂₁ S`, such that

1. `∂₀ S` is the disjoint union of the images of `W₀` and `W₁` under the smooth embeddings `g₀`
   and `g₁`;
2. `∂₁ S` is the disjoint union of the images of the sides `Y₀ × [0, 1]` and `Y₁ × [0, 1]` under
   the smooth embeddings `f₀` and `f₁`;
3. the embeddings agree at the corners: the ends `Y₀` and `Y₁` of `W₀` are the ends `Y₀ × {0}` and
   `Y₁ × {0}` of the sides, and those of `W₁` are the ends `Y₀ × {1}` and `Y₁ × {1}`;
4. `S` can be oriented so that its boundary orientation, an outward vector last, is that of `W₁`
   and the opposite of that of `W₀`.

See more: schommer-pries-thesis-2d-extended-tqft p.207
Convention: the source's manifolds are not oriented; here `Y₀`, `Y₁`, `W₀` and `W₁` are, and by (4) `S` is a 2-bordism of oriented manifolds, though which orientation of `S` is taken is not recorded (`OrientedTwoBordism` records it); the isomorphisms `g` and `f` of the source are given by their inverses `g₀`, `g₁` and `f₀`, `f₁`; `d = n + 2`. -/
structure TwoBordism (W₀ W₁ : Cobordism Y₀ Y₁) where
  S : Type u
  [topologicalSpace : TopologicalSpace S]
  [chartedSpace : ChartedSpace (EuclideanQuadrant (n + 2)) S]
  [isManifold : IsManifold (𝓠 (n + 2)) ∞ S]
  [compactSpace : CompactSpace S]
  [t2Space : T2Space S]
  faces : ChartedSpace.JanichStructure (m := n + 2) S 2
  g₀ : W₀.W → S
  g₁ : W₁.W → S
  f₀ : Y₀ × unitInterval → S
  f₁ : Y₁ × unitInterval → S
  isSmoothEmbedding_g₀ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ g₀
  isSmoothEmbedding_g₁ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ g₁
  isSmoothEmbedding_f₀ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ f₀
  isSmoothEmbedding_f₁ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ f₁
  range_g : range g₀ ∪ range g₁ = faces.face 0 ∧ Disjoint (range g₀) (range g₁)
  range_f : range f₀ ∪ range f₁ = faces.face 1 ∧ Disjoint (range f₀) (range f₁)
  g₀_inclIn : ∀ y, g₀ (W₀.inclIn y) = f₀ (y, 0)
  g₀_inclOut : ∀ y, g₀ (W₀.inclOut y) = f₁ (y, 0)
  g₁_inclIn : ∀ y, g₁ (W₁.inclIn y) = f₀ (y, 1)
  g₁_inclOut : ∀ y, g₁ (W₁.inclOut y) = f₁ (y, 1)
  exists_orientation : ∃ o : TangentOrientation (𝓠 (n + 2)) S (n + 2),
    o.IsQuadrantBoundaryOrientation (m := n + 1) (𝓑 n) g₀ (fun w => -W₀.orientation.toFun w) ∧
      o.IsQuadrantBoundaryOrientation (m := n + 1) (𝓑 n) g₁ W₁.orientation.toFun

attribute [instance] TwoBordism.topologicalSpace TwoBordism.chartedSpace TwoBordism.isManifold
  TwoBordism.compactSpace TwoBordism.t2Space

namespace TwoBordism

variable {W W' W₀ W₁ W₂ : Cobordism Y₀ Y₁} {W'' W''' : Cobordism Y₁ Y₂}

/-- Two 2-bordisms from `W₀` to `W₁` are *isomorphic* if some diffeomorphism between them commutes
with the embeddings of `W₀`, of `W₁` and of the two sides.

See more: schommer-pries-thesis-2d-extended-tqft p.207
Convention: `Y₀`, `Y₁`, `W₀` and `W₁` are oriented, as in `TwoBordism`; as in the source, the diffeomorphism is not asked to preserve an orientation. -/
def Isomorphic (S S' : TwoBordism W₀ W₁) : Prop :=
  ∃ h : Diffeomorph (𝓠 (n + 2)) (𝓠 (n + 2)) S.S S'.S ∞,
    h ∘ S.g₀ = S'.g₀ ∧ h ∘ S.g₁ = S'.g₁ ∧
      h ∘ S.f₀ = S'.f₀ ∧ h ∘ S.f₁ = S'.f₁

/-- `T` is a *vertical composite* of `S` and `S'`: the union of a copy of `S` and a copy of `S'`
that meet along `W₁`.  Each side of `T` is the side of `S` followed by that of `S'`, up to a change
of the parameter. -/
def IsVerticalGluing (S : TwoBordism W₀ W₁) (S' : TwoBordism W₁ W₂)
    (T : TwoBordism W₀ W₂) : Prop :=
  ∃ (j : S.S → T.S) (j' : S'.S → T.S),
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ j ∧ IsClosedEmbedding j ∧
      (∀ x, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) j x)) ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ j' ∧ IsClosedEmbedding j' ∧
      (∀ x, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) j' x)) ∧
    range j ∪ range j' = univ ∧
    range j ∩ range j' = range (j ∘ S.g₁) ∧ j ∘ S.g₁ = j' ∘ S'.g₀ ∧
    j ∘ S.g₀ = T.g₀ ∧ j' ∘ S'.g₁ = T.g₁ ∧
    ∃ (a : unitInterval) (σ σ' : unitInterval → unitInterval),
      Continuous σ ∧ StrictMono σ ∧ σ 0 = 0 ∧ σ 1 = a ∧
      Continuous σ' ∧ StrictMono σ' ∧ σ' 0 = a ∧ σ' 1 = 1 ∧
      j ∘ S.f₀ = T.f₀ ∘ Prod.map id σ ∧ j' ∘ S'.f₀ = T.f₀ ∘ Prod.map id σ' ∧
      j ∘ S.f₁ = T.f₁ ∘ Prod.map id σ ∧ j' ∘ S'.f₁ = T.f₁ ∘ Prod.map id σ'

/-- `T` is a *horizontal composite* of `S` and `S'`: the union of a copy of `S` and a copy of `S'`
that meet along the side `Y₁ × [0, 1]`.  The maps `e₀`, `e₀'` and `e₁`, `e₁'` are those of the
cobordisms to their composites `V` and `V'`. -/
def IsHorizontalGluing {V V' : Cobordism Y₀ Y₂} (S : TwoBordism W W')
    (S' : TwoBordism W'' W''') (T : TwoBordism V V') (e₀ : W.W → V.W) (e₀' : W''.W → V.W)
    (e₁ : W'.W → V'.W) (e₁' : W'''.W → V'.W) : Prop :=
  ∃ (j : S.S → T.S) (j' : S'.S → T.S),
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ j ∧ IsClosedEmbedding j ∧
      (∀ x, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) j x)) ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ j' ∧ IsClosedEmbedding j' ∧
      (∀ x, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) j' x)) ∧
    range j ∪ range j' = univ ∧
    range j ∩ range j' = range (j ∘ S.f₁) ∧ j ∘ S.f₁ = j' ∘ S'.f₀ ∧
    j ∘ S.f₀ = T.f₀ ∧ j' ∘ S'.f₁ = T.f₁ ∧
    T.g₀ ∘ e₀ = j ∘ S.g₀ ∧ T.g₀ ∘ e₀' = j' ∘ S'.g₀ ∧
    T.g₁ ∘ e₁ = j ∘ S.g₁ ∧ T.g₁ ∘ e₁' = j' ∘ S'.g₁

end TwoBordism

/-- The isomorphism classes of 2-bordisms from `W₀` to `W₁`.

See more: schommer-pries-thesis-2d-extended-tqft p.207
Convention: `Y₀`, `Y₁`, `W₀` and `W₁` are oriented, as in `TwoBordism`. -/
def TwoBordismClass {W₀ W₁ : Cobordism Y₀ Y₁} :=
  Quot (TwoBordism.Isomorphic (W₀ := W₀) (W₁ := W₁))

/-- The isomorphism class of a 2-bordism. -/
def TwoBordism.toClass {W₀ W₁ : Cobordism Y₀ Y₁} (S : TwoBordism W₀ W₁) :
    TwoBordismClass (W₀ := W₀) (W₁ := W₁) :=
  Quot.mk _ S

end ClosedOrientedManifold

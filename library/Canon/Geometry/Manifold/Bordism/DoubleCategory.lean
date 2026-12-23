import Canon.Geometry.Manifold.Bordism.Surgery
import Canon.Geometry.Manifold.Bordism.TwoBordism

/-!
# The squares of the double category of cobordisms

A square of the double category of cobordisms goes from a cobordism `W : Y₀ → Y₁` to a cobordism
`W' : Y₀' → Y₁'`, along diffeomorphisms `h₀ : Y₀ → Y₀'` and `h₁ : Y₁ → Y₁'`. It is an isomorphism
class of 2-bordisms from `W` to `W'` whose sides are twisted by `h₀` and `h₁`.
-/

open Set Topology Manifold CategoryTheory
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace ClosedOrientedManifold

variable {n : ℕ}

variable {Y₀ Y₁ Y₀' Y₁' Y₀'' Y₁'' : ClosedOrientedManifold.{u} n}

/-- A 2-bordism from `W : Y₀ → Y₁` to `W' : Y₀' → Y₁'`, twisted by the diffeomorphisms
`h₀ : Y₀ → Y₀'` and `h₁ : Y₁ → Y₁'`: a compact ⟨2⟩-manifold `S` of dimension `n + 2` such that

1. `∂₀ S` is the disjoint union of the images of `W` and `W'` under `g₀` and `g₁`;
2. `∂₁ S` is the disjoint union of the images of the sides `Y₀ × [0, 1]` and `Y₁ × [0, 1]` under
   `f₀` and `f₁`;
3. the ends of `W` are the ends `Y₀ × {0}` and `Y₁ × {0}` of the sides, and `h₀` and `h₁` identify
   the ends `Y₀ × {1}` and `Y₁ × {1}` with those of `W'`;
4. `S` can be oriented so that its boundary orientation, an outward vector last, is that of `W'`
   and the opposite of that of `W`.

The source's manifolds are not oriented, so (4) is not in it. Here the closed manifolds and the
cobordisms are oriented, as for the 2-bordisms without a twist (`TwoBordism`); the orientation of
`S` is asked to exist, and is not recorded.
See more: Schommer-Pries, thesis (2D extended TQFT), Definition 3.18. -/
structure TwistedTwoBordism (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁')
    (h₀ : OrientedDiffeomorph Y₀ Y₀') (h₁ : OrientedDiffeomorph Y₁ Y₁') where
  S : Type u
  [topologicalSpace : TopologicalSpace S]
  [chartedSpace : ChartedSpace (EuclideanQuadrant (n + 2)) S]
  [isManifold : IsManifold (𝓠 (n + 2)) ∞ S]
  [compactSpace : CompactSpace S]
  [t2Space : T2Space S]
  faces : ChartedSpace.JanichStructure (m := n + 2) S 2
  g₀ : W.W → S
  g₁ : W'.W → S
  f₀ : Y₀ × unitInterval → S
  f₁ : Y₁ × unitInterval → S
  isSmoothEmbedding_g₀ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ g₀
  isSmoothEmbedding_g₁ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ g₁
  isSmoothEmbedding_f₀ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ f₀
  isSmoothEmbedding_f₁ : IsSmoothEmbedding (𝓑 n) (𝓠 (n + 2)) ∞ f₁
  range_g : range g₀ ∪ range g₁ = faces.face 0 ∧ Disjoint (range g₀) (range g₁)
  range_f : range f₀ ∪ range f₁ = faces.face 1 ∧ Disjoint (range f₀) (range f₁)
  g₀_inclIn : ∀ y, g₀ (W.inclIn y) = f₀ (y, 0)
  g₀_inclOut : ∀ y, g₀ (W.inclOut y) = f₁ (y, 0)
  g₁_inclIn : ∀ y, g₁ (W'.inclIn (h₀.toDiffeomorph y)) = f₀ (y, 1)
  g₁_inclOut : ∀ y, g₁ (W'.inclOut (h₁.toDiffeomorph y)) = f₁ (y, 1)
  exists_orientation : ∃ o : TangentOrientation (𝓠 (n + 2)) S (n + 2),
    o.IsQuadrantBoundaryOrientation (m := n + 1) (𝓑 n) g₀ (fun w => -W.orientation.toFun w) ∧
      o.IsQuadrantBoundaryOrientation (m := n + 1) (𝓑 n) g₁ W'.orientation.toFun

attribute [instance] TwistedTwoBordism.topologicalSpace TwistedTwoBordism.chartedSpace
  TwistedTwoBordism.isManifold TwistedTwoBordism.compactSpace TwistedTwoBordism.t2Space

namespace TwistedTwoBordism

variable {W : Cobordism Y₀ Y₁} {W' : Cobordism Y₀' Y₁'} {W'' : Cobordism Y₀'' Y₁''}
  {h₀ : OrientedDiffeomorph Y₀ Y₀'} {h₁ : OrientedDiffeomorph Y₁ Y₁'}
  {k₀ : OrientedDiffeomorph Y₀' Y₀''} {k₁ : OrientedDiffeomorph Y₁' Y₁''}

def Isomorphic (S S' : TwistedTwoBordism W W' h₀ h₁) : Prop :=
  ∃ φ : Diffeomorph (𝓠 (n + 2)) (𝓠 (n + 2)) S.S S'.S ∞,
    φ ∘ S.g₀ = S'.g₀ ∧ φ ∘ S.g₁ = S'.g₁ ∧ φ ∘ S.f₀ = S'.f₀ ∧ φ ∘ S.f₁ = S'.f₁

def IsVerticalGluing (S : TwistedTwoBordism W W' h₀ h₁) (S' : TwistedTwoBordism W' W'' k₀ k₁)
    (T : TwistedTwoBordism W W'' (h₀.trans k₀) (h₁.trans k₁)) : Prop :=
  ∃ (j : S.S → T.S) (j' : S'.S → T.S),
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ j ∧ IsClosedEmbedding j ∧
      (∀ x, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) j x)) ∧
    ContMDiff (𝓠 (n + 2)) (𝓠 (n + 2)) ∞ j' ∧ IsClosedEmbedding j' ∧
      (∀ x, Function.Injective (mfderiv (𝓠 (n + 2)) (𝓠 (n + 2)) j' x)) ∧
    range j ∪ range j' = univ ∧ range j ∩ range j' = range (j ∘ S.g₁) ∧
    j ∘ S.g₁ = j' ∘ S'.g₀ ∧ j ∘ S.g₀ = T.g₀ ∧ j' ∘ S'.g₁ = T.g₁ ∧
    ∃ (a : unitInterval) (σ σ' : unitInterval → unitInterval),
      Continuous σ ∧ StrictMono σ ∧ σ 0 = 0 ∧ σ 1 = a ∧
      Continuous σ' ∧ StrictMono σ' ∧ σ' 0 = a ∧ σ' 1 = 1 ∧
      j ∘ S.f₀ = T.f₀ ∘ Prod.map id σ ∧ j ∘ S.f₁ = T.f₁ ∘ Prod.map id σ ∧
      j' ∘ S'.f₀ ∘ Prod.map h₀.toDiffeomorph id = T.f₀ ∘ Prod.map id σ' ∧
      j' ∘ S'.f₁ ∘ Prod.map h₁.toDiffeomorph id = T.f₁ ∘ Prod.map id σ'

def IsHorizontalGluing {Y₂ Y₂' : ClosedOrientedManifold.{u} n} {V : Cobordism Y₁ Y₂}
    {V' : Cobordism Y₁' Y₂'} {X : Cobordism Y₀ Y₂} {X' : Cobordism Y₀' Y₂'}
    {h₂ : OrientedDiffeomorph Y₂ Y₂'} (S : TwistedTwoBordism W W' h₀ h₁)
    (S' : TwistedTwoBordism V V' h₁ h₂) (T : TwistedTwoBordism X X' h₀ h₂) (e₀ : W.W → X.W)
    (e₀' : V.W → X.W) (e₁ : W'.W → X'.W) (e₁' : V'.W → X'.W) : Prop :=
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

def IsCylinder {Y Y' : ClosedOrientedManifold.{u} n} {h : OrientedDiffeomorph Y Y'}
    {V : Cobordism Y Y} {V' : Cobordism Y' Y'} (S : TwistedTwoBordism V V' h h)
    (p : Diffeomorph (𝓑 n) (𝓑 n) (Y.carrier × unitInterval) V.W ∞)
    (p' : Diffeomorph (𝓑 n) (𝓑 n) (Y'.carrier × unitInterval) V'.W ∞) : Prop :=
  ∃ ψ : Diffeomorph ((𝓑 n).prod (𝓡∂ 1)) (𝓠 (n + 2))
      ((Y.carrier × unitInterval) × unitInterval) S.S ∞,
    ∀ y s t, S.g₀ (p (y, s)) = ψ ((y, s), 0) ∧ S.g₁ (p' (h.toDiffeomorph y, s)) = ψ ((y, s), 1) ∧
      S.f₀ (y, t) = ψ ((y, 0), t) ∧ S.f₁ (y, t) = ψ ((y, 1), t)

end TwistedTwoBordism

def TwistedTwoBordismClass (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁')
    (h₀ : OrientedDiffeomorph Y₀ Y₀') (h₁ : OrientedDiffeomorph Y₁ Y₁') :=
  Quot (TwistedTwoBordism.Isomorphic (W := W) (W' := W') (h₀ := h₀) (h₁ := h₁))

def TwistedTwoBordism.toClass {W : Cobordism Y₀ Y₁} {W' : Cobordism Y₀' Y₁'}
    {h₀ : OrientedDiffeomorph Y₀ Y₀'} {h₁ : OrientedDiffeomorph Y₁ Y₁'}
    (S : TwistedTwoBordism W W' h₀ h₁) : TwistedTwoBordismClass W W' h₀ h₁ :=
  Quot.mk _ S

structure CobordismSquare (W : Cobordism Y₀ Y₁) (W' : Cobordism Y₀' Y₁') where
  left : OrientedDiffeomorph Y₀ Y₀'
  right : OrientedDiffeomorph Y₁ Y₁'
  cls : TwistedTwoBordismClass W W' left right

end ClosedOrientedManifold

import Canon.Geometry.Manifold.Bordism.TwoBordism

open Set Topology Manifold
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

def TangentOrientation.IsFaceOrientation {n : ℕ} {S W : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanQuadrant (n + 2)) S] [IsManifold (𝓠 (n + 2)) 1 S] [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    (o : TangentOrientation (𝓠 (n + 2)) S (n + 2)) (g : W → S)
    (σ : ∀ w : W, Orientation ℝ (TangentSpace (𝓑 n) w) (Fin (n + 1))) : Prop :=
  ∀ w ∉ (𝓑 n).boundary W, ∀ (c : Module.Basis (Fin (n + 2)) ℝ (TangentSpace (𝓠 (n + 2)) (g w)))
    (e : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) w)),
    (∀ i, c i.castSucc = mfderiv (𝓑 n) (𝓠 (n + 2)) g w (e i)) →
    (∃ k, WithLp.ofLp (extChartAt (𝓠 (n + 2)) (g w) (g w)) k = 0 ∧
      WithLp.ofLp (c (Fin.last (n + 1))) k < 0) →
    (c.orientation = o.toFun (g w) ↔ e.orientation = σ w)

namespace ClosedOrientedManifold

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

structure OrientedTwoBordism (W₀ W₁ : Cobordism Y₀ Y₁) extends TwoBordism W₀ W₁ where
  orientation : TangentOrientation (𝓠 (n + 2)) S (n + 2)
  isFaceOrientation_g₀ : orientation.IsFaceOrientation g₀ fun w => -W₀.orientation.toFun w
  isFaceOrientation_g₁ : orientation.IsFaceOrientation g₁ W₁.orientation.toFun

variable {W₀ W₁ : Cobordism Y₀ Y₁}

def OrientedTwoBordism.Isomorphic (S S' : OrientedTwoBordism W₀ W₁) : Prop :=
  ∃ h : Diffeomorph (𝓠 (n + 2)) (𝓠 (n + 2)) S.S S'.S ∞,
    S.orientation.IsPreservedBy S'.orientation h ∧
      h ∘ S.g₀ = S'.g₀ ∧ h ∘ S.g₁ = S'.g₁ ∧ h ∘ S.f₀ = S'.f₀ ∧ h ∘ S.f₁ = S'.f₁

def OrientedTwoBordismClass (W₀ W₁ : Cobordism Y₀ Y₁) : Type (u + 1) :=
  Quot (OrientedTwoBordism.Isomorphic (W₀ := W₀) (W₁ := W₁))

def OrientedTwoBordism.toClass (S : OrientedTwoBordism W₀ W₁) : OrientedTwoBordismClass W₀ W₁ :=
  Quot.mk _ S

end ClosedOrientedManifold

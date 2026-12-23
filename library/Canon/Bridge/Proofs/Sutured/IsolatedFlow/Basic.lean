/-
Flows across a compact side from its negative to its positive part, with an isolated state.
-/
import Canon.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Side flows with an isolated state

A side flow runs across the compact side `0 ≤ h` with the function `s` on its edge: it leaves
where `s` is positive, enters where it is negative, touches the side from outside along the zeros
of `s`, and has linear zeros of index one below and of index two above the level zero of a height
that increases along it.  A state chooses one orbit between the two kinds of zeros for each zero.
A domain is an integer function, locally constant off the orbits that end or begin at zeros, and
its corner at a crossing is the alternating sum over the four quadrants.  A state is isolated
when no non-negative domain that vanishes next to the sutures goes from it or to it, other than
zero.  All this is read off the field, so it needs no surface.

## Main definitions

* `Canon.Sutured.SideFlow`, `SideFlow.IsState`, `SideFlow.IsDomain`, `SideFlow.IsIsolated`
* `Canon.Sutured.HasIsolatedFlow`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The derivative of a function along a field. -/
def rateAlong (X : N → EuclideanSpace ℝ (Fin 3)) (u : N → ℝ) (x : N) : ℝ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x (X x)

/-- The points of the open side on orbits that tend backwards to `p` inside it. -/
def unstableIn (h : N → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (p : N) : Set N :=
  {x | ∃ c : ℝ → N, IsMIntegralCurveOn (I := 𝓡 3) c (fun y => X y) (Iic 0) ∧
    (∀ t ∈ Iic (0 : ℝ), 0 < h (c t)) ∧ c 0 = x ∧ Tendsto c atBot (𝓝 p)}

/-- The points of the open side on orbits that tend forwards to `p` inside it. -/
def stableIn (h : N → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (p : N) : Set N :=
  {x | ∃ c : ℝ → N, IsMIntegralCurveOn (I := 𝓡 3) c (fun y => X y) (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), 0 < h (c t)) ∧ c 0 = x ∧ Tendsto c atTop (𝓝 p)}

/-- A flow across the side `0 ≤ h` from where `s < 0` on its edge to where `0 < s`. -/
structure SideFlow (o : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) where
  /-- The field. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- The height. -/
  height : N → ℝ
  /-- The number of zeros of each kind. -/
  size : ℕ
  /-- The zeros of index one. -/
  low : Fin size → N
  /-- The zeros of index two. -/
  high : Fin size → N
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ height
  injective : Function.Injective (Sum.elim low high)
  low_zero : ∀ i, 0 < h (low i) ∧ IsLinearZero field (low i) 1 ∧ height (low i) < 0
  high_zero : ∀ j, 0 < h (high j) ∧ IsLinearZero field (high j) 2 ∧ 0 < height (high j)
  zeros : ∀ x, 0 ≤ h x → field x = 0 → x ∈ range low ∪ range high
  increases : ∀ x, 0 ≤ h x → field x ≠ 0 → 0 < rateAlong field height x
  rate_edge : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h x = 0 → 0 < c x ∧ rateAlong field h x = -(c x * s x)
  rate_sign : ∀ x, h x = 0 → s x = 0 → 0 < rateAlong field s x
  height_edge : ∀ x, h x = 0 → (0 < height x ↔ 0 < s x) ∧ (height x = 0 ↔ s x = 0)
  no_low_low : ∀ i k, i ≠ k →
    Disjoint (unstableIn h field (low i)) (stableIn h field (low k))
  no_high_high : ∀ j k, j ≠ k →
    Disjoint (unstableIn h field (high j)) (stableIn h field (high k))
  /-- Where the disc out of a zero of index one meets that into one of index two there is a
  positive chart in which the orbits are vertical and the discs are the two coordinate planes. -/
  transverse : ∀ i j, ∀ p ∈ unstableIn h field (low i) ∩ stableIn h field (high j),
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
      (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = o.toFun p) ∧
      (∀ x ∈ e.source, 0 < h x ∧
        mfderiv (𝓡 3) (𝓡 3) e x (field x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∀ x ∈ e.source, (x ∈ unstableIn h field (low i) ↔ e x 1 = 0) ∧
        (x ∈ stableIn h field (high j) ↔ e x 0 = 0) ∧
        (∀ k, k ≠ i → x ∉ unstableIn h field (low k)) ∧
        (∀ k, k ≠ j → x ∉ stableIn h field (high k))

namespace SideFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} (F : SideFlow o h s)

/-- The points on orbits from a zero of index one to one of index two. -/
def connection (i j : Fin F.size) : Set N :=
  unstableIn h F.field (F.low i) ∩ stableIn h F.field (F.high j)

/-- The points of the open side off the zeros and the orbits that end or begin at one. -/
def regular : Set N :=
  {x | 0 < h x} \ ((⋃ i, unstableIn h F.field (F.low i) ∪ stableIn h F.field (F.low i)) ∪
    ⋃ j, unstableIn h F.field (F.high j) ∪ stableIn h F.field (F.high j))

/-- One orbit at every zero, from a zero of index one to one of index two. -/
def IsState (x : Set N) : Prop :=
  ∃ (σ : Equiv.Perm (Fin F.size)) (p : Fin F.size → N),
    (∀ i, p i ∈ F.connection i (σ i)) ∧
      x = ⋃ i, connectedComponentIn (F.connection i (σ i)) (p i)

open Classical in
/-- An integer function locally constant off the orbits at zeros, zero next to the sutures, whose
corners are the first state less the second. -/
def IsDomain (x y : Set N) (D : N → ℤ) : Prop :=
  (∀ q ∈ F.regular, ∀ᶠ r in 𝓝[F.regular] q, D r = D q) ∧
    (∀ q, h q = 0 → s q = 0 → ∀ᶠ r in 𝓝[F.regular] q, D r = 0) ∧
    ∀ i j, ∀ p ∈ F.connection i j,
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
        (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
          (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
            EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
          b.orientation = o.toFun p) ∧
        (∀ q ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e q (F.field q) = EuclideanSpace.single 2 (1 : ℝ) ∧
          (q ∈ unstableIn h F.field (F.low i) ↔ e q 1 = 0) ∧
          (q ∈ stableIn h F.field (F.high j) ↔ e q 0 = 0)) ∧
        ∃ v : Bool → Bool → ℤ,
          (∀ q ∈ e.source ∩ F.regular, e q 0 ≠ 0 → e q 1 ≠ 0 →
            D q = v (decide (0 < e q 0)) (decide (0 < e q 1))) ∧
          v true true - v false true - v true false + v false false =
            (if p ∈ x then 1 else 0) - (if p ∈ y then 1 else 0)

/-- No non-negative domain from or to the state, except zero. -/
def IsIsolated (x : Set N) : Prop :=
  F.IsState x ∧ ∀ (y : Set N) (D : N → ℤ), F.IsState y → (F.IsDomain x y D ∨ F.IsDomain y x D) →
    (∀ q ∈ F.regular, 0 ≤ D q) → ∀ q ∈ F.regular, D q = 0

end SideFlow

/-- Some flow across the side has an isolated state. -/
def HasIsolatedFlow (o : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) : Prop :=
  ∃ (F : SideFlow o h s) (x : Set N), F.IsIsolated x

end Canon.Sutured

/-
Two-forms and Hermitian line bundles on the space of connections of a surface bundle.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Forms and line bundles on the space of connections

The space `𝒜` of connections on a bundle over a surface is infinite dimensional, and objects on it
are smooth when their pullbacks along smooth families of connections are. In this sense a two-form
on `𝒜` is closed, and lines attached to the connections form a smooth Hermitian line bundle.

## Main definitions

* `ChernSimons.SurfaceBundle.IsClosedTwoForm`: a closed two-form on `𝒜`.
* `ChernSimons.SurfaceBundle.IsSmoothHermitianLineBundle`: a smooth Hermitian line bundle on `𝒜`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] (P : SurfaceBundle I G)

/-- The field `Ω` of bilinear forms on the tangent spaces `Ω¹(Σ; ad P)` of the space of
connections is a closed two-form: it is alternating, and along every smooth family `γ` of
connections with derivatives `d` the pulled back two-form `(x, y) ↦ Ω_γ(v) (d v x, d v y)` is
smooth and has exterior derivative zero.

See more: freed-classical-chern-simons p.22
See more: standard notion (closed two-form)
Convention: forms on the infinite-dimensional space of connections are smooth, and closed, when their pullbacks along smooth families with finite-dimensional parameters are. -/
def IsClosedTwoForm (Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ) : Prop :=
  (∀ A a, Ω A a a = 0) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection) (d : V → V → P.Variation),
    P.IsSmoothFamily γ → (∀ v u, P.HasVariation γ v u (d v u)) →
      (∀ x y : V, ContDiff ℝ ∞ fun v => Ω (γ v) (d v x) (d v y)) ∧
      ∀ v x y z : V, fderiv ℝ (fun v' => Ω (γ v') (d v' y) (d v' z)) v x +
        fderiv ℝ (fun v' => Ω (γ v') (d v' z) (d v' x)) v y +
        fderiv ℝ (fun v' => Ω (γ v') (d v' x) (d v' y)) v z = 0

/-- The lines `L_A` of the connections, their sets `unit A` of vectors of norm one and their
smooth sections `smooth γ` along families `γ` of connections form a smooth Hermitian line bundle
over the space of connections: the lines are one-dimensional, their unit vectors form circles,
along each smooth family some unit section `e` is a frame for the smooth sections, which are the
`f • e` with smooth `f`, and smooth sections pull back along smooth maps of parameters to smooth
sections.

See more: freed-classical-chern-simons p.17
See more: freed-classical-chern-simons p.22
Convention: the coefficient `f` is tested on smooth curves of parameters, which by Boman's theorem is smoothness. -/
def IsSmoothHermitianLineBundle (L : P.Connection → Type) [∀ A, AddCommGroup (L A)]
    [∀ A, Module ℂ (L A)] (unit : ∀ A, Set (L A))
    (smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), (∀ v, L (γ v)) → Prop) : Prop :=
  (∀ A, Module.finrank ℂ (L A) = 1 ∧
    ∃ u : L A, u ≠ 0 ∧ unit A = range fun c : Circle => (c : ℂ) • u) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), P.IsSmoothFamily γ →
      (∃ e : ∀ v, L (γ v), (∀ v, e v ∈ unit (γ v)) ∧ ∀ f : V → ℂ,
        smooth V γ (fun v => f v • e v) ↔
          ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t)) ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (r : W → V),
        ContDiff ℝ ∞ r → ∀ σ, smooth V γ σ → smooth W (fun w => γ (r w)) fun w => σ (r w)

end ChernSimons.SurfaceBundle

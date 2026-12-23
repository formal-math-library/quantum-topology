/-
Lefschetz families of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology

/-!
# Lefschetz families of stable curves

In a family of curves that acquire nodes, the total space is a complex manifold and the projection
is a submersion except at the nodes of the fibres. There it is `(x, y) ↦ t = xy`, with a local
coordinate `t` on the base, so that the curves with this node are those over `t = 0`.

## Main definitions

* `StableNodalCurve.IsNodeProjection π x`: near the point `x` the map `π` is `(x, y) ↦ xy`, with
  parameters.
* `StableNodalCurve.IsLefschetzFamily d C`: the stable curves `C b` are the fibres of a holomorphic
  Lefschetz fibration over the unit ball of `ℂ^d`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableNodalCurve

variable {g n d : ℕ}

/-- Near the point `x` of the complex manifold `E` the map `π` to `ℂ^d` is the standard family of
curves with a node: in holomorphic coordinates of `E` and of `ℂ^d` one coordinate of the base is the
product of two coordinates of `E`, and the others are the remaining coordinates of `E`. -/
def IsNodeProjection {E : Type*} [TopologicalSpace E] [ChartedSpace (Fin (d + 1) → ℂ) E]
    (π : E → Fin d → ℂ) (x : E) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E,
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (Fin d → ℂ), ∃ k : Fin d,
      x ∈ e.source ∧ MapsTo π e.source c.source ∧ ∀ y ∈ e.source, ∀ j, c (π y) j =
        if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc

/-- The stable curves `C b` are the fibres of a **holomorphic Lefschetz fibration** over the unit
ball of `ℂ^d`: there are a complex manifold `E` of dimension `d + 1` and a proper holomorphic map to
the ball that is a submersion except at some points, near which it is `(x, y) ↦ t = xy` for a local
coordinate `t` on the base, with the other coordinates as parameters. The fibre at `b` is the nodal
curve `C b`: it is the image of a holomorphic immersion of the normalisation that identifies the two
branches of every node and no other points. The marked points are `n` holomorphic sections.

See more: teleman-five-lectures-tft p.5 -/
def IsLefschetzFamily (d : ℕ) (C : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ChartedSpace (Fin (d + 1) → ℂ) E)
    (_ : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E) (π : E → Fin d → ℂ)
    (σ : Fin n → (Fin d → ℂ) → E) (i : ∀ b, (C b).carrier → E),
    range π ⊆ Metric.ball 0 1 ∧ MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π ∧
    (∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
      IsNodeProjection π x) ∧
    (∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Metric.ball 0 1 → IsCompact (π ⁻¹' K)) ∧
    (∀ j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (σ j) (Metric.ball 0 1) ∧
      ∀ b ∈ Metric.ball (0 : Fin d → ℂ) 1, π (σ j b) = b) ∧
    ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) ∧
      (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) x)) ∧
      (∀ x y, i b x = i b y ↔ (C b).toGlued x = (C b).toGlued y) ∧
      range (i b) = π ⁻¹' {(b : Fin d → ℂ)} ∧ ∀ j, i b ((C b).mark j) = σ j b

end StableNodalCurve

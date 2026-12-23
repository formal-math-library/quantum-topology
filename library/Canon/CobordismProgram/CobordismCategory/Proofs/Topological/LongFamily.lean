import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.CobordismProgram.Submanifolds.Proofs.Family

/-!
# Families of long manifolds over a tangential structure

A family of long manifolds in `ℝ^(N+1)` with a continuous lift of its Gauss maps through a map to
the infinite Grassmannian, and the graphs of the lifts over the single parameters.

## Main definitions

* `CobordismProgram.Topological.IsLongFamily`: such families.
* `CobordismProgram.Topological.liftGraph`: the graph over a parameter.
* `CobordismProgram.Topological.IsInvariantAt`: invariance in time near a given time.
-/

open Set Filter TopCat CobordismProgram.Submanifolds Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N : ℕ} {Y : Type} [TopologicalSpace Y] {T : Type} [TopologicalSpace T]

/-- The sets `{e | (e, s) ∈ S}` are closed `d`-dimensional submanifolds of `ℝ^(N+1)`, continuous
in `s` and bounded over bounded times, and `g` is a continuous lift of their Gauss maps. -/
structure IsLongFamily (η : C(Y, infiniteGrassmannian d))
    (S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)) (g : S → Y) : Prop where
  isFibrewiseSubmanifold : IsFibrewiseSubmanifold d S
  isClosed : IsClosed S
  exists_bound : ∀ (s₀ : T) (r : ℝ), ∃ C : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ e, (e, s) ∈ S → |e 0| ≤ r →
    ∀ i : Fin N, |e i.succ| ≤ C
  continuous : Continuous g
  plane_eq : ∀ q : S, (η (g q)).1 =
    (tangentSpan {e | (e, q.1.2) ∈ S} q.1.1).map (finiteCoordinates (N + 1))

variable {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)}

/-- The graph in `ℝ^∞` of the map `g` over the parameter `s`. -/
def liftGraph (g : S → Y) (s : T) : Set ((ℕ →₀ ℝ) × Y) :=
  {z | ∃ (e : EuclideanSpace ℝ (Fin (N + 1))) (h : (e, s) ∈ S),
    z = (finiteCoordinates (N + 1) e, g ⟨(e, s), h⟩)}

/-- Over `s` the set `S` and the map `g` are invariant under translations in time within distance
`ε` of the time `c`. -/
def IsInvariantAt (g : S → Y) (ε : ℝ) (s : T) (c : ℝ) : Prop :=
  ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (x : ℝ), |e 0 - c| < ε → |e 0 + x - c| < ε →
    ((e + EuclideanSpace.single 0 x, s) ∈ S ↔ (e, s) ∈ S) ∧
      ∀ h h', g ⟨(e + EuclideanSpace.single 0 x, s), h'⟩ = g ⟨(e, s), h⟩

omit [TopologicalSpace Y] [TopologicalSpace T] in
/-- Invariance near a time holds nearer to it. -/
theorem IsInvariantAt.anti {g : S → Y} {ε ε' : ℝ} {s : T} {c : ℝ} (h : IsInvariantAt g ε' s c)
    (hε : ε ≤ ε') : IsInvariantAt g ε s c :=
  fun e x h₁ h₂ ↦ h e x (h₁.trans_le hε) (h₂.trans_le hε)

end CobordismProgram.Topological

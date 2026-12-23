/-
Semilinear flows with a radius that decays at a given rate.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Basic

/-!
# Semilinear flows with a radius

The solutions of a semilinear equation may have a *radius* which changes at a rate that depends on
the point.  A hill is a further term in the direction of the radius, a function of the radius which
is zero outside a small ball.  Solutions near a given path then solve the equation with a hill if
and only if they solve one with a small term, a map of paths: the radius is a solution of a scalar
equation with given behaviour at the ends.

## Main definitions

* `SemilinearFlow.IsRadiusOn k δ Λ I r`: the radii of paths with given rates.
* `SemilinearFlow.IsRadialFlow b lam J U N Λ ρ E`: flows with a radius.
* `SemilinearFlow.innerTerm`, `SemilinearFlow.hillTerm`: the terms of the equation where the radius
  decays by itself, and with a hill.
* `SemilinearFlow.ReplacesTerm`: maps of paths which replace the terms of equations near a path.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

/-- At the times in `I` the function `r` is the radius of a path with the rates `Λ`, on a hill with
the profile `k` and the radius `δ`. -/
structure IsRadiusOn (k : ℝ → ℝ) (δ : ℝ) (Λ : ℝ → ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop where
  pos (t : ℝ) : t ∈ I → 0 < r t
  hasDerivWithinAt (t : ℝ) : t ∈ I →
    HasDerivWithinAt r (-(Λ t + k (r t ^ 2 / δ ^ 2)) * r t) I t

variable {ι H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (J : H →L[ℝ] H)

/-- The solutions of `y' + D y + N ε y = 0` have a radius `ρ` which changes at the rate `-Λ ε`, and
the vectors `E` change the radius only. -/
structure IsRadialFlow (U : Set H) (N : P → H → H) (Λ : P → H → ℝ) (ρ : H → ℝ) (E : H → H) :
    Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ (fun p : P × H => (N p.1 p.2, Λ p.1 p.2, ρ p.2, E p.2)) (univ ×ˢ U)
  rotate_mem (θ : ℝ) {x : H} : x ∈ U → rotate J θ x ∈ U
  apply_rotate (ε : P) (θ : ℝ) {x : H} : x ∈ U → N ε (rotate J θ x) = rotate J θ (N ε x) ∧
    Λ ε (rotate J θ x) = Λ ε x ∧ ρ (rotate J θ x) = ρ x ∧ E (rotate J θ x) = rotate J θ (E x)
  hasDerivAt (ε : P) {f g : ℝ → ℝ} {y : ℝ → H} : Continuous f → Continuous g → Continuous y →
    (∀ t, y t ∈ U) → IsSolution b lam (fun t => -(N ε (y t) + f t • E (y t) + g t • J (y t))) y →
      ∀ t, HasDerivAt (fun t => ρ (y t)) (-(Λ ε (y t) * ρ (y t) + f t)) t

/-- The term of the equation where the radius decays by itself. -/
def innerTerm (N : P → H → H) (Λ : P → H → ℝ) (ρ : H → ℝ) (E : H → H) (ε : P) (x : H) : H :=
  N ε x + ((1 - Λ ε x) * ρ x) • E x

/-- The term of the equation with a hill of the profile `k` and the radius `p.2`. -/
def hillTerm (N : P → H → H) (ρ : H → ℝ) (E : H → H) (k : ℝ → ℝ) (p : P × ℝ) (x : H) : H :=
  N p.1 x + (k (ρ x ^ 2 / p.2 ^ 2) * ρ x) • E x

/-- The maps `M i` of bounded paths tend to the term `N` near `y`, with their Lipschitz constants,
and their equations have the solutions of the terms `W i` with the property `Q i`, also if these
are turned. -/
structure ReplacesTerm {ι' : Type*} (N : H → H) (y : ℝ →ᵇ H) (l : Filter ι') (W : ι' → H → H)
    (Q : ι' → (ℝ →ᵇ H) → Prop) (r : ℝ) (M : ι' → (ℝ →ᵇ H) → ℝ →ᵇ H) : Prop where
  pos : 0 < r
  eventually_norm_le (η : ℝ) : 0 < η → ∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ z' ∈ closedBall y r, ∀ t,
    ‖M i z t - N (z t)‖ ≤ η ∧ ‖M i z t - N (z t) - (M i z' t - N (z' t))‖ ≤ η * ‖z - z'‖
  eventually_iff : ∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ g : ℝ → ℝ, Continuous g →
    (IsSolution b lam (fun t => -(M i z t + g t • J (z t))) z ↔
      IsSolution b lam (fun t => -(W i (z t) + g t • J (z t))) z ∧ Q i z)

end SemilinearFlow

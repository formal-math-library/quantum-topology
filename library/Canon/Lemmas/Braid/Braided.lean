/-
Links braided about the vertical axis, with the vertical field.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.Framed

/-!
# Braided links and the vertical field

A link in `ℝ³` is braided about the vertical axis if every component turns counterclockwise
around the axis at every time.  The tangent lines of such a link are never vertical, so the
constant vertical vector is a normal field on it: the blackboard framing of the projection along
the axis.

## Main definitions and results

* `Braid.IsBraided L`: the angular velocity `x y' - y x'` of every component of `L` is positive.
* `Braid.upright L h`: the braided link `L` with the vertical field.
* `Braid.IsClosedBraid.isBraided`: closed braids of words are braided.
* `Braid.IsKinkWindow`: a stretch of a component of a braided link that runs along a helix on a
  thin cylinder around the axis, inside of which there is nothing else; this is where a turn
  around the axis can be added to the component.
-/

open scoped Manifold ContDiff

namespace Braid

variable {m : ℕ}

/-- The link `L` in `ℝ³` is braided about the vertical axis: seen from above, every component
turns counterclockwise around the axis at every time, that is, its angular velocity
`x y' - y x'` is positive. -/
def IsBraided (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    Prop :=
  ∀ i t, 0 < L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0

/-- The vertical unit vector is not a multiple of a velocity `v` at a point `p` about which the
angular velocity `p₀ v₁ - p₁ v₀` is positive. -/
theorem single_ne_smul_of_pos {p v : EuclideanSpace ℝ (Fin 3)} (h : 0 < p 0 * v 1 - p 1 * v 0)
    (c : ℝ) : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • v := by
  intro hc
  have h0 : c * v 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
    simpa using this.symm
  have h1 : c * v 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
    simpa using this.symm
  have h2 : c * v 2 = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
    simpa using this.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h2
  have h0' : v 0 = 0 := by simpa [hc0] using h0
  have h1' : v 1 = 0 := by simpa [hc0] using h1
  rw [h0', h1'] at h
  simp at h

/-- No tangent line of a braided link is vertical. -/
theorem IsBraided.not_tangent
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided L) (i : Fin m) (t c : ℝ) :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L i) t :=
  single_ne_smul_of_pos (h i t) c

/-- A braided link with the vertical field: the blackboard framing of its projection along the
axis. -/
noncomputable def upright
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m :=
  Knot.FramedLink.blackboard L (EuclideanSpace.single 2 1) h.not_tangent

/-- The link under a braided link with the vertical field. -/
@[simp] theorem upright_toLink
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) : (upright L h).toLink = L := rfl

/-- The field of a braided link with the vertical field. -/
@[simp] theorem upright_framing
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) (i : Fin m) (t : ℝ) :
    (upright L h).framing i t = EuclideanSpace.single 2 1 := rfl

/-- A braided link with the vertical field carries the blackboard framing along the axis. -/
theorem isBlackboard_upright
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) : (upright L h).IsBlackboard :=
  fun _ _ => rfl

/-- A closed braid of a word is braided about the axis. -/
theorem IsClosedBraid.isBraided {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : IsBraided L :=
  fun c t => h.angular_velocity_pos c t

/-- `IsKinkWindow K c d ρ₀ ζ₀ κ t₀ t₁` says that, for the parameters `t` between `t₀` and `t₁`,
the component `c` of the link `K` runs along a helix on the cylinder of radius `ρ₀` around the
vertical axis, at the angle `d * t` and the height `ζ₀ + κ * t`, rising or descending according
to the sign of `κ ≠ 0`; and that no other point of `K` lies in the solid cylinder of radius `ρ₀`.
The parameters `t₀ < t₁` lie strictly inside one period, and `d` is a positive integer. -/
structure IsKinkWindow
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) (c : Fin m)
    (d : ℕ) (ρ₀ ζ₀ κ t₀ t₁ : ℝ) : Prop where
  /-- The radius of the cylinder is positive. -/
  radius_pos : 0 < ρ₀
  /-- The angular speed is positive. -/
  speed_pos : 0 < d
  /-- The helix is not horizontal. -/
  slope_ne_zero : κ ≠ 0
  /-- The stretch starts after the parameter `0`. -/
  start_pos : 0 < t₀
  /-- The stretch is not empty. -/
  start_lt_end : t₀ < t₁
  /-- The stretch ends before the parameter `2π`. -/
  end_lt : t₁ < 2 * Real.pi
  /-- On the stretch the component runs along the helix. -/
  arc : ∀ t ∈ Set.Icc t₀ t₁, K c t = ClosedBraid.cyl (ρ₀, ζ₀ + κ * t) (d * t)
  /-- Only the stretch meets the solid cylinder. -/
  free : ∀ (c' : Fin m) (t' : ℝ), K c' t' 0 ^ 2 + K c' t' 1 ^ 2 ≤ ρ₀ ^ 2 →
    c' = c ∧ ∃ k : ℤ, t' - k * (2 * Real.pi) ∈ Set.Icc t₀ t₁

end Braid

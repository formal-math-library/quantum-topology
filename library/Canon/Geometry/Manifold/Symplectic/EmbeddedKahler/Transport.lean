/-
Symplectic parallel transport in families of Kähler submanifolds of a Hermitian vector space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Mathlib.Topology.Order.Basic

/-!
# Rescaled parallel transport and relative vanishing cycles

A family `F s` of complex submanifolds of a Hermitian vector space sweeps out the total space of
a family over the interval, with the restricted Kähler form.  Horizontal vectors are orthogonal
to the fibres.  The rescaled transport subtracts the multiple `σ` of the fibrewise Liouville
field from the horizontal field, which keeps a sublevel set of `‖·‖² / 4` invariant, and then
follows the Liouville flow of the last fibre for the time `σ`.  Following horizontal lines into
the critical set of a singular last fibre gives relative vanishing cycles.

## Main definitions

* `EmbeddedKahler.IsTransportLine F σ u I`: `u` is an integral curve over the times `I`.
* `EmbeddedKahler.IsRescaledTransport F c σ U`: rescaled transport, with its paths, at the level
  `c` of `‖·‖² / 4`.
* `EmbeddedKahler.IsRelativeVanishingCycle F K s₀ L`.
-/

open Set Filter
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The curve `u`, over the set `I` of times, is an integral curve of the parallel transport field
of the family `F` minus `σ` times the fibrewise gradient of `‖·‖² / 4`: it lies in `F s` at the
time `s`, and its velocity there plus `σ` times half its position is orthogonal to the tangent
space of `F s`.  For `σ = 0` it is a horizontal lift, naive parallel transport.  Over a path in the
base of a holomorphic map these are the integral curves of the source's field, written out in
`EmbeddedKahler.isTransportLine_preimage_iff`.

See more: seidel-smith-link-invariant-symplectic p.21
Convention: the Kähler potential is `‖y‖² / 4`; a velocity of a curve with `u s ∈ F s` has its component across the fibres given by the family, so orthogonality determines it. -/
def IsTransportLine (F : ℝ → Set E) (σ : ℝ) (u : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, u s ∈ F s ∧ ∃ V, HasDerivWithinAt u V I s ∧
    ∀ w ∈ tangent (F s) (u s), ⟪V + ((σ / 2 : ℝ) : ℂ) • u s, w⟫_ℂ = 0

/-- The curve `u`, over the set `I` of times, is an integral curve of the Liouville vector field
of the submanifold `Y`, the orthogonal projection of half the position to the tangent space.  On a
regular fibre of a holomorphic map this field is the gradient of the potential `‖·‖² / 4`
(`EmbeddedKahler.isLiouvilleLine_preimage_iff`).

See more: seidel-smith-link-invariant-symplectic p.21
Convention: the exhausting Kähler potential `ψ` is `‖y‖² / 4`, whose gradient on the vector space is half the position. -/
def IsLiouvilleLine (Y : Set E) (u : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, u s ∈ Y ∧ ∃ V ∈ tangent Y (u s), HasDerivWithinAt u V I s ∧
    ∀ w ∈ tangent Y (u s), ⟪V - ((1 / 2 : ℝ) : ℂ) • u s, w⟫_ℂ = 0

/-- The transport field of the family `F` minus `σ` times the fibrewise Liouville field points
into the sublevel set `{ψ ≤ c}` along its boundary: at each time in `[0, 1]` the vector of the field
at a point with `ψ = c`, given as the velocity of some curve in the family, lowers `ψ`. -/
def IsInwardAtLevel (F : ℝ → Set E) (c σ : ℝ) : Prop :=
  ∀ u : ℝ → E, (∀ r ∈ Icc (0 : ℝ) 1, u r ∈ F r) → ∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ ^ 2 / 4 = c →
    ∀ V, HasDerivWithinAt u V (Icc 0 1) s →
      (∀ w ∈ tangent (F s) (u s), ⟪V + ((σ / 2 : ℝ) : ℂ) • u s, w⟫_ℂ = 0) →
        RCLike.re ⟪u s, V⟫_ℂ < 0

/-- Near the time `s` and the point `y` the sets `F r`, for the times `r` in `I`, are the zero
sets of the functions `g (r, ·)`, which are holomorphic and depend smoothly on the time. -/
def IsEquationAt (F : ℝ → Set E) (I : Set ℝ) (s : ℝ) (y : E) {k : ℕ} (g : ℝ × E → Fin k → ℂ) :
    Prop :=
  ∀ᶠ p in 𝓝 (s, y), ContDiffAt ℝ ∞ g p ∧ DifferentiableAt ℂ (fun x => g (p.1, x)) p.2 ∧
    (p.1 ∈ I → (p.2 ∈ F p.1 ↔ g p = 0))

/-- Near the time `s` and the point `y` the sets `F r`, for the times `r` in `I`, are the fibres of
a holomorphic submersion over a path: they have equations that are independent at `y`. -/
def IsSmoothFamilyAt (F : ℝ → Set E) (I : Set ℝ) (s : ℝ) (y : E) : Prop :=
  ∃ (k : ℕ) (g : ℝ × E → Fin k → ℂ), IsEquationAt F I s y g ∧
    Function.Surjective (fderiv ℂ (fun x => g (s, x)) y)

/-- The point `y` of `F s` is a critical point of a holomorphic map whose fibres over a path are
near `y` the sets `F r`, for the times `r` in `I`: their equations are independent at the points
before the time `s`, but not at `y`. -/
def IsCriticalAt (F : ℝ → Set E) (I : Set ℝ) (s : ℝ) (y : E) : Prop :=
  y ∈ F s ∧ ∃ (k : ℕ) (g : ℝ × E → Fin k → ℂ), IsEquationAt F I s y g ∧
    ¬ Function.Surjective (fderiv ℂ (fun x => g (s, x)) y) ∧
    ∀ᶠ p in 𝓝 (s, y), p.1 ∈ I → p.1 < s → p.2 ∈ F p.1 →
      Function.Surjective (fderiv ℂ (fun x => g (p.1, x)) p.2)

/-- Rescaled symplectic parallel transport at the level `c` of `ψ = ‖·‖² / 4`, along a path whose
fibres are the `F s` with `s` in `[0, 1]`, given with its paths `U y`.  The fibres form a smooth
family of complex submanifolds on which `ψ` is proper, and `c` is above all critical values of `ψ`
on them.  The rescaling `σ` is so large that the transport field minus `σ` times the fibrewise
Liouville field lowers `ψ` wherever `ψ = c`.  From each point `y` of the first fibre with
`ψ y ≤ c` the path follows this field for times in `[0, 1]`, so stays in `{ψ ≤ c}`, and then the
Liouville flow of the last fibre for the time `σ`.  The transport map is `y ↦ U y (1 + σ)`.  Over a
path in the base of a holomorphic map these are the source's vector fields and flows, written out in
`EmbeddedKahler.isRescaledTransport_preimage_iff`.  On the fibres of the slice it exists, is a
symplectic embedding, and changes with `c`, `σ` and the path by Hamiltonian isotopies:
`EmbeddedKahler.exists_isRescaledTransport_fibre`,
`EmbeddedKahler.IsRescaledTransport.exists_symplectic_fibre`,
`EmbeddedKahler.IsRescaledTransport.exists_isHamiltonianFlow_fibre`.  For another Kähler potential
see `KahlerPotential.isRescaledTransport_flat_iff`.

See more: seidel-smith-link-invariant-symplectic p.21
Convention: the exhausting function is `ψ = ‖y‖² / 4` on the embedded fibres, and `c` is a level of `ψ`; the fibration over the path is given by its fibres; the intermediate maps are those of the paths at earlier times. -/
structure IsRescaledTransport (F : ℝ → Set E) (c σ : ℝ) (U : E → ℝ → E) : Prop where
  isSmoothFamilyAt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Icc 0 1) s y
  isCompact_sublevel (a : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ ‖p.2‖ ^ 2 / 4 ≤ a}
  level_pos : 0 < c
  critical_lt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s,
    (∀ w ∈ tangent (F s) y, RCLike.re ⟪y, w⟫_ℂ = 0) → ‖y‖ ^ 2 / 4 < c
  rescaling_pos : 0 < σ
  isInwardAtLevel : IsInwardAtLevel F c σ
  start : ∀ y ∈ F 0, ‖y‖ ^ 2 / 4 ≤ c → U y 0 = y
  isTransportLine : ∀ y ∈ F 0, ‖y‖ ^ 2 / 4 ≤ c → IsTransportLine F σ (U y) (Icc 0 1)
  isLiouvilleLine : ∀ y ∈ F 0, ‖y‖ ^ 2 / 4 ≤ c → IsLiouvilleLine (F 1) (U y) (Icc 1 (1 + σ))

/-- The points of `F s₀` whose horizontal lines up to times before `1` converge, as the time
tends to `1`, to a point of `K`. -/
def vanishingSet (F : ℝ → Set E) (K : Set E) (s₀ : ℝ) : Set E :=
  {y | ∃ u : ℝ → E, u s₀ = y ∧ IsTransportLine F 0 u (Ico s₀ 1) ∧
    ∃ k ∈ K, Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 k)}

/-- The relative vanishing cycle `L`, in the fibre `F s₀` over a time `s₀ < 1` of a path into a
critical value, of the compact set `K` of critical points in the last fibre `F 1`: the points of
`F s₀` that naive parallel transport carries, as the time tends to `1`, to a point of `K`.  The
fibres before the time `1` form a smooth family.  In the setting of Seidel and Smith these are the
points of the fibre that the flow of minus the gradient carries into `K`, and there is one such `L`
(`FurtherNotions.VanishingCycle.isRelativeVanishingCycle_quadric_iff`).

See more: seidel-smith-link-invariant-symplectic p.23
Convention: `F` is any smooth family, for the source's fibres of `π` over a path; `K` need not be Lagrangian; a line from a point means that transport is defined near it; the source takes times near `1`, here every time `s₀ < 1` with smooth fibres from then on is allowed. -/
structure IsRelativeVanishingCycle (F : ℝ → Set E) (K : Set E) (s₀ : ℝ) (L : Set E) : Prop where
  lt_one : s₀ < 1
  isSmoothFamilyAt : ∀ s ∈ Ico s₀ 1, ∀ y ∈ F s, IsSmoothFamilyAt F (Ico s₀ 1) s y
  isCompact : IsCompact K
  isCriticalAt : ∀ y ∈ K, IsCriticalAt F (Icc s₀ 1) 1 y
  eq_vanishingSet : L = vanishingSet F K s₀

end EmbeddedKahler

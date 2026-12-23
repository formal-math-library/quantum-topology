/-
3-cocycles of a group with values in a commutative group with trivial action.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.End

/-!
# Multiplicative 3-cocycles

For a group `G` and a commutative group `M`, written multiplicatively and with `G` acting
trivially, this file has the conditions on a function `ω : G → G → G → M` that are used to
twist associativity constraints.

* `groupCohomology.IsMulCocycle₃B ω`: the 3-cocycle equation.
* `groupCohomology.IsNormalizedMulCocycle₃ ω`: a 3-cocycle with `ω g 1 h = 1`.
* `groupCohomology.mulCocyclesOf₃ ρ`: the group of all 3-cocycles with values in `M` on which
  `G` acts through `ρ : G →* MulAut M`, under pointwise multiplication.
* `groupCohomology.mulCocycles₃ G M`: the group of all 3-cocycles for the trivial action.

Mathlib states the cocycle conditions of degrees one and two in the same namespace
(`groupCohomology.IsMulCocycle₁`, `groupCohomology.IsMulCocycle₂`), on uncurried functions and
with an action of `G` on `M`.
-/

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- A function `ω : G → G → G → M` on a group `G` with values in a commutative group `M`
(multiplicative, trivial action of `G`) is a 3-cocycle when
`ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄`
for all `g₁ g₂ g₃ g₄`.

See more: egno-tensor-categories p.45 -/
def IsMulCocycle₃B (ω : G → G → G → M) : Prop :=
  ∀ g₁ g₂ g₃ g₄ : G,
    ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄

/-- A 3-cocycle `ω` is normalized when `ω g 1 h = 1` for all `g h`: it is trivial as soon as
its middle argument is the identity of the group.

See more: egno-tensor-categories p.45 -/
def IsNormalizedMulCocycle₃ (ω : G → G → G → M) : Prop :=
  IsMulCocycle₃B ω ∧ ∀ g h : G, ω g 1 h = 1

theorem isMulCocycle₃_one : IsMulCocycle₃B (1 : G → G → G → M) := by
  intro g₁ g₂ g₃ g₄
  simp

theorem IsMulCocycle₃B.mul {ω ω' : G → G → G → M} (h : IsMulCocycle₃B ω)
    (h' : IsMulCocycle₃B ω') : IsMulCocycle₃B (ω * ω') := by
  intro g₁ g₂ g₃ g₄
  simp only [Pi.mul_apply]
  calc ω (g₁ * g₂) g₃ g₄ * ω' (g₁ * g₂) g₃ g₄ * (ω g₁ g₂ (g₃ * g₄) * ω' g₁ g₂ (g₃ * g₄))
      = ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) *
          (ω' (g₁ * g₂) g₃ g₄ * ω' g₁ g₂ (g₃ * g₄)) := mul_mul_mul_comm _ _ _ _
    _ = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄ *
          (ω' g₁ g₂ g₃ * ω' g₁ (g₂ * g₃) g₄ * ω' g₂ g₃ g₄) := by rw [h, h']
    _ = ω g₁ g₂ g₃ * ω' g₁ g₂ g₃ * (ω g₁ (g₂ * g₃) g₄ * ω' g₁ (g₂ * g₃) g₄) *
          (ω g₂ g₃ g₄ * ω' g₂ g₃ g₄) := by
        rw [mul_mul_mul_comm (ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄),
          mul_mul_mul_comm (ω g₁ g₂ g₃)]

theorem IsMulCocycle₃B.inv {ω : G → G → G → M} (h : IsMulCocycle₃B ω) : IsMulCocycle₃B ω⁻¹ := by
  intro g₁ g₂ g₃ g₄
  simp only [Pi.inv_apply]
  rw [← mul_inv, ← mul_inv, ← mul_inv, h]

/-- The group of 3-cocycles of a group `G` with coefficients in a commutative group `M`, written
multiplicatively, on which `G` acts by automorphisms through `ρ`: the functions
`ω : G → G → G → M` with
`ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄)`
for all `g₁ g₂ g₃ g₄`, under pointwise multiplication. This is the kernel of the differential
of the standard complex of `G` with coefficients in `M`, in multiplicative notation.

See more: egno-tensor-categories p.61
See more: egno-tensor-categories p.25 -/
def mulCocyclesOf₃ (ρ : G →* MulAut M) : Subgroup (G → G → G → M) where
  carrier := {ω | ∀ g₁ g₂ g₃ g₄ : G,
    ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄)}
  mul_mem' := by
    intro ω ω' h h' g₁ g₂ g₃ g₄
    simp only [Pi.mul_apply, map_mul]
    calc ω (g₁ * g₂) g₃ g₄ * ω' (g₁ * g₂) g₃ g₄ * (ω g₁ g₂ (g₃ * g₄) * ω' g₁ g₂ (g₃ * g₄))
        = ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) *
            (ω' (g₁ * g₂) g₃ g₄ * ω' g₁ g₂ (g₃ * g₄)) := mul_mul_mul_comm _ _ _ _
      _ = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄) *
            (ω' g₁ g₂ g₃ * ω' g₁ (g₂ * g₃) g₄ * ρ g₁ (ω' g₂ g₃ g₄)) := by rw [h, h']
      _ = ω g₁ g₂ g₃ * ω' g₁ g₂ g₃ * (ω g₁ (g₂ * g₃) g₄ * ω' g₁ (g₂ * g₃) g₄) *
            (ρ g₁ (ω g₂ g₃ g₄) * ρ g₁ (ω' g₂ g₃ g₄)) := by
          rw [mul_mul_mul_comm (ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄),
            mul_mul_mul_comm (ω g₁ g₂ g₃)]
  one_mem' := by
    intro g₁ g₂ g₃ g₄
    simp only [Pi.one_apply, mul_one, map_one]
  inv_mem' := by
    intro ω h g₁ g₂ g₃ g₄
    simp only [Pi.inv_apply, map_inv]
    rw [← mul_inv, ← mul_inv, ← mul_inv, h]

theorem mem_mulCocyclesOf₃ {ρ : G →* MulAut M} {ω : G → G → G → M} :
    ω ∈ mulCocyclesOf₃ ρ ↔ ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
      ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ρ g₁ (ω g₂ g₃ g₄) :=
  Iff.rfl

/-- The group of 3-cocycles on a group `G` with values in a commutative group `M` written
multiplicatively, on which `G` acts trivially: the functions `ω : G → G → G → M` satisfying
the 3-cocycle equation `IsMulCocycle₃B`, under pointwise multiplication. It is the group
`mulCocyclesOf₃` of the trivial action.

Convention: the group acts trivially on the coefficients, the setting of the cited Example 2.3.8, whose coefficients are an abelian group with no action and whose cocycle equation is (2.18); for a module with trivial action this is the group Z^3(G, A) of the standard complex, written multiplicatively.

See more: egno-tensor-categories p.45 -/
def mulCocycles₃ (G M : Type*) [Group G] [CommGroup M] : Subgroup (G → G → G → M) :=
  mulCocyclesOf₃ (1 : G →* MulAut M)

theorem mem_mulCocycles₃ {ω : G → G → G → M} : ω ∈ mulCocycles₃ G M ↔ IsMulCocycle₃B ω :=
  Iff.rfl

/-- A 3-cocycle takes the value `1` at `(1, 1, 1)`. -/
theorem IsMulCocycle₃B.map_one_one_one {ω : G → G → G → M} (h : IsMulCocycle₃B ω) :
    ω 1 1 1 = 1 := by
  have h1 := h 1 1 1 1
  simp only [mul_one] at h1
  have h2 : ω 1 1 1 * ω 1 1 1 * 1 = ω 1 1 1 * ω 1 1 1 * ω 1 1 1 := by rw [mul_one]; exact h1
  exact (mul_left_cancel h2).symm

/-- For a 3-cocycle, `ω g 1 h = ω g 1 1 * ω 1 1 h`. -/
theorem IsMulCocycle₃B.map_one_mid {ω : G → G → G → M} (h : IsMulCocycle₃B ω) (g g' : G) :
    ω g 1 g' = ω g 1 1 * ω 1 1 g' := by
  have h1 := h g 1 1 g'
  simp only [mul_one, one_mul] at h1
  have h2 : ω g 1 g' * ω g 1 g' = ω g 1 g' * (ω g 1 1 * ω 1 1 g') := by
    rw [h1, mul_comm (ω g 1 1) (ω g 1 g'), mul_assoc]
  exact mul_left_cancel h2

end groupCohomology

import Canon.Algebra.Vertex.FreeBoson.RationalTorus
import Canon.Algebra.Vertex.FreeBoson.ZTwoOrbifold
import Mathlib.Algebra.GroupWithZero.Units.Fintype

noncomputable section

open Complex MvPolynomial

namespace FreeBoson.ZTwoOrbifold

/-- The involution `ι : φ ↦ -φ` on untwisted ⊕ twisted states: `Π₁` (charge conjugation) on the
untwisted states and `(-1)^N` on the twisted ones, whose ground states `σ₁, σ₂` are even.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.1, unnumbered, prose, p. 105.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
def involution : Module.End ℂ (StateSpace × TwistedStateSpace) :=
  (projection 0).prodMap twistedParity

/-- The `ℤ₂` orbifold model of the boson `φ ∼ φ + 2πR` by `ι : φ ↦ -φ`, as its space of states:
the `ι`-invariant untwisted and twisted states. Its torus partition function is
`ZTwoOrbifold.partitionFunction R`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.1, unnumbered, prose, p. 105.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
def orbifoldStates : Submodule ℂ (StateSpace × TwistedStateSpace) :=
  LinearMap.ker (involution - 1)

/-- The untwisted states of weight `(L₀, L̄₀) = w` at radius `R`: in the sector `(n, m)` the
oscillator part is weighted homogeneous of weight `w - (h_{nm}, h̄_{nm})`. With
`HasTwistedWeight` on the twisted states it grades the orbifold states at radius `R`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.27)-(6.29), p. 96.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
def weightSpace (R : ℝ) (w : ℝ × ℝ) : Submodule ℂ StateSpace :=
  ⨅ nm, (weightedHomogeneousSubmodule ℂ (modeWeight 1) (w - conformalWeight R nm)).comap
    (Finsupp.lapply nm)

/-- `ι : φ ↦ -φ` on the chiral Fock space: momentum `q ↦ -q` and every oscillator to its negative.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.1, unnumbered, prose, p. 105.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
def chiralChargeConj : Module.End ℂ ChiralStateSpace :=
  (Finsupp.lmapDomain (MvPolynomial ℕ ℂ) ℂ Neg.neg).comp
    (Finsupp.mapRange.linearMap
      (aeval fun i => -X i : MvPolynomial ℕ ℂ →ₐ[ℂ] MvPolynomial ℕ ℂ).toLinearMap)

/-- The chiral algebra `A_N/ℤ₂` of the rational orbifold (`½R² = p/p'`, `N = 2pp'`): the elements
of `A_N` invariant under `ι`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.4.1, unnumbered, prose, p. 105.
Catalogue: qt-def-z-2-orbifold-of-the-compactified-free-boson. -/
def orbifoldChiralAlgebra (N : ℕ) : Submodule ℂ ChiralStateSpace :=
  chiralAlgebra N ⊓ LinearMap.ker (chiralChargeConj - 1)

/-- The conformal weights `h_𝟙 = 0`, `h_σ = 1/16`, `h_ε = 1/2` of the Ising primaries.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.40), p. 98, prose.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
def isingWeight : Fin 3 → ℝ := ![0, 1 / 16, 1 / 2]

/-- The state of the `R = 1` orbifold identified with `a⁽¹⁾ ⊗ b⁽²⁾` (`a, b` Ising primaries), up to
a nonzero factor: `σ⁽ⁱ⁾ = σᵢ`, `σ⁽¹⁾σ⁽²⁾ = √2 cos ½(φ - φ̄) = V⁺_{0,1}`,
`ε⁽¹⁾ = -2 cos φ cos φ̄ = -cos(φ + φ̄) - cos(φ - φ̄)`,
`ε⁽²⁾ = -2 sin φ sin φ̄ = cos(φ + φ̄) - cos(φ - φ̄)`,
`ε⁽¹⁾ε⁽²⁾ = -∂φ∂̄φ̄ = a_{-1}ā_{-1}|0⟩`, `σ⁽¹⁾ε⁽²⁾ = τ₁`, `ε⁽¹⁾σ⁽²⁾ = τ₂`. At `R = 1`,
`cos(φ + φ̄)` is the sector `(1, 0)` and `cos(φ - φ̄)` the sector `(0, 2)`. Each state has the
weight of `a` for the first stress tensor `T⁽¹⁾ = -¼(∂φ)² + ½ cos 2φ` and the weight of `b` for the
second, `T⁽²⁾ = -¼(∂φ)² - ½ cos 2φ`: the cosines make `ε⁽¹⁾` and the sines `ε⁽²⁾`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.40), p. 98, prose.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
def decouplingState : Fin 3 → Fin 3 → StateSpace × TwistedStateSpace :=
  ![![(vertexState 0, 0), (0, twistField 1),
      ((2 : ℂ)⁻¹ • (vertexState (1, 0) + vertexState (-1, 0) - vertexState (0, 2) -
        vertexState (0, -2)), 0)],
    ![(0, twistField 0), (vertexStatePlus (0, 1), 0), (0, twistPartner 0)],
    ![(-(2 : ℂ)⁻¹ • (vertexState (1, 0) + vertexState (-1, 0) + vertexState (0, 2) +
        vertexState (0, -2)), 0), (0, twistPartner 1),
      (Finsupp.single 0 (X (Sum.inl 0) * X (Sum.inr 0)), 0)]]

/-- The holomorphic stress tensors of the two Ising models at `R = 1`,
`T⁽¹⁾ = -¼(∂φ)² + ½ cos 2φ` and `T⁽²⁾ = -¼(∂φ)² - ½ cos 2φ`, as states:
`-¼(∂φ)² = ¼ a_{-1}²|0⟩` and `cos 2φ = ½(V_{1,2} + V_{-1,-2})`. The OCR of (6.40) garbles the
coefficient of `cos 2φ`; it is read as `½` (the `τ⁽²⁾` line reads `21 cos 2¢`), the value for
which `T⁽¹⁾, T⁽²⁾` are orthogonal of norm `c/2 = ¼` in the Fock-space form.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.40), p. 98, prose.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
def isingStressTensor (i : Fin 2) : StateSpace :=
  Finsupp.single 0 ((4 : ℂ)⁻¹ • X (Sum.inl 0) ^ 2) +
    ((-1 : ℂ) ^ (i : ℕ) / 4) • (vertexState (1, 2) + vertexState (-1, -2))

/-- The antiholomorphic stress tensors `τ⁽¹⁾, τ⁽²⁾` of the two Ising models at `R = 1`,
`τ⁽ⁱ⁾ = -¼(∂̄φ̄)² ± ½ cos 2φ̄`, the mirrors `φ ↔ φ̄` of `isingStressTensor i`, as states:
`-¼(∂̄φ̄)² = ¼ ā_{-1}²|0⟩` and `cos 2φ̄ = ½(V_{1,-2} + V_{-1,2})` (at `R = 1` the sector `(1, -2)`
has `(p, p̄) = (0, 2)`). The coefficient `½` of `cos 2φ̄` is read as for `isingStressTensor`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.40), p. 98, prose.
Catalogue: qt-con-ashkin-teller-decoupling-point-two-decoupled-ising-models. -/
def isingStressTensorBar (i : Fin 2) : StateSpace :=
  Finsupp.single 0 ((4 : ℂ)⁻¹ • X (Sum.inr 0) ^ 2) +
    ((-1 : ℂ) ^ (i : ℕ) / 4) • (vertexState (1, -2) + vertexState (-1, 2))

/-- The radius `R = ½√2` of the 4-state Potts point on the orbifold line (`T`-dual to `2√2`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.38), p. 98, prose.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
def pottsRadius : ℝ := Real.sqrt 2 / 2

/-- The twist operators `σ₁, σ₂` (the twisted ground states) and `σ₃ = √2 cos(¼√2(φ - φ̄))`,
which at `R = pottsRadius` is `V⁺_{0,1}`; all three have weight `(1/16, 1/16)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.38), p. 98, prose.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
def twistOperator : Fin 3 → StateSpace × TwistedStateSpace :=
  ![(0, twistField 0), (0, twistField 1), (vertexStatePlus (0, 1), 0)]

end FreeBoson.ZTwoOrbifold

namespace FourStatePotts

/-- The four states of the 4-state Potts model, as pairs `(s₁, s₂)` of Ising spins `±1`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.38), p. 98, prose.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
abbrev State : Type := Fin 2 → ℤˣ

/-- The Ashkin–Teller spins `σ₁ = s₁`, `σ₂ = s₂`, `σ₃ = s₁s₂`, to which the twist operators
`ZTwoOrbifold.twistOperator i` correspond.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.38), p. 98, prose.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
def spin (i : Fin 3) (s : State) : ℤˣ := ![s 0, s 1, s 0 * s 1] i

/-- The spin `σᵢ` as a complex observable on the Potts states.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.38), p. 98, prose.
Catalogue: qt-def-three-twist-operators-sigma-1-sigma-2-sigma-3-of-the-4-state. -/
def spinObservable (i : Fin 3) : State → ℂ := fun s => ((spin i s : ℤ) : ℂ)

/-- The symmetry group `S₄ = Equiv.Perm State` of the 4-state Potts model acting on observables,
`(g · f)(s) = f(g⁻¹ s)`. It permutes the spins up to sign, `σᵢ ↦ ±σ_{π(i)}` with the three signs
multiplying to `1`, as in (6.39).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.1.2, eq. (6.39), p. 98, prose,
with footnote.
Catalogue: qt-def-symmetry-group-of-the-4-state-potts-model. -/
def symmetryRep : Equiv.Perm State →* Module.End ℂ (State → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ g.symm
  map_one' := rfl
  map_mul' _ _ := rfl

end FourStatePotts

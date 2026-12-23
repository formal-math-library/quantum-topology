import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana
import Canon.Topology.Knot.Braid.Group


noncomputable section

abbrev Z2GaugeField (E : Type*) : Type _ := E → ℤˣ

namespace SquareLattice

variable {L M : ℕ}

abbrev Edge (L M : ℕ) : Type := (ZMod L × ZMod M) × Fin 2

def plaquetteBoundary (p : ZMod L × ZMod M) : Multiset (Edge L M) :=
  {(p, 0), (p + (1, 0), 1), (p + (0, 1), 0), (p, 1)}

def plaquetteVariable (s : Z2GaugeField (Edge L M)) (p : ZMod L × ZMod M) : ℤˣ :=
  ((plaquetteBoundary p).map s).prod

def HasVortex (s : Z2GaugeField (Edge L M)) (p : ZMod L × ZMod M) : Prop :=
  plaquetteVariable s p = -1

/-- The `ℤ/2` gauge field of the star of the vertex `v` of the periodic `L × M` square lattice:
the product of the sign flips of the four edge slots at `v`, namely the edges `(v, 0)` and
`(v, 1)` that leave `v` and the edges `(v - (1, 0), 0)` and `(v - (0, 1), 1)` that arrive at
`v`. Multiplying a configuration by it is the gauge transformation at `v`.

In the source `L = M ≥ 2`; whenever `L, M ≥ 2` the four slots are four different edges, the
star of `v`, and the field is `-1` exactly on them. If `L = 1` or `M = 1` an edge that joins
`v` to itself fills two of the slots, its two flips cancel, and the field is `1` on it. -/
def starField (v : ZMod L × ZMod M) : Z2GaugeField (Edge L M) :=
  Pi.mulSingle (v, 0) (-1) * Pi.mulSingle (v, 1) (-1) * Pi.mulSingle (v - (1, 0), 0) (-1) *
    Pi.mulSingle (v - (0, 1), 1) (-1)

variable [NeZero L] [NeZero M]

open scoped Classical in
def vortexState (V : Finset (ZMod L × ZMod M)) : EuclideanSpace ℂ (Z2GaugeField (Edge L M)) :=
  WithLp.toLp 2 fun s => if ∀ p, HasVortex s p ↔ p ∈ V then
    (((Real.sqrt (Finset.univ.filter fun t : Z2GaugeField (Edge L M) =>
      ∀ p, HasVortex t p ↔ p ∈ V).card)⁻¹ : ℝ) : ℂ) else 0

def vortexFreeState : EuclideanSpace ℂ (Z2GaugeField (Edge L M)) := vortexState ∅

/-- The star operator `A_v = ∏_{j ∈ star(v)} σˣ_j` of the toric code at the vertex `v`, as a
matrix in the basis of configurations `s : Z2GaugeField (Edge L M)`: the permutation matrix
with `A_v |τ⟩ = |τ * starField v⟩`, which reverses the signs of `τ` on the star of `v`.

In the source `L = M ≥ 2`; whenever `L, M ≥ 2` it is the product of the operators `σˣ_j` of four
different edges. If `L = 1` or `M = 1` the two factors `σˣ_j` of an edge that joins `v` to
itself cancel; on the `1 × 1` lattice `A_v = 1`. -/
def starOperator (v : ZMod L × ZMod M) :
    Matrix (Z2GaugeField (Edge L M)) (Z2GaugeField (Edge L M)) ℂ :=
  Matrix.of fun σ τ => if σ = τ * starField v then 1 else 0

/-- The plaquette operator `B_p = ∏_{j ∈ boundary(p)} σᶻ_j` of the toric code at the plaquette
with corners `p`, `p + (1, 0)`, `p + (0, 1)` and `p + (1, 1)`, as a matrix in the basis of
configurations: the diagonal matrix with `B_p |s⟩ = w_p(s) |s⟩`, where
`w_p(s) = plaquetteVariable s p` is the flux of `s` through the plaquette.

In the source `L = M ≥ 2`; whenever `L, M ≥ 2` it is the product of the operators `σᶻ_j` of four
different edges. If `L = 1` or `M = 1` an edge on two sides of the plaquette is counted twice
and its two factors `σᶻ_j` cancel; on the `1 × 1` lattice `B_p = 1`. -/
def plaquetteOperator (p : ZMod L × ZMod M) :
    Matrix (Z2GaugeField (Edge L M)) (Z2GaugeField (Edge L M)) ℂ :=
  Matrix.diagonal fun s => ((plaquetteVariable s p : ℤ) : ℂ)

/-- The toric code Hamiltonian `H = -J_e ∑_v A_v - J_m ∑_p B_p` of the periodic `L × M` square
lattice, with `v` running over all vertices and `p` over all plaquettes, as a matrix in the
basis of configurations of the `2 L M` edge spins.

The source takes `L = M ≥ 2` and couplings `J_e, J_m > 0`; the formula is used here for all
`L, M ≥ 1` and all real couplings. -/
def toricCodeHamiltonian (Je Jm : ℝ) :
    Matrix (Z2GaugeField (Edge L M)) (Z2GaugeField (Edge L M)) ℂ :=
  -((Je : ℂ) • ∑ v, starOperator v) - (Jm : ℂ) • ∑ p, plaquetteOperator p

end SquareLattice

namespace MajoranaSpinRep

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]

structure TimeReversal (S : MajoranaSpinRep J κ) where
  op : EuclideanSpace ℂ κ ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ κ
  map_b : ∀ j α ψ, op (Matrix.toEuclideanLin (S.b j α) ψ) = Matrix.toEuclideanLin (S.b j α) (op ψ)
  map_c : ∀ j ψ, op (Matrix.toEuclideanLin (S.c j) ψ) = Matrix.toEuclideanLin (S.c j) (op ψ)

end MajoranaSpinRep

abbrev BraidStatistics (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] : Type _ :=
  Representation ℂ (BraidGroup n) V

def BraidStatistics.IsAbelian {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : BraidStatistics n V) : Prop :=
  Module.finrank ℂ V = 1 ∧ ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧ ρ g = z • LinearMap.id

end

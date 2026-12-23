import Canon.AltlandZirnbauer.SymmetryClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Gapped Hamiltonians on momentum space

Finite-dimensional systems of the ten Altland–Zirnbauer classes, gapped Hamiltonians on `ℝ^d`
that are constant near infinity, and the group of their phases.
-/

noncomputable section

namespace AltlandZirnbauer

/-- A system of class `L`: a finite-dimensional complex Hilbert space with an antiunitary `T` and
an antiunitary `C` where the class has them, of the squares that the class prescribes and
commuting with each other, and a unitary involution `S` in class AIII.  In the eight real classes
these are the systems of Kitaev's Majorana modes with real Clifford generators: every system lies in
the complexified modes of such generators, all generators have such a system, and the Hamiltonians
are the same (`AltlandZirnbauer.ClassSpace.biTotal_clifford`).  In the classes A and AIII they are
those of his Hermitian matrices with complex Clifford generators, in the same sense
(`AltlandZirnbauer.ClassSpace.biTotal_complexClifford`).

See more: kitaev-periodic-table-topological p.14
See more: Ryu, Schnyder, Furusaki, Ludwig (2010), Topological insulators and superconductors: tenfold way and dimensional hierarchy, Section 2
Convention: the momentum-space model uses the antiunitary symmetries of the ten classes in place of Kitaev's Majorana form with Clifford generators, to which it is equivalent: real Clifford generators give the complex structure, T and C, and in a basis of modes fixed by C a Hamiltonian H is i A with his skew-Hermitian A, charge and spin generators being absorbed in the complex space.
-/
structure ClassSpace (L : CartanLabel) where
  /-- The Hilbert space. -/
  carrier : Type
  /-- Its norm. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- Its inner product. -/
  [innerProductSpace : InnerProductSpace ℂ carrier]
  /-- It is finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℂ carrier
  /-- Time reversal, where present. -/
  timeReversalOp : ∀ ε, ε ∈ L.timeReversalSquare → (carrier ≃ₗᵢ⋆[ℂ] carrier)
  /-- Particle-hole conjugation, where present. -/
  particleHoleOp : ∀ ε, ε ∈ L.particleHoleSquare → (carrier ≃ₗᵢ⋆[ℂ] carrier)
  /-- The chiral symmetry of class AIII. -/
  chiralOp : L = .AIII → (carrier ≃ₗᵢ[ℂ] carrier)
  /-- The square of time reversal. -/
  timeReversalOp_sq : ∀ ε h v,
    timeReversalOp ε h (timeReversalOp ε h v) = ((ε : ℤ) : ℂ) • v
  /-- The square of particle-hole conjugation. -/
  particleHoleOp_sq : ∀ ε h v,
    particleHoleOp ε h (particleHoleOp ε h v) = ((ε : ℤ) : ℂ) • v
  /-- Time reversal and particle-hole conjugation commute. -/
  commute_ops : ∀ ε h η h' v,
    timeReversalOp ε h (particleHoleOp η h' v) = particleHoleOp η h' (timeReversalOp ε h v)
  /-- The chiral symmetry is an involution. -/
  chiralOp_sq : ∀ h v, chiralOp h (chiralOp h v) = v

instance {L : CartanLabel} (V : ClassSpace L) : NormedAddCommGroup V.carrier := V.normedAddCommGroup

instance {L : CartanLabel} (V : ClassSpace L) : InnerProductSpace ℂ V.carrier := V.innerProductSpace

namespace ClassSpace

variable {L : CartanLabel}

/-- The conditions on a family `H` of operators indexed by momenta: each `H k` is symmetric and
invertible, `T H(k) T⁻¹ = H(-k)` and `C H(k) C⁻¹ = -H(-k)` where `T` and `C` are present, and
`S H(k) S⁻¹ = -H(k)` in class AIII.  In the eight real classes such families are the restrictions of
`i A` for Kitaev's families `A`: skew-Hermitian and invertible, `A(k)* = A(-k)`, anticommuting with
real Clifford generators (`AltlandZirnbauer.ClassSpace.biTotal_clifford`); in the classes A and AIII
those of his Hermitian matrices (`AltlandZirnbauer.ClassSpace.biTotal_complexClifford`).  A constant
operator is read as a constant family.

See more: kitaev-periodic-table-topological p.11; Ryu, Schnyder, Furusaki, Ludwig (2010), Topological insulators and superconductors: tenfold way and dimensional hierarchy, Section 2
Convention: gapped means invertible at each momentum, in finite dimension the bound `α ≤ ε² ≤ α⁻¹` for some `α > 0`, not fixed in advance as phases allow every positive gap; symmetries are momentum-independent, the antiunitary ones reversing `k` as in the momentum representation.
-/
def IsAdmissible (V : ClassSpace L) {K : Type} [Neg K]
    (H : K → (V.carrier →L[ℂ] V.carrier)) : Prop :=
  (∀ k, (H k : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric ∧ Function.Bijective (H k)) ∧
    (∀ ε h k v, V.timeReversalOp ε h (H k v) = H (-k) (V.timeReversalOp ε h v)) ∧
    (∀ ε h k v, V.particleHoleOp ε h (H k v) = -H (-k) (V.particleHoleOp ε h v)) ∧
    ∀ h k v, V.chiralOp h (H k v) = -H k (V.chiralOp h v)

end ClassSpace

/-- A gapped Hamiltonian of class `L` on momentum space `ℝ^d` with its limit: a system of the
class, a continuous family `H` of self-adjoint invertible operators on it related to its values at
`-k` by the symmetries `T`, `C` and `S` that the class has, and such an operator `H_∞`, constant
in `k`, equal to `H k` for all `k` outside some ball. Any two gapped Hamiltonians of one system with
the same asymptotics have a difference in the group of phases, and that of a Hamiltonian and its
constant limit is the phase of the pair (`AltlandZirnbauer.MomentumPhases.existsUnique_difference`).

See more: kitaev-periodic-table-topological p.12
See more: Ryu, Schnyder, Furusaki, Ludwig (2010), Topological insulators and superconductors: tenfold way and dimensional hierarchy, Section 2
Convention: the ten classes are given by T, C and S and any positive gap is allowed; Kitaev's page is followed for the behaviour at infinity, fixed here by requiring the Hamiltonian to be constant outside a ball; for d = 0 this condition is empty and the limit is a second operator on the point.
-/
structure MomentumPair (L : CartanLabel) (d : ℕ) where
  /-- The system. -/
  space : ClassSpace L
  /-- The Hamiltonian as a function of momentum. -/
  hamiltonian : C(EuclideanSpace ℝ (Fin d), space.carrier →L[ℂ] space.carrier)
  /-- The limit at infinity. -/
  atInfinity : space.carrier →L[ℂ] space.carrier
  /-- The Hamiltonian is admissible. -/
  isAdmissible : space.IsAdmissible hamiltonian
  /-- The limit is admissible. -/
  isAdmissible_atInfinity :
    space.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => atInfinity
  /-- The Hamiltonian equals its limit outside a ball. -/
  eventually_eq : ∃ R : ℝ, ∀ k : EuclideanSpace ℝ (Fin d), R < ‖k‖ → hamiltonian k = atInfinity

namespace MomentumPair

variable {L : CartanLabel} {d : ℕ}

/-- Two pairs on one system are homotopic if a continuous path of such pairs joins them, the
radius outside which the Hamiltonians are constant being uniform along the path.  In other words,
they are joined by gapped Hamiltonians on the sphere `ℝ^d ∪ {∞}`, the limits being the values at
infinity (`AltlandZirnbauer.MomentumPair.homotopic_iff_onePoint`).  This is an equivalence relation
(`AltlandZirnbauer.MomentumPair.equivalence_homotopic`).  One gap may be asked along the path
(`AltlandZirnbauer.MomentumPair.homotopic_iff_exists_gap`).

See more: standard textbooks
Convention: a path of pairs is jointly continuous with a uniform radius, so that a non-constant part cannot escape to infinity; one gap α then holds along the path, and the value at infinity may move with it as the difference class allows.
-/
def Homotopic (P Q : MomentumPair L d) : Prop :=
  ∃ (V : ClassSpace L)
    (H : C(unitInterval × EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier))
    (Hlim : C(unitInterval, V.carrier →L[ℂ] V.carrier))
    (h : ∀ t : unitInterval, V.IsAdmissible fun k => H (t, k))
    (h' : ∀ t : unitInterval, V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => Hlim t)
    (R : ℝ) (hR : ∀ (t : unitInterval) (k : EuclideanSpace ℝ (Fin d)),
      R < ‖k‖ → H (t, k) = Hlim t),
    P = ⟨V, H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)), Hlim 0, h 0, h' 0,
      R, hR 0⟩ ∧
    Q = ⟨V, H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), Hlim 1, h 1, h' 1,
      R, hR 1⟩

/-- `P` is a direct sum of `Q` and `R`: an isometry of the space of `P` with the orthogonal sum of
the other two spaces carries each symmetry and both operators to the sums of those of the
summands. In other words, `P` splits orthogonally into copies of `Q` and `R`, kept by the symmetries
and both operators (`AltlandZirnbauer.MomentumPair.isDirectSum_iff_exists_linearIsometry`). Any two
pairs have a direct sum, and only one up to isometry:
`AltlandZirnbauer.MomentumPair.isDirectSum_iff_isIsometric`.

See more: standard textbooks
-/
def IsDirectSum (P Q R : MomentumPair L d) : Prop :=
  ∃ e : P.space.carrier ≃ₗᵢ[ℂ] WithLp 2 (Q.space.carrier × R.space.carrier),
    (∀ ε h v, e (P.space.timeReversalOp ε h v) = WithLp.toLp 2
      (Q.space.timeReversalOp ε h (e v).fst, R.space.timeReversalOp ε h (e v).snd)) ∧
    (∀ ε h v, e (P.space.particleHoleOp ε h v) = WithLp.toLp 2
      (Q.space.particleHoleOp ε h (e v).fst, R.space.particleHoleOp ε h (e v).snd)) ∧
    (∀ h v, e (P.space.chiralOp h v) = WithLp.toLp 2
      (Q.space.chiralOp h (e v).fst, R.space.chiralOp h (e v).snd)) ∧
    (∀ k v, e (P.hamiltonian k v) = WithLp.toLp 2
      (Q.hamiltonian k (e v).fst, R.hamiltonian k (e v).snd)) ∧
    ∀ v, e (P.atInfinity v) = WithLp.toLp 2
      (Q.atInfinity (e v).fst, R.atInfinity (e v).snd)

/-- A pair whose Hamiltonian is the constant `H_∞`. Two pairs have the same phase exactly when sums
of them with such pairs are homotopic (`AltlandZirnbauer.MomentumPhases.mk_eq_mk_iff`).

See more: standard textbooks
-/
def IsTrivial (P : MomentumPair L d) : Prop := ∀ k, P.hamiltonian k = P.atInfinity

end MomentumPair

/-- The relations of the group of phases: homotopic pairs are equal, a direct sum is a sum and a
constant pair is zero. -/
def phaseRelations (L : CartanLabel) (d : ℕ) : AddSubgroup (FreeAbelianGroup (MomentumPair L d)) :=
  AddSubgroup.closure
    ({a | ∃ P Q : MomentumPair L d, P.Homotopic Q ∧ a = .of P - .of Q} ∪
      {a | ∃ P Q R : MomentumPair L d, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : MomentumPair L d, P.IsTrivial ∧ a = .of P})

/-- The group `Φ_s(d)` of phases of gapped free-fermion Hamiltonians of class `L` on momentum
space `ℝ^d`: generated by pairs `(H, H_∞)` up to homotopy, added by direct sum, constant pairs
being zero. It is the K-group of the ball relative to its boundary, by
`AltlandZirnbauer.MomentumPhases.nonempty_equiv_relativeBall`. Every phase is the phase of a pair
(`AltlandZirnbauer.MomentumPhases.mk_surjective`), and two pairs have the same phase exactly when
sums of them with constant pairs are homotopic (`AltlandZirnbauer.MomentumPhases.mk_eq_mk_iff`).

See more: kitaev-periodic-table-topological p.12
Convention: isometric systems are identified, which the relations for direct sums already imply.
-/
def MomentumPhases (L : CartanLabel) (d : ℕ) : Type 1 :=
  FreeAbelianGroup (MomentumPair L d) ⧸ phaseRelations L d

instance (L : CartanLabel) (d : ℕ) : AddCommGroup (MomentumPhases L d) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (MomentumPair L d) ⧸ phaseRelations L d))

/-- The phase of a pair.  Two pairs have the same phase exactly when sums of them with constant
pairs are homotopic (`AltlandZirnbauer.MomentumPhases.mk_eq_mk_iff`).

See more: standard textbooks
-/
def MomentumPhases.mk {L : CartanLabel} {d : ℕ} (P : MomentumPair L d) : MomentumPhases L d :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

end AltlandZirnbauer

end

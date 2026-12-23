/-
The trace map on the space of hyperbolic structures of a hyperbolic 3-manifold with cusps.
-/
import Canon.Hyperbolic.DeformationSpace
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Mathlib.Topology.Instances.Matrix

/-!
# The trace map on the deformation space

Let `X` be a hyperbolic 3-manifold with cusps, the orbit space of hyperbolic 3-space `H³` by the
group `Γ` of a complete hyperbolic structure `S`. A hyperbolic structure on `X`, complete or not,
has a holonomy, a homomorphism from `Γ` to the isometry group of `H³`. Once the holonomies of the
structures in a set `U` are lifted to `SL(2, ℂ)`, continuously in the structure, every element of
`Γ` has a trace at every structure of `U`. The traces of generators of the groups of the cusps
are the coordinates of the trace map.

## Main definitions

* `Hyperbolic.CompleteStructure.IsHolonomyLift S ρ`: the homomorphisms `ρ P` are a continuous
  choice of lifts to `SL(2, ℂ)` of the holonomies of the hyperbolic structures `P` in a set `U`.
* `Hyperbolic.CompleteStructure.traceMap ρ c`: the trace map, which sends a structure in `U` to
  the traces of its lifted holonomy at the first generators of the groups of the cusps listed by
  `c`.
-/

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The homomorphisms `ρ P` from the group `Γ` of the complete hyperbolic structure `S` on `X`
to `SL(2, ℂ)`, one for each structure `P` in a set `U` of hyperbolic structures with developing
pairs on `X`, complete or not, are a continuous choice of lifts of the holonomies of these
structures: for each `P` in `U` and each `γ` in `Γ` the Möbius transformation of the matrix
`ρ P γ` is the holonomy of `γ` for `P`, and each matrix `ρ P γ` depends continuously on `P`.
Structures are close when their developing maps are uniformly close on compact subsets of `H³`.
The holonomy determines each matrix up to its sign, and the continuity fixes the signs on a
connected set `U` once they are fixed at one structure. -/
def IsHolonomyLift (S : CompleteStructure X) {U : Set (DevelopingPair S.homeomorph)}
    (ρ : U → S.Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) : Prop :=
  (∀ (P : U) (γ : S.Γ), moebius (ρ P γ) = P.1.hol γ) ∧
    ∀ γ : S.Γ, Continuous fun P : U => ρ P γ

/-- The **trace map** on the space of hyperbolic structures of a hyperbolic 3-manifold with
cusps. Let `S` be a complete hyperbolic structure on `X`, with group `Γ`, the group of covering
transformations of `H³` over `X`. Let `c` list, for each `i < k`, a pair of elements `α i` and
`β i` of `Γ` that generate the group of a rank two cusp of `S`, the fundamental group of the
cross-section torus of the cusp. Let `ρ` be a continuous choice of lifts to `SL(2, ℂ)` of the
holonomies of the hyperbolic structures, complete or not, in a set `U` of hyperbolic structures
on `X`: a homomorphism `ρ P` from `Γ` to `SL(2, ℂ)` for each `P` in `U`, depending continuously
on `P`, whose matrices have the holonomies of `P` as their Möbius transformations. The trace map
sends a structure `P` in `U` to the `k`-tuple of complex numbers whose `i`-th entry is the trace
of the matrix `ρ P (α i)` of `SL(2, ℂ)`, the lifted holonomy of `α i` for `P`.

See more: thurston-gt3m-notes p.116
See more: thurston-gt3m-notes p.117; thurston-gt3m-notes p.116
Convention: a point of the deformation space is a hyperbolic structure on `X` with a developing pair, so its holonomy is a homomorphism, not a conjugacy class; the lifts are chosen on a set `U` of such points, in the source on all; the cusps are listed by pairs of generators, and not every cusp need be listed. -/
def traceMap {S : CompleteStructure X} {U : Set (DevelopingPair S.homeomorph)}
    (ρ : {ρ : U → S.Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ // S.IsHolonomyLift ρ}) {k : ℕ}
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (P : U) : Fin k → ℂ :=
  fun i => Matrix.trace (ρ.1 P (c i).1.1 : Matrix (Fin 2) (Fin 2) ℂ)

end CompleteStructure

end Hyperbolic

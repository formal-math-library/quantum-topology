/-
Subgroups of finite covolume in a topological group.
-/
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Finite covolume

A subgroup `Γ` of a topological group `G` has finite covolume when the space `G ⧸ Γ` of left
cosets, with the quotient topology, carries a non-zero finite Borel measure that is invariant
under the left action of `G`.
-/

open MeasureTheory

namespace RefAgreement.Mostow

/-- The subgroup `Γ` of the topological group `G` has finite covolume: some Borel measure on the
space of left cosets `G ⧸ Γ` is non-zero, has finite total mass and is invariant under `G`. For a
discrete subgroup of a unimodular Hausdorff second countable locally compact group this says that
a fundamental domain has finite Haar measure.

See more: Bader, Caprace, Gelander and Mozes, Lattices in amenable groups, arXiv:1612.06220, §1, before
Definition 1.3
Convention: the cosets are left cosets, and neither discreteness nor closedness of the subgroup is part of the notion, nor continuity of the group operations. -/
def HasFiniteCovolume {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G) : Prop :=
  letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  ∃ ν : Measure (G ⧸ Γ), ν ≠ 0 ∧ ν Set.univ < ⊤ ∧ SMulInvariantMeasure G (G ⧸ Γ) ν

end RefAgreement.Mostow

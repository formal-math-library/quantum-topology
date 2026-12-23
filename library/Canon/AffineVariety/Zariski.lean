import Canon.AffineVariety.AlgebraicSet
import Mathlib.Topology.Basic

/-!
# The Zariski topology of affine space

The algebraic subsets of the affine space with coordinates indexed by a type `σ` over a field
`k` contain the empty set and are stable under finite unions and arbitrary intersections, so
they are the closed sets of a topology on `σ → k`, the Zariski topology.  It is a definition,
not an instance: on `σ → ℂ` it differs from the product topology.

## Main definition

* `AffineVariety.zariskiTopology k σ`: the topology on `σ → k` whose closed sets are the
  algebraic sets.
-/

open Topology

namespace AffineVariety

variable {k : Type*} [Field k] {σ : Type*}

/-- The empty set is cut out by the constant polynomial `1`. -/
theorem IsAlgebraicSet.empty : IsAlgebraicSet (∅ : Set (σ → k)) :=
  ⟨{1}, by simp⟩

/-- An intersection of algebraic sets is cut out by the union of their equations. -/
theorem IsAlgebraicSet.sInter {T : Set (Set (σ → k))} (hT : ∀ V ∈ T, IsAlgebraicSet V) :
    IsAlgebraicSet (⋂₀ T) := by
  choose S hS using hT
  refine ⟨⋃ (V) (hV : V ∈ T), S V hV, Set.ext fun x => ?_⟩
  constructor
  · intro h p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨V, hV, hp⟩ := hp
    have hx := Set.mem_sInter.1 h V hV
    rw [hS V hV] at hx
    exact hx p hp
  · intro h V hV
    rw [hS V hV]
    exact fun p hp => h p (Set.mem_iUnion₂.2 ⟨V, hV, hp⟩)

/-- The union of two algebraic sets is cut out by the products of their equations. -/
theorem IsAlgebraicSet.union {V W : Set (σ → k)} (hV : IsAlgebraicSet V) (hW : IsAlgebraicSet W) :
    IsAlgebraicSet (V ∪ W) := by
  obtain ⟨S, rfl⟩ := hV
  obtain ⟨T, rfl⟩ := hW
  refine ⟨Set.image2 (· * ·) S T, Set.ext fun x => ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.forall_mem_image2, map_mul, mul_eq_zero]
  refine ⟨fun h p hp q hq => h.imp (fun h => h p hp) fun h => h q hq, fun h => ?_⟩
  by_cases hS : ∀ p ∈ S, MvPolynomial.eval x p = 0
  · exact Or.inl hS
  · push Not at hS
    obtain ⟨p, hp, hp0⟩ := hS
    exact Or.inr fun q hq => (h p hp q hq).resolve_left hp0

variable (k σ)

/-- The Zariski topology on the affine space `σ → k`: the closed sets are the algebraic sets,
the sets of common zeros of systems of polynomial equations with coefficients in `k` in the
variables `σ`.

See more: purcell-hyperbolic-knot-theory p.323
Convention: the field `k` and the index type `σ` of the coordinates are arbitrary; the source has `k = ℂ` and `σ = Fin N`. -/
@[instance_reducible]
def zariskiTopology : TopologicalSpace (σ → k) :=
  TopologicalSpace.ofClosed {V | IsAlgebraicSet V} .empty (fun _ hT => .sInter hT)
    (fun _ hV _ hW => hV.union hW)

variable {k σ}

/-- The Zariski closed subsets of affine space are the algebraic sets. -/
theorem isClosed_iff_isAlgebraicSet (V : Set (σ → k)) :
    IsClosed[zariskiTopology k σ] V ↔ IsAlgebraicSet V := by
  rw [← @isOpen_compl_iff _ _ (zariskiTopology k σ)]
  change IsAlgebraicSet Vᶜᶜ ↔ IsAlgebraicSet V
  rw [compl_compl]

end AffineVariety

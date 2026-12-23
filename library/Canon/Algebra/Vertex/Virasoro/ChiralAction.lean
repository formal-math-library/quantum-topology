/-
The action of the chiral algebra on the primary fields of a conformal field theory.
-/
import Canon.Algebra.Vertex.Virasoro.OPE
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The action of the chiral algebra on primary fields

A two-dimensional conformal field theory is given by its primary fields `φ_α`, with weights
`(h_α, h̄_α)`, as operators on the space of states.  Those with `h̄ = 0` are the chiral fields
`W_I`; they and their descendants make up the chiral algebra.  Two primary fields lie in one orbit
if operator products with chiral fields lead from one to the other, and the states above the
members of one orbit form a single irreducible representation of the chiral algebra.

## Main definitions

* `VirasoroAlgebra.chiralOperators hT`: the algebra of operators that the chiral fields generate.
* `VirasoroAlgebra.chiralOrbit hT`: the equivalence relation whose classes are the orbits.
* `VirasoroAlgebra.orbitStates hT o`: the Virasoro representations of the members of an orbit.
* `VirasoroAlgebra.ChiralAction hT`: the action, with its irreducible representations.
-/

noncomputable section

namespace VirasoroAlgebra

variable {H Λ : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]
  {h hbar : Λ → ℝ} {v : Λ → H} {φ : Λ → ℝ → ℝ → Module.End ℂ H} {one : Λ}

/-- The algebra of operators on the space of states that the chiral algebra generates: by the
coefficients of the chiral fields, the primary fields `φ I` with `hbar I = 0`, and by the modes
`L_n` of the stress tensor, from which the descendants of the chiral fields are built. -/
def chiralOperators (_hT : IsPrimaryFieldTheory h hbar v φ one) :
    Subalgebra ℂ (Module.End ℂ H) :=
  Algebra.adjoin ℂ ({T | ∃ I a b, hbar I = 0 ∧ φ I a b = T} ∪
    Set.range fun n => LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L n, 0))

/-- The least equivalence relation between the labels of the primary fields under which `α` and
`β` are equivalent as soon as `C_{Iαβ} ≠ 0` for some chiral field `φ I`. -/
def chiralOrbit (hT : IsPrimaryFieldTheory h hbar v φ one) : Setoid Λ :=
  Relation.EqvGen.setoid fun α β => ∃ I, hbar I = 0 ∧ opeCoeff hT I α β ≠ 0

/-- The sum of the Virasoro representations `[φ_α]` of the primary fields in one orbit: the span of
all states `L_{n₁} ⋯ L_{n_k} v α` with `α` in the orbit. -/
def orbitStates (hT : IsPrimaryFieldTheory h hbar v φ one) (o : Quotient (chiralOrbit hT)) :
    Submodule ℂ H :=
  Submodule.span ℂ {x | ∃ α, Quotient.mk _ α = o ∧ ∃ l : List ℤ,
    l.foldr (fun n y => ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), y⁆) (v α) = x}

/-- The action of the chiral algebra on the primary fields of a two-dimensional conformal field
theory `hT`.  The coefficients `C_{Iαβ}` of the products of chiral fields `W_I` with primary
fields `φ_α` are `opeCoeff hT I α β` with `hbar I = 0`; they sort the primary fields into orbits,
and for every orbit the Virasoro representations of its members together are one irreducible
highest weight representation `rep` of the chiral algebra.

See more: standard textbooks
Convention: operator form: the chiral algebra acts on the states of the fields, through the coefficients of its own fields; `rep` is a subspace of the space of states. -/
structure ChiralAction (hT : IsPrimaryFieldTheory h hbar v φ one) where
  /-- The representation of the chiral algebra that belongs to an orbit. -/
  rep : Quotient (chiralOrbit hT) → Submodule (chiralOperators hT) H
  /-- It is assembled from the Virasoro representations of the members of the orbit. -/
  mem_rep_iff : ∀ o x, x ∈ rep o ↔ x ∈ orbitStates hT o
  /-- It is irreducible. -/
  isSimpleModule_rep : ∀ o, IsSimpleModule (chiralOperators hT) (rep o)
  /-- Every orbit has a highest weight state: all modes of positive index of all chiral fields
  kill it. -/
  exists_highestWeight : ∀ α, ∃ β, chiralOrbit hT α β ∧
    ∀ I a b, hbar I = 0 → a < -h I → φ I a b (v β) = 0

end VirasoroAlgebra

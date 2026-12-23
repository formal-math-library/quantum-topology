/-
Crystal lattices and crystal bases at `q = 0`.
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Crystal lattices and crystal bases

The ground field is `ℚ(q) = RatFunc ℚ`, with `q = RatFunc.X`.  This file holds the part of
Kashiwara's theory of crystal bases that is plain linear algebra over `ℚ(q)`: it does not
mention a quantum group, only a vector space `V` with two families of operators.

## Main definitions

* `Crystal.regularAtZero`: the ring `A₀` of rational functions without a pole at `q = 0`.
* `Crystal.IsCrystalBasis W e f L B`: the conditions on a crystal basis `(L, B)` of `V`, for the
  operators `e i`, `f i` and the subspaces `W μ`; an auxiliary predicate.
* `Crystal.regularAtInfinity`: the ring `A_∞` of rational functions without a pole at `q = ∞`.
* `Crystal.IsLatticeOver R M`: `M` is the span over `R` of a basis; an auxiliary predicate.
* `Crystal.IsBalanced VA L L'`: the triple `(VA, L, L')` is balanced.
-/

namespace Crystal

open Polynomial
open scoped Pointwise

/-- The ring `A₀` of rational functions in `q` over `ℚ` that are regular at `q = 0`: those
whose reduced denominator does not vanish at `0`.  It is a `ℚ`-subalgebra of `ℚ(q)`.

See more: kashiwara-saito-geometric-crystal p.4 -/
noncomputable def regularAtZero : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {x | x.denom.eval 0 ≠ 0}
  mul_mem' := by
    intro a b ha hb h
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    have h2 : (a.denom * b.denom).eval 0 = 0 := by rw [hc, eval_mul, h, zero_mul]
    rw [eval_mul] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ha h3
    · exact hb h3
  add_mem' := by
    intro a b ha hb h
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    have h2 : (a.denom * b.denom).eval 0 = 0 := by rw [hc, eval_mul, h, zero_mul]
    rw [eval_mul] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ha h3
    · exact hb h3
  algebraMap_mem' := by
    intro r
    change ((algebraMap ℚ (RatFunc ℚ)) r).denom.eval 0 ≠ 0
    have h : (algebraMap ℚ (RatFunc ℚ)) r = RatFunc.C r := by
      rw [eq_ratCast, eq_ratCast]
    rw [h, RatFunc.denom_C]
    simp

/-- The ring `A_∞` of rational functions in `q` over `ℚ` that are regular at `q = ∞`: those of
degree at most `0`, the degree being that of the numerator less that of the denominator.  It is a
`ℚ`-subalgebra of `ℚ(q)`. -/
noncomputable def regularAtInfinity : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {x | x.intDegree ≤ 0}
  mul_mem' := by
    intro a b ha hb
    have ha' : a.intDegree ≤ 0 := ha
    have hb' : b.intDegree ≤ 0 := hb
    change (a * b).intDegree ≤ 0
    by_cases h : a = 0 ∨ b = 0
    · rcases h with rfl | rfl <;> simp
    · rw [not_or] at h
      rw [RatFunc.intDegree_mul h.1 h.2]
      omega
  add_mem' := by
    intro a b ha hb
    by_cases hb0 : b = 0
    · rw [hb0, add_zero]
      exact ha
    · by_cases hab : a + b = 0
      · change (a + b).intDegree ≤ 0
        rw [hab, RatFunc.intDegree_zero]
      · exact (RatFunc.intDegree_add_le hb0 hab).trans (max_le ha hb)
  algebraMap_mem' := by
    intro r
    change ((algebraMap ℚ (RatFunc ℚ)) r).intDegree ≤ 0
    have h : (algebraMap ℚ (RatFunc ℚ)) r = RatFunc.C r := by
      rw [eq_ratCast, eq_ratCast]
    rw [h, RatFunc.intDegree_C]

section

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The conditions on a crystal basis `(L, B)`, for a `ℚ(q)`-vector space `V` with operators
`e i`, `f i` (the Kashiwara operators) and a family of subspaces `W μ` (the weight spaces).  It is
an auxiliary predicate: a crystal basis of a module over a quantum group is a pair with these
properties for the weight spaces and Kashiwara's operators of the module.

* `L` is a free `A₀`-submodule of `V` with `ℚ(q) ⊗ L = V`; this is said by asking that `L` be
  the `A₀`-span of a `ℚ(q)`-basis of `V`.
* `L` is stable under all `e i` and `f i`, and is the sum of its intersections with the `W μ`.
* `B` is a set of classes modulo `q L` of elements of `L` that lie in some `W μ`, and it is a
  `ℚ`-basis of `L / q L`.
* `e i` and `f i` map `B` into `B ∪ {0}`, and for `b`, `b'` in `B` one has `f i b = b'` if and
  only if `e i b' = b`.

The classes are taken in `V / q L`, which contains `L / q L`. -/
structure IsCrystalBasis {ω ι : Type*} [Module ℚ V]
    (W : ω → Submodule (RatFunc ℚ) V) (e f : ι → Module.End (RatFunc ℚ) V)
    (L : Submodule regularAtZero V) (B : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L)) : Prop where
  /-- `L` is the `A₀`-span of a basis of `V` over `ℚ(q)`. -/
  lattice : ∃ S : Set V, LinearIndependent (RatFunc ℚ) (fun x : S => (x : V)) ∧
    Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span regularAtZero S
  /-- The members of `B` are linearly independent over `ℚ`. -/
  basis_indep : LinearIndependent ℚ (fun b : B => (b : V ⧸ (RatFunc.X : RatFunc ℚ) • L))
  /-- The members of `B` span `L / q L` over `ℚ`. -/
  basis_span : ∀ x ∈ L, Submodule.Quotient.mk x ∈ Submodule.span ℚ B
  /-- Every member of `B` is the class of an element of `L` lying in some `W μ`. -/
  basis_mem : ∀ b ∈ B, ∃ μ, ∃ x ∈ L, x ∈ W μ ∧ Submodule.Quotient.mk x = b
  /-- `L` is the sum of its parts in the subspaces `W μ`. -/
  weight_sum : L = ⨆ μ, L ⊓ (W μ).restrictScalars regularAtZero
  /-- `L` is stable under the operators `e i`. -/
  stable_e : ∀ i, ∀ x ∈ L, e i x ∈ L
  /-- `L` is stable under the operators `f i`. -/
  stable_f : ∀ i, ∀ x ∈ L, f i x ∈ L
  /-- `e i` maps `B` into `B ∪ {0}`. -/
  e_basis : ∀ i, ∀ x ∈ L, Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk (e i x) ∈ B ∨
      (Submodule.Quotient.mk (e i x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = 0
  /-- `f i` maps `B` into `B ∪ {0}`. -/
  f_basis : ∀ i, ∀ x ∈ L, Submodule.Quotient.mk x ∈ B →
    Submodule.Quotient.mk (f i x) ∈ B ∨
      (Submodule.Quotient.mk (f i x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = 0
  /-- For `b`, `b'` in `B`: `f i b = b'` if and only if `e i b' = b`. -/
  f_eq_iff : ∀ i, ∀ x ∈ L, ∀ y ∈ L, Submodule.Quotient.mk x ∈ B → Submodule.Quotient.mk y ∈ B →
    ((Submodule.Quotient.mk (f i x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk (e i y) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) = Submodule.Quotient.mk x)

/-- A lattice of `V` over a subring `R` of `ℚ(q)`: a subset `M` of `V` that is the `R`-span of a
basis of `V` over `ℚ(q)`.  Thus `M` is a free `R`-module, and `ℚ(q) ⊗_R M` is `V`. -/
def IsLatticeOver (R : Subalgebra ℚ (RatFunc ℚ)) (M : Set V) : Prop :=
  ∃ S : Set V, LinearIndependent (RatFunc ℚ) (fun x : S => (x : V)) ∧
    Submodule.span (RatFunc ℚ) S = ⊤ ∧ M = (Submodule.span R S : Set V)

/-- A balanced triple `(VA, L, L')` in a `ℚ(q)`-vector space `V`.  Write `A = ℚ[q, q⁻¹]`, `A₀` for
the ring of rational functions regular at `q = 0` and `A_∞` for the ring of rational functions
regular at `q = ∞`.  The triple is balanced when

* `VA` is a lattice of `V` over `A`, `L` one over `A₀` and `L'` one over `A_∞`, that is, a free
  module over the ring whose extension of scalars to `ℚ(q)` is `V`;
* the natural map `VA ∩ L ∩ L' → L / q L` is bijective: every class of `L` modulo `q L` has
  exactly one representative in `VA ∩ L ∩ L'`.

See more: standard textbooks
Convention: `VA` and `L'` are given as additive subgroups of `V`; the conditions on lattices make them modules over `ℚ[q, q⁻¹]` and `A_∞`. -/
structure IsBalanced (VA : AddSubgroup V) (L : Submodule regularAtZero V) (L' : AddSubgroup V) :
    Prop where
  /-- `VA` is a lattice over `ℚ[q, q⁻¹]`. -/
  form_lattice :
    IsLatticeOver (Algebra.adjoin ℚ {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) (VA : Set V)
  /-- `L` is a lattice over `A₀`. -/
  zero_lattice : IsLatticeOver regularAtZero (L : Set V)
  /-- `L'` is a lattice over the rational functions regular at `q = ∞`. -/
  infinity_lattice : IsLatticeOver regularAtInfinity (L' : Set V)
  /-- Every class of `L` modulo `q L` has exactly one representative in `VA ∩ L ∩ L'`. -/
  existsUnique : ∀ y ∈ L, ∃! x, x ∈ VA ∧ x ∈ L ∧ x ∈ L' ∧ x - y ∈ (RatFunc.X : RatFunc ℚ) • L

end

end Crystal

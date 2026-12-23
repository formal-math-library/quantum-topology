/-
Closures, convergent spans and sums in the h-adic topology of modules over a power series ring.
-/
import Canon.Hadic.Basic

/-!
# Closures, convergent spans and sums over `k⟦X⟧`

Let `k` be a commutative ring and write `h = X` for the variable of the power series ring
`k⟦X⟧`. A `k⟦X⟧`-module `V` carries the `h`-adic topology, in which the submodules `hⁿ V` form
a basis of neighbourhoods of `0`. On top of the notions of `Canon.Hadic.Basic`, this file
gives the closure of a submodule, the submodule of convergent combinations of a family, and the
sum of a family as an element.

## Main definitions

* `Hadic.closure k W`: the closure of the submodule `W` in the `h`-adic topology.
* `Hadic.convergentSpan k b`: the convergent combinations `∑ aᵢ bᵢ` of the family `b` with
  `0`-convergent coefficients.
* `Hadic.tsum k x`: the sum of the family `x`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- The closure of a submodule `W` of a `k⟦X⟧`-module `V` in the `h`-adic topology of `V`, where
`h = X`. An element `x` of `V` belongs to it when it can be approximated by elements of `W` to
every order: for every `n` there is an element of `W` whose difference with `x` lies in `hⁿ V`.

See more: habiro-le-unified-simple-lie p.12 -/
def closure (W : Submodule k⟦X⟧ V) : Submodule k⟦X⟧ V where
  carrier := {x | ∀ n : ℕ, ∃ w ∈ W, ∃ y : V, x - w = (X ^ n : k⟦X⟧) • y}
  add_mem' := fun {a b} ha hb n => by
    obtain ⟨w, hw, y, hy⟩ := ha n
    obtain ⟨w', hw', y', hy'⟩ := hb n
    exact ⟨w + w', W.add_mem hw hw', y + y', by rw [smul_add, ← hy, ← hy']; abel⟩
  zero_mem' := fun n => ⟨0, W.zero_mem, 0, by simp⟩
  smul_mem' := fun c {a} ha n => by
    obtain ⟨w, hw, y, hy⟩ := ha n
    exact ⟨c • w, W.smul_mem c hw, c • y, by rw [← smul_sub, hy, smul_comm]⟩

/-- The convergent span of a family `b` in a `k⟦X⟧`-module `V`: the submodule of the elements
that are the sum, in the `h`-adic topology of `V`, of a combination `∑ aᵢ bᵢ` whose coefficient
family `a` in `k⟦X⟧` is `0`-convergent. It contains the span of the family and is contained in
the closure of that span; for an infinite family it differs from both in general.

For a family `b i = c i • e i` obtained from a topological basis `e` of `V` by a `0`-convergent
family `c` of scalars, this is the submodule written `V(c)` in the source, the topological
completion in `V` of the span of `b`.

See more: habiro-le-unified-simple-lie p.13 -/
def convergentSpan (b : ι → V) : Submodule k⟦X⟧ V where
  carrier := {x | ∃ a : ι → k⟦X⟧, IsZeroConvergent k a ∧ HasSum k (fun i => a i • b i) x}
  add_mem' := by
    rintro x x' ⟨a, ha, hx⟩ ⟨a', ha', hx'⟩
    refine ⟨a + a', fun n => ((ha n).union (ha' n)).subset ?_, fun n => ?_⟩
    · intro i hi
      by_contra hcon
      obtain ⟨y, hy⟩ := not_not.1 fun h => hcon (Or.inl h)
      obtain ⟨y', hy'⟩ := not_not.1 fun h => hcon (Or.inr h)
      exact hi ⟨y + y', by simp [hy, hy', mul_add]⟩
    · obtain ⟨F, hF⟩ := hx n
      obtain ⟨F', hF'⟩ := hx' n
      classical
      refine ⟨F ∪ F', fun G hG => ?_⟩
      obtain ⟨y, hy⟩ := hF G (Finset.union_subset_left hG)
      obtain ⟨y', hy'⟩ := hF' G (Finset.union_subset_right hG)
      refine ⟨y + y', ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add, ← hy, ← hy']
      abel
  zero_mem' := ⟨0, fun n => Set.finite_empty.subset fun i hi => hi ⟨0, by simp⟩,
    fun n => ⟨∅, fun G _ => ⟨0, by simp⟩⟩⟩
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    refine ⟨c • a, fun n => (ha n).subset ?_, fun n => ?_⟩
    · intro i hi
      by_contra hcon
      obtain ⟨y, hy⟩ := not_not.1 hcon
      exact hi ⟨c • y, by simp [hy, mul_left_comm]⟩
    · obtain ⟨F, hF⟩ := hx n
      refine ⟨F, fun G hG => ?_⟩
      obtain ⟨y, hy⟩ := hF G hG
      refine ⟨c • y, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub, hy]
      rw [smul_comm]

open Classical in
/-- The sum of a family `x` of elements of a `k⟦X⟧`-module `V` in the `h`-adic topology. If only
finitely many members of `x` are not `0`, it is their sum in the module. Otherwise it is the element
`s` such that the finite partial sums of `x` converge to `s`, if there is exactly one.

See more: habiro-le-unified-simple-lie p.12
Convention: the value is `0` for a family with infinitely many members other than `0` and without a unique sum, that is with no sum or, in a module that is not separated, with several; in a separated module a sum is unique. -/
noncomputable def tsum (x : ι → V) : V :=
  if (Function.support x).Finite then ∑ᶠ i, x i
  else if hx : ∃! s : V, HasSum k x s then hx.exists.choose else 0

end Hadic

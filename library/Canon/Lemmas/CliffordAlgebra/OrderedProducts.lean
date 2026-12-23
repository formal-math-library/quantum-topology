import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Products of anticommuting operators in increasing order

Operators `E i`, for `i` in a linearly ordered set, whose anticommutators are numbers are applied to
a vector `x`, those in a finite set in increasing order.

## Main results

* `CliffordAlgebra.map_mem_span_orderedProd`: up to linear combinations these are all products.
* `CliffordAlgebra.linearIndependent_orderedProd`: they are linearly independent if there are
  operators `D i` that annihilate `x`, with the anticommutators `D i * E j + E j * D i = δ i j`.
-/

namespace CliffordAlgebra

variable {R W ι : Type*} [CommRing R] [AddCommGroup W] [Module R W] [LinearOrder ι]

/-- The product of the operators `E i` for `i` in a finite set, in increasing order. -/
def orderedProd (E : ι → Module.End R W) (s : Finset ι) : Module.End R W :=
  (s.sort.map E).prod

variable (E : ι → Module.End R W)

@[simp]
theorem orderedProd_empty : orderedProd E ∅ = 1 := by
  simp [orderedProd]

theorem orderedProd_insert {i : ι} {s : Finset ι} (h : ∀ j ∈ s, i < j) :
    orderedProd E (insert i s) = E i * orderedProd E s := by
  rw [orderedProd, Finset.sort_insert _ (fun j hj => (h j hj).le) fun hi => (h i hi).false,
    List.map_cons, List.prod_cons, orderedProd]

variable {E}

/-- The product of an operator with an ordered product is a linear combination of ordered
products. -/
theorem map_mem_span_orderedProd (h : ∀ i j, ∃ c : R, E i * E j + E j * E i = c • 1)
    (h' : ∀ i, ∃ c : R, E i * E i = c • 1) (x : W) (s : Finset ι) (i : ι) :
    E i (orderedProd E s x) ∈
      Submodule.span R ((orderedProd E · x) '' Set.Iic (insert i s)) := by
  induction s using Finset.induction_on_min generalizing i with
  | empty =>
    refine Submodule.subset_span ⟨insert i ∅, Set.self_mem_Iic, ?_⟩
    dsimp only
    rw [orderedProd_insert E (by simp), Module.End.mul_apply]
  | insert a s ha ih =>
    rcases lt_trichotomy i a with hi | rfl | hi
    · refine Submodule.subset_span ⟨insert i (insert a s), Set.self_mem_Iic, ?_⟩
      dsimp only
      rw [orderedProd_insert E (i := i), Module.End.mul_apply]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨hi, fun j hj => hi.trans (ha j hj)⟩
    · obtain ⟨c, hc⟩ := h' i
      rw [orderedProd_insert E ha, Module.End.mul_apply, ← Module.End.mul_apply, hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span
        ⟨s, Set.mem_Iic.2 fun j hj => by simp [hj], rfl⟩)
    · obtain ⟨c, hc⟩ := h i a
      have e (y : W) : E i (E a y) = c • y - E a (E i y) :=
        eq_sub_of_add_eq (LinearMap.congr_fun hc y)
      rw [orderedProd_insert E ha, Module.End.mul_apply, e]
      refine sub_mem (Submodule.smul_mem _ c (Submodule.subset_span
        ⟨s, Set.mem_Iic.2 fun j hj => by simp [hj], rfl⟩)) ?_
      refine (Submodule.map_span_le (E a) _ _).2 ?_ (Submodule.mem_map_of_mem (ih i))
      rintro _ ⟨t, ht, rfl⟩
      have ht := Set.mem_Iic.1 ht
      refine Submodule.subset_span ⟨insert a t, Set.mem_Iic.2 ?_, ?_⟩
      · rw [Finset.insert_comm]
        exact Finset.insert_subset_insert a ht
      · dsimp only
        rw [orderedProd_insert E, Module.End.mul_apply]
        intro j hj
        rcases Finset.mem_insert.1 (ht hj) with rfl | hj
        exacts [hi, ha j hj]

variable {D : ι → Module.End R W} {x : W}

theorem map_orderedProd_eq_zero {i : ι} {s : Finset ι} (h : ∀ j ∈ s, D i * E j + E j * D i = 0)
    (hx : D i x = 0) : D i (orderedProd E s x) = 0 := by
  induction s using Finset.induction_on_min with
  | empty => simpa using hx
  | insert a s ha ih =>
    have e := LinearMap.congr_fun (h a (Finset.mem_insert_self a s)) (orderedProd E s x)
    rw [orderedProd_insert E ha, Module.End.mul_apply]
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      ih fun j hj => h j (Finset.mem_insert_of_mem hj), map_zero, add_zero] at e
    exact e

/-- A linear combination of ordered products with coefficients that are not all zero does not lie in
a subspace that the operators `D i` preserve, if the multiples of `x` do not. -/
theorem eq_zero_of_sum_orderedProd_mem {p : Submodule R W} {J : Finset ι}
    (h : ∀ i ∈ J, ∀ j ∈ J, D i * E j + E j * D i = if i = j then 1 else 0)
    (hp : ∀ i ∈ J, ∀ y ∈ p, D i y ∈ p) (hD : ∀ i ∈ J, D i x = 0)
    (hx : ∀ r : R, r • x ∈ p → r = 0) {c : Finset ι → R}
    (hc : ∑ s ∈ J.powerset, c s • orderedProd E s x ∈ p) {s : Finset ι} (hs : s ⊆ J) : c s = 0 := by
  induction J using Finset.induction_on_min generalizing c s with
  | empty =>
    obtain rfl := Finset.subset_empty.1 hs
    exact hx _ (by simpa using hc)
  | insert a J ha ih =>
    have haJ : a ∉ J := fun h => (ha a h).false
    have hJ {i} (hi : i ∈ J) : i ∈ insert a J := Finset.mem_insert_of_mem hi
    have ih {c : Finset ι → R} := ih (c := c) (fun i hi j hj => h i (hJ hi) j (hJ hj))
      (fun i hi => hp i (hJ hi)) fun i hi => hD i (hJ hi)
    have h0 {t} (ht : t ∈ J.powerset) : D a (orderedProd E t x) = 0 :=
      map_orderedProd_eq_zero (fun j hj => by
        have hj := Finset.mem_powerset.1 ht hj
        rw [h a (Finset.mem_insert_self a J) j (hJ hj), if_neg (ha j hj).ne]) (hD a
          (Finset.mem_insert_self a J))
    have h1 {t} (ht : t ∈ J.powerset) :
        orderedProd E (insert a t) x = E a (orderedProd E t x) := by
      rw [orderedProd_insert E fun j hj => ha j (Finset.mem_powerset.1 ht hj), Module.End.mul_apply]
    have h2 {t} (ht : t ∈ J.powerset) : D a (orderedProd E (insert a t) x) = orderedProd E t x := by
      have e := LinearMap.congr_fun (h a (Finset.mem_insert_self a J) a
        (Finset.mem_insert_self a J)) (orderedProd E t x)
      rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h0 ht, map_zero,
        add_zero, if_pos rfl] at e
      rw [h1 ht, e, Module.End.one_apply]
    rw [Finset.sum_powerset_insert haJ] at hc
    have hc' := hp a (Finset.mem_insert_self a J) _ hc
    rw [map_add, map_sum, map_sum,
      Finset.sum_eq_zero fun t ht => by rw [map_smul, h0 ht, smul_zero], zero_add,
      Finset.sum_congr rfl fun t ht => by rw [map_smul, h2 ht]] at hc'
    have hv {t} (ht : t ⊆ J) : c (insert a t) = 0 := ih (c := fun t => c (insert a t)) hc' ht
    rw [Finset.sum_eq_zero (s := J.powerset) (f := fun t => c (insert a t) • _) fun t ht => by
      rw [hv (Finset.mem_powerset.1 ht), zero_smul], add_zero] at hc
    by_cases has : a ∈ s
    · rw [← Finset.insert_erase has]
      exact hv ((Finset.erase_subset_erase a hs).trans (Finset.erase_insert haJ).subset)
    · exact ih hc ((Finset.subset_insert_iff_of_notMem has).1 hs)

/-- The ordered products are linearly independent. -/
theorem linearIndependent_orderedProd
    (h : ∀ i j, D i * E j + E j * D i = if i = j then 1 else 0) (hD : ∀ i, D i x = 0)
    (hx : ∀ r : R, r • x = 0 → r = 0) :
    LinearIndependent R fun s : Finset ι => orderedProd E s x := by
  refine linearIndependent_iff'.2 fun S c hc s hs => ?_
  have hS {t} (ht : t ∈ S) : t ⊆ S.sup id := Finset.le_sup (f := id) ht
  have := eq_zero_of_sum_orderedProd_mem (p := ⊥) (J := S.sup id) (x := x)
    (c := fun t => if t ∈ S then c t else 0) (fun i _ j _ => h i j) (fun i _ y hy => by
      rw [(Submodule.mem_bot R).1 hy, map_zero]; exact zero_mem _) (fun i _ => hD i)
      (fun r hr => hx r ((Submodule.mem_bot R).1 hr)) ?_ (hS hs)
  · rwa [if_pos hs] at this
  · rw [Submodule.mem_bot, ← hc]
    refine (Finset.sum_subset (fun t ht => Finset.mem_powerset.2 (hS ht))
      fun t _ ht => ?_).symm.trans (Finset.sum_congr rfl fun t ht => ?_)
    · rw [if_neg ht, zero_smul]
    · rw [if_pos ht]

end CliffordAlgebra

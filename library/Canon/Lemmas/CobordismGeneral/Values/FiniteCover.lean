import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Properties of open sets that glue over finite covers

A property of open sets that passes from two sets and their intersection to their union holds on
every finite union of members of a family closed under intersections on which it holds.  The
nonzero vectors of a finite-dimensional coordinate space are such a union of open convex sets: the
half spaces on which one coordinate has a given sign.

## Main results

* `CobordismGeneral.Values.property_biUnion_of_inter`: gluing over finite unions.
* `CobordismGeneral.Values.property_ne_zero`: from open convex sets to all nonzero vectors.
-/

open Set

namespace CobordismGeneral.Values

variable {X : Type*} [TopologicalSpace X] {P : Set X → Prop}

/-- **Gluing over finite unions.** A property of open sets which holds on the empty set and on the
members of a family closed under intersections, and which passes from two open sets and their
intersection to their union, holds on every finite union of members. -/
theorem property_biUnion_of_inter (hempty : P ∅)
    (hunion : ∀ U V, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V))
    (ℰ : Set (Set X)) (hopen : ∀ U ∈ ℰ, IsOpen U) (hinter : ∀ U ∈ ℰ, ∀ V ∈ ℰ, U ∩ V ∈ ℰ)
    (hP : ∀ U ∈ ℰ, P U) {ι : Type*} (t : Finset ι) (W : ι → Set X) (hW : ∀ i, W i ∈ ℰ) :
    P (⋃ i ∈ t, W i) := by
  classical
  induction t using Finset.induction_on generalizing W with
  | empty => simpa using hempty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine hunion _ _ (hopen _ (hW a)) (isOpen_biUnion fun i _ ↦ hopen _ (hW i)) (hP _ (hW a))
      (ih W hW) ?_
    rw [inter_iUnion₂]
    exact ih _ fun i ↦ hinter _ (hW a) _ (hW i)

/-- **From convex sets to all nonzero vectors.** A property of open sets of a coordinate space
which holds on the empty set and on the nonempty open convex sets on which one coordinate keeps a
nonzero sign, and which passes from two open sets and their intersection to their union, holds on
the set of all nonzero vectors. -/
theorem property_ne_zero {ι : Type*} [Fintype ι] {P : Set (ι → ℝ) → Prop} (hempty : P ∅)
    (hunion : ∀ U V, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V))
    (hconvex : ∀ U, IsOpen U → Convex ℝ U → U.Nonempty →
      (∃ i, (∀ b ∈ U, 0 < b i) ∨ ∀ b ∈ U, b i < 0) → P U) :
    P {b | b ≠ 0} := by
  let ℰ : Set (Set (ι → ℝ)) :=
    {U | IsOpen U ∧ Convex ℝ U ∧ ∃ i, (∀ b ∈ U, 0 < b i) ∨ ∀ b ∈ U, b i < 0}
  let W : ι × Bool → Set (ι → ℝ) := fun p ↦
    cond p.2 {b | 0 < b p.1} {b | b p.1 < 0}
  have hW : ∀ p, W p ∈ ℰ := by
    rintro ⟨i, _ | _⟩
    · exact ⟨isOpen_lt (continuous_apply i) continuous_const,
        convex_halfSpace_lt (IsLinearMap.mk (fun _ _ ↦ rfl) fun _ _ ↦ rfl) 0,
        i, .inr fun _ h ↦ h⟩
    · exact ⟨isOpen_lt continuous_const (continuous_apply i),
        convex_halfSpace_gt (IsLinearMap.mk (fun _ _ ↦ rfl) fun _ _ ↦ rfl) 0,
        i, .inl fun _ h ↦ h⟩
  have e : {b : ι → ℝ | b ≠ 0} = ⋃ p ∈ (Finset.univ : Finset (ι × Bool)), W p := by
    ext b
    simp only [mem_ofPred_eq, Finset.mem_univ, iUnion_true, mem_iUnion, Prod.exists,
      Bool.exists_bool, ne_eq, funext_iff, Pi.zero_apply, not_forall, W, cond_true, cond_false]
    exact exists_congr fun i ↦ lt_or_lt_iff_ne.symm
  rw [e]
  refine property_biUnion_of_inter hempty hunion ℰ (fun _ h ↦ h.1)
    (fun U hU V hV ↦ ⟨hU.1.inter hV.1, hU.2.1.inter hV.2.1, let ⟨i, hi⟩ := hU.2.2
      ⟨i, hi.imp (fun hi b hb ↦ hi b hb.1) fun hi b hb ↦ hi b hb.1⟩⟩) ?_ _ W hW
  rintro U ⟨hU, hc, hi⟩
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact hempty
  · exact hconvex U hU hc hne hi

end CobordismGeneral.Values

/-
A curve of unordered pairs of points of the punctured disc consists of two arcs that never meet.
-/
import Canon.Braid.Homological.PairConfig
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves of unordered pairs

Bigelow writes a closed curve of unordered pairs of points as a pair of arcs, which are both closed
or follow one another.  Here this is proved for the space `Braid.PairConfig P`: the ordered pairs
are a two-sheeted covering of it, so once the two points at the beginning are put in order there is
exactly one such pair of arcs.  In the space of all pairs, with a point allowed to be taken twice,
two arcs that meet could be continued in two ways.

## Main results

* `Checks.OrderedArcs.isCoveringMap_forget`: the ordered pairs cover the unordered ones.
* `Checks.OrderedArcs.existsUnique_arcs`: a curve of pairs is a pair of arcs.
* `Checks.OrderedArcs.eq_or_eq_swap_of_closed`: for a closed curve the two arcs are closed or each
  ends where the other begins.
-/

open Topology unitInterval

namespace Checks.OrderedArcs

open Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The ordered pair with its two points exchanged. -/
def swap (w : orderedConfig P) : orderedConfig P :=
  ⟨w.1.swap, w.2.2.1, w.2.1, w.2.2.2.symm⟩

/-- The exchange of the two points is continuous. -/
theorem continuous_swap : Continuous (swap P) :=
  (_root_.continuous_swap.comp continuous_subtype_val).subtype_mk _

/-- The unordered pair of an ordered one. -/
def forget (w : orderedConfig P) : PairConfig P :=
  Quotient.mk (swapSetoid P) w

variable {P}

/-- Ordered pairs give the same unordered pair when they agree up to order. -/
theorem forget_eq_forget_iff {v w : orderedConfig P} :
    forget P v = forget P w ↔ v = w ∨ v = swap P w :=
  Quotient.eq.trans (or_congr Subtype.ext_iff.symm (Subtype.ext_iff (a2 := swap P w)).symm)

variable (P)

/-- **The ordered pairs are a covering of the unordered ones.** -/
theorem isCoveringMap_forget : IsCoveringMap (forget P) := by
  let act : MulAction ℤˣ (orderedConfig P) :=
    { smul := fun u w => if u = 1 then w else swap P w
      one_smul := fun w => if_pos rfl
      mul_smul := fun u v w => by
        rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
        · rfl
        · rfl
        · rfl
        · rfl }
  have hq : IsQuotientCoveringMap (forget P) ℤˣ :=
    { toIsQuotientMap := isQuotientMap_quot_mk
      continuous_const_smul := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact continuous_id
        · exact continuous_swap P
      apply_eq_iff_mem_orbit := by
        intro v w
        rw [forget_eq_forget_iff]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨1, rfl⟩
          · exact ⟨-1, rfl⟩
        · rintro ⟨u, rfl⟩
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      disjoint := fun w => by
        obtain ⟨A, B, hA, hB, hwA, hwB, hAB⟩ := t2_separation w.2.2.2
        refine ⟨{v | v.1.1 ∈ A ∧ v.1.2 ∈ B}, ?_, fun u => ?_⟩
        · exact ((hA.prod hB).preimage continuous_subtype_val).mem_nhds ⟨hwA, hwB⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, hv'⟩
          rcases Int.units_eq_one_or u with rfl | rfl
          · rfl
          · exact (Set.disjoint_left.1 hAB hv'.1 hv.2).elim }
  exact hq.isCoveringMap

variable {P}

/-- **A curve of pairs is a pair of arcs.**  For a curve of unordered pairs and an order of the two
points at its beginning there is exactly one curve of ordered pairs that begins with this order
and consists of the same pairs. -/
theorem existsUnique_arcs (γ : C(I, PairConfig P)) {w : orderedConfig P} (hw : forget P w = γ 0) :
    ∃! β : C(I, orderedConfig P), β 0 = w ∧ ∀ s, forget P (β s) = γ s := by
  obtain ⟨β, hβ, h0⟩ := (isCoveringMap_forget P).exists_path_lifts γ w hw.symm
  refine ⟨β, ⟨h0, congrFun hβ⟩, fun β' ⟨h0', hβ'⟩ => ?_⟩
  exact ContinuousMap.coe_injective ((isCoveringMap_forget P).eq_of_comp_eq β'.continuous
    β.continuous ((funext hβ').trans hβ.symm) 0 (h0'.trans h0.symm))

/-- The two arcs of a closed curve of pairs are closed or each ends where the other begins. -/
theorem eq_or_eq_swap_of_closed {γ : C(I, PairConfig P)} (hγ : γ 1 = γ 0)
    {β : C(I, orderedConfig P)} (hβ : ∀ s, forget P (β s) = γ s) :
    β 1 = β 0 ∨ β 1 = swap P (β 0) :=
  forget_eq_forget_iff.1 (by rw [hβ, hβ, hγ])

end Checks.OrderedArcs

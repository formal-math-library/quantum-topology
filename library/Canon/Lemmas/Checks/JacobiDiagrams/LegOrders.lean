/-
The symmetrization map is the average over all orders of the legs.
-/
import Mathlib.Data.Fintype.Perm
import Canon.Jacobi.Symmetrization

/-!
# Symmetrization as an average over the orders of the legs

The value of the symmetrization map `χ_x` of Bar-Natan, Le and Thurston is a mean: every linear
order of the legs with the label `x` puts them on an interval, and the diagrams that arise are added
and divided by their number. `Jacobi.symmetrization` sums over the permutations of the list of these
legs. Here an order is a numbering of their set, and for a single label the two agree.

## Main definitions

* `Checks.LegOrders.Numbering D x`: the ways of ordering the legs of `D` labelled by `x`.
* `Checks.LegOrders.attach D x e`: the diagram with these legs attached to an interval.

## Main statements

* `Checks.LegOrders.symmetrization_of_eq_average`: the map `χ_x` is the average.

## See more

* D. Bar-Natan, T. Le and D. Thurston, section 2.3
-/

namespace Checks.LegOrders

open Jacobi

section Lists

variable {α : Type*} {l : List α} (hl : l.Nodup)

include hl in
/-- The entries of a list without repetitions, in the order of a numbering, are a permutation of the
list. -/
theorem ofFn_perm (e : Fin l.length ≃ {y // y ∈ l}) : (List.ofFn fun i => (e i : α)).Perm l := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 fun i j h => e.injective (Subtype.ext h))
    hl).2 fun a => ?_
  rw [List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun ha => ⟨e.symm ⟨a, ha⟩, by simp⟩⟩

include hl in
/-- The sum over the permutations of a list without repetitions is the sum over the numberings of
its entries. -/
theorem sum_permutations [DecidableEq α] {M : Type*} [AddCommMonoid M] (f : List α → M) :
    (l.permutations.map f).sum =
      ∑ e : Fin l.length ≃ {y // y ∈ l}, f (List.ofFn fun i => (e i : α)) := by
  rw [← List.sum_toFinset f (List.nodup_permutations l hl)]
  symm
  refine Finset.sum_bij (fun e _ => List.ofFn fun i => (e i : α))
    (fun e _ => List.mem_toFinset.2 (List.mem_permutations.2 (ofFn_perm hl e)))
    (fun e _ e' _ h => Equiv.ext fun i => Subtype.ext (congrFun (List.ofFn_injective h) i))
    (fun q hq => ?_) fun _ _ => rfl
  have hp := List.mem_permutations.1 (List.mem_toFinset.1 hq)
  refine ⟨(finCongr hp.length_eq.symm).trans ((List.Nodup.getEquiv q (hp.nodup_iff.2 hl)).trans
    (Equiv.subtypeEquivRight fun _ => hp.mem_iff)), Finset.mem_univ _, ?_⟩
  exact List.ext_getElem (by simp [hp.length_eq]) fun i h1 h2 => by simp

end Lists

variable {S : Type}

/-- A way of ordering the legs of a diagram labelled by `x`: each gets a number. -/
abbrev Numbering (D : TangleDiagram S) (x : S) : Type :=
  Fin (D.legs x).length ≃ {y // y ∈ D.legs x}

variable [DecidableEq S]

/-- The diagram in which the legs labelled by `x` are attached to an oriented interval in a given
order. -/
def attach (D : TangleDiagram S) (x : S) (e : Numbering D x) : TangleDiagram S where
  V := D.V
  L := D.L
  graph := D.graph
  legs s := if s = x then List.ofFn fun i => (e i : D.L) else D.legs s
  legs_nodup s := by
    split
    · exact (ofFn_perm (D.legs_nodup x) e).nodup_iff.2 (D.legs_nodup x)
    · exact D.legs_nodup s
  legs_disjoint s t h y hs ht := by
    have key : ∀ s, y ∈ (if s = x then List.ofFn fun i => (e i : D.L) else D.legs s) →
        y ∈ D.legs s := by
      intro s hs
      split at hs
      · next h => exact h ▸ (ofFn_perm (D.legs_nodup x) e).mem_iff.1 hs
      · exact hs
    exact D.legs_disjoint s t h (key s hs) (key t ht)
  legs_cover y := by
    obtain ⟨s, hs⟩ := D.legs_cover y
    refine ⟨s, ?_⟩
    split
    · next h => exact (ofFn_perm (D.legs_nodup x) e).mem_iff.2 (h ▸ hs)
    · exact hs
  linked_leg := D.linked_leg

/-- Setting the legs labelled by `x` to the order of a numbering attaches them in this order. -/
theorem setLegs_ofFn (D : TangleDiagram S) (x : S) (e : Numbering D x) :
    D.setLegs x (List.ofFn fun i => (e i : D.L)) = attach D x e := by
  have h : Function.update D.legs x (D.reorder x (List.ofFn fun i => (e i : D.L))) =
      fun s => if s = x then List.ofFn fun i => (e i : D.L) else D.legs s := by
    funext s
    rw [Function.update_apply, D.reorder_of_perm (ofFn_perm (D.legs_nodup x) e)]
  unfold TangleDiagram.setLegs attach
  congr

/-- **The map `χ_x` is a mean**: its value on `D` is the sum of the diagrams `attach D x e` over the
numberings `e` of the legs with the label `x`, divided by the number of these numberings. -/
theorem symmetrization_of_eq_average {k : Type*} [Field k] [CharZero k] {x : S}
    {κ κ' : S → SiteKind} (hx : κ x = SiteKind.asterisk ∧ κ' x = SiteKind.interval)
    (hκ : ∀ t, t ≠ x → κ' t = κ t) (D : TangleDiagram S) :
    symmetrization k [x] κ κ' (List.nodup_singleton x)
        (fun _ ht => List.mem_singleton.1 ht ▸ hx)
        (fun t ht => hκ t fun e => ht (e ▸ List.mem_singleton_self x)) (TangleSpace.of k κ D) =
      (Fintype.card (Numbering D x) : k)⁻¹ •
        ∑ e : Numbering D x, TangleSpace.of k κ' (attach D x e) := by
  refine (TangleSpace.lift_of _ _ _ _ _ _ D).trans ?_
  rw [TangleDiagram.reorderings_cons, TangleDiagram.reorderings_nil, List.flatMap_singleton,
    List.map_map, List.map_singleton, List.prod_singleton, sum_permutations (D.legs_nodup x),
    Fintype.card_equiv (List.Nodup.getEquiv _ (D.legs_nodup x)), Fintype.card_fin]
  exact congrArg _ (Finset.sum_congr rfl fun e _ => congrArg _ (setLegs_ofFn D x e))

end Checks.LegOrders

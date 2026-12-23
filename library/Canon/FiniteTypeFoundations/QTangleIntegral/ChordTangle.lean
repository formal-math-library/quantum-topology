import Canon.Lemmas.Jacobi.CodeDiagram.Pairing
import Canon.Lemmas.StrandChord.Lifts
import Mathlib.Data.List.Sort

/-!
# Chord diagrams on strands as Jacobi diagrams on a skeleton

A chord diagram whose end points carry a component and a height is a Jacobi diagram without
trivalent vertices: the legs on a component are met in the order of increasing height.

## Main definitions

* `FiniteTypeFoundations.sortByHeight`: the points over a component, by increasing height.
* `FiniteTypeFoundations.chordTangle`: the Jacobi diagram of a chord diagram on strands.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord

variable {X L : Type}

section sort

variable [Fintype L] [DecidableEq X] (key : L → X × ℕ)

/-- The elements over the component `x`, in the order of increasing height, for a placing `key`
of finitely many points by component and height. -/
def sortByHeight (x : X) : List L :=
  (Finset.univ.filter fun l => (key l).1 = x).toList.mergeSort
    fun a b => decide ((key a).2 ≤ (key b).2)

theorem mem_sortByHeight {x : X} {l : L} : l ∈ sortByHeight key x ↔ (key l).1 = x := by
  simp [sortByHeight]

theorem nodup_sortByHeight (x : X) : (sortByHeight key x).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem sortByHeight_disjoint {x y : X} (h : x ≠ y) :
    (sortByHeight key x).Disjoint (sortByHeight key y) := fun _ hx hy =>
  h (((mem_sortByHeight key).mp hx).symm.trans ((mem_sortByHeight key).mp hy))

theorem exists_mem_sortByHeight (l : L) : ∃ x, l ∈ sortByHeight key x :=
  ⟨(key l).1, (mem_sortByHeight key).mpr rfl⟩

/-- The Jacobi diagram without trivalent vertices whose legs are the points, joined in pairs by
`τ`, and met on each component in the order of increasing height. -/
def placedTangle [DecidableEq L] (τ : L → L) (hτ : Function.Involutive τ) (hτ' : ∀ l, τ l ≠ l) :
    Jacobi.TangleDiagram X :=
  Jacobi.pairingFamily τ hτ hτ' (sortByHeight key) (nodup_sortByHeight key)
    (fun _ _ => sortByHeight_disjoint key) (exists_mem_sortByHeight key)

end sort

section chord

variable [DecidableEq X] {T : Finset (Sym2 (X × ℕ))}

/-- The other end point of the chord through an end point of a chord set; for a valid chord set
it is unique (`FiniteTypeFoundations.partner_eq`). -/
def partner (z : {z // z ∈ Raw.points T}) : {z // z ∈ Raw.points T} :=
  have h := Classical.choose_spec (Raw.mem_points.mp z.2)
  ⟨Sym2.Mem.other h.2, Raw.mem_points.mpr ⟨_, h.1, Sym2.other_mem h.2⟩⟩

theorem mk_partner_mem (z : {z // z ∈ Raw.points T}) : s(z.1, (partner z).1) ∈ T := by
  have h := Classical.choose_spec (Raw.mem_points.mp z.2)
  have e : s(z.1, (partner z).1) = Classical.choose (Raw.mem_points.mp z.2) :=
    Sym2.other_spec h.2
  rw [e]
  exact h.1

theorem partner_eq (hT : Raw.IsValid T) {z w : {z // z ∈ Raw.points T}}
    (h : s(z.1, w.1) ∈ T) : partner z = w :=
  Subtype.ext (Sym2.congr_right.mp
    (hT.eq_of_mem (mk_partner_mem z) h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)))

theorem partner_involutive (hT : Raw.IsValid T) :
    Function.Involutive (partner (T := T)) := fun z =>
  partner_eq hT (by rw [Sym2.eq_swap]; exact mk_partner_mem z)

theorem partner_ne (hT : Raw.IsValid T) (z : {z // z ∈ Raw.points T}) : partner z ≠ z := by
  intro h
  have := mk_partner_mem z
  rw [h] at this
  exact hT.1 _ this (Sym2.mk_isDiag_iff.mpr rfl)

/-- The Jacobi diagram of a chord diagram on the strands `X`: its legs are the end points of the
chords, an edge joins the two ends of every chord, and the legs on a component are met in the
order of increasing height, which is the direction of the component. -/
def chordTangle (D : Diagram X) : Jacobi.TangleDiagram X :=
  placedTangle (fun z : {z // z ∈ Raw.points D.chords} => z.1) partner
    (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords)

end chord

end FiniteTypeFoundations

end

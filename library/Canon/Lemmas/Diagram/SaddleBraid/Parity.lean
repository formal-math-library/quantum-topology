/-
The ends of the four arcs at one crossing, joined off the crossing.
-/
import Canon.Diagram.Resolve

/-!
# Four arcs at a crossing, joined away from it

Let a pairing of darts have directions which alternate around one crossing `c` and pass straight on
at all others.  A set of crossings closed under the arcs off `c` has as many arcs into `c` as out
of it.  So the far ends of the four arcs at `c` are joined off `c` in one of the two patterns of
the smoothings of `c`.

## Main results

* `Diagram.PD.joined_off_crossing`: the two patterns.
-/

namespace Diagram

namespace PD

/-- Two crossings are neighbours off `c` if an arc that does not end at `c` joins them. -/
def AdjacentOff (Q : PD) (c : Q.Crossing) (u v : Q.Crossing) : Prop :=
  ∃ a : Q.Dart, a.1 = u ∧ (Q.edge a).1 = v ∧ a.1 ≠ c ∧ (Q.edge a).1 ≠ c

variable {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool}

/-- A set of crossings off `c` that is closed under the arcs off `c` has as many arcs into `c` as
out of it. -/
theorem sum_ends_eq_zero (hedge : ∀ d, out (Q.edge d) = !out d)
    (hopp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d) (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c)
    (S : Q.Crossing → Bool) (hS : ∀ u v, Q.AdjacentOff c u v → S u = S v) :
    ∑ j : ZMod 4, (if S (Q.edge (c, j)).1 then (if out (c, j) then (1 : ℤ) else -1) else 0)
      = 0 := by
  classical
  let g : Q.Dart → ℤ := fun d =>
    if d.1 = c then 0 else if S d.1 then (if out d then 1 else -1) else 0
  have hg : ∑ d, g d = 0 := by
    refine Finset.sum_involution (fun d _ => Q.opp d) (fun d _ => ?_) (fun d _ _ => ?_)
      (fun d _ => Finset.mem_univ _) (fun d _ => ?_)
    · by_cases hd : d.1 = c
      · simp [g, hd, show (Q.opp d).1 = d.1 from rfl]
      · simp only [g, show (Q.opp d).1 = d.1 from rfl, if_neg hd, hopp d hd]
        cases S d.1 <;> cases out d <;> simp
    · intro h
      exact (by decide : ∀ j : ZMod 4, j + 2 ≠ j) d.2 (congrArg Prod.snd h)
    · obtain ⟨u, j⟩ := d
      exact Prod.ext rfl ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) j)
  have hint : ∑ d ∈ Finset.univ.filter (fun d : Q.Dart => (Q.edge d).1 ≠ c), g d = 0 := by
    refine Finset.sum_involution (fun d _ => if d.1 = c then d else Q.edge d)
      (fun d hd => ?_) (fun d hd hne => ?_) (fun d hd => ?_) (fun d hd => ?_)
    · rw [Finset.mem_filter] at hd
      by_cases h1 : d.1 = c
      · simp [g, h1]
      · simp only [g, if_neg h1, if_neg hd.2, hedge]
        rw [hS d.1 (Q.edge d).1 ⟨d, rfl, rfl, h1, hd.2⟩]
        cases S (Q.edge d).1 <;> cases out d <;> simp
    · have h1 : d.1 ≠ c := fun h1 => hne (by simp [g, h1])
      rw [if_neg h1]
      exact Q.edge_ne d
    · rw [Finset.mem_filter] at hd ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      split_ifs with h1
      exacts [hd.2, by rwa [Q.edge_edge]]
    · rw [Finset.mem_filter] at hd
      by_cases h1 : d.1 = c
      · simp [h1]
      · simp [if_neg h1, hd.2, Q.edge_edge]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun d : Q.Dart => (Q.edge d).1 ≠ c) g
  rw [hint, zero_add, hg] at hsplit
  have hbij : ∑ d ∈ Finset.univ.filter (fun d : Q.Dart => ¬ (Q.edge d).1 ≠ c), g d =
      ∑ j : ZMod 4, g (Q.edge (c, j)) := by
    refine Finset.sum_nbij' (fun d => (Q.edge d).2) (fun j => Q.edge (c, j))
      (fun d _ => Finset.mem_univ _) (fun j _ => ?_) (fun d hd => ?_) (fun j _ => ?_)
      (fun d hd => ?_)
    · simp [Q.edge_edge]
    · simp only [Finset.mem_filter, not_not] at hd
      rw [← hd.2, Prod.mk.eta, Q.edge_edge]
    · simp [Q.edge_edge]
    · simp only [Finset.mem_filter, not_not] at hd
      rw [← hd.2, Prod.mk.eta, Q.edge_edge]
  rw [hbij] at hsplit
  have hval : ∀ j : ZMod 4, g (Q.edge (c, j)) =
      -(if S (Q.edge (c, j)).1 then (if out (c, j) then (1 : ℤ) else -1) else 0) := fun j => by
    simp only [g, if_neg (hnd j), hedge]
    cases S (Q.edge (c, j)).1 <;> cases out (c, j) <;> simp
  rw [Finset.sum_congr rfl fun j _ => hval j, Finset.sum_neg_distrib, neg_eq_zero] at hsplit
  exact hsplit

/-- **The four arcs at a crossing are joined off it as one of its smoothings joins them.** -/
theorem joined_off_crossing (hedge : ∀ d, out (Q.edge d) = !out d)
    (hopp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d) (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c)
    (halt : ∀ j, out (c, j + 1) = !out (c, j)) :
    (Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 0)).1 (Q.edge (c, 1)).1 ∧
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 2)).1 (Q.edge (c, 3)).1) ∨
    (Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 0)).1 (Q.edge (c, 3)).1 ∧
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 2)).1 (Q.edge (c, 1)).1) := by
  classical
  have key : ∀ j₀ : ZMod 4,
      ∑ j : ZMod 4, (if decide (Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, j₀)).1
        (Q.edge (c, j)).1) then (if out (c, j) then (1 : ℤ) else -1) else 0) = 0 :=
    fun j₀ => sum_ends_eq_zero hedge hopp hnd
      (fun u => decide (Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, j₀)).1 u))
      fun u v huv => decide_eq_decide.2
        ⟨fun h => h.trans _ _ _ (Relation.EqvGen.rel _ _ huv),
          fun h => h.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ huv))⟩
  have a0 := key 0
  have a2 := key 2
  have h1 := halt 0
  have h2 := halt 1
  have h3 := halt 2
  rw [show (0 : ZMod 4) + 1 = 1 from rfl] at h1
  rw [show (1 : ZMod 4) + 1 = 2 from rfl] at h2
  rw [show (2 : ZMod 4) + 1 = 3 from rfl] at h3
  have u4 : ∀ F : ZMod 4 → ℤ, ∑ j, F j = F 0 + F 1 + F 2 + F 3 := fun F => Fin.sum_univ_four F
  rw [u4] at a0 a2
  simp only [h1, h2, h3, Bool.not_not, decide_eq_true_eq] at a0 a2
  have r := fun j => Relation.EqvGen.refl (r := Q.AdjacentOff c) (Q.edge (c, j)).1
  simp only [r 0, r 2, if_true] at a0 a2
  have s := fun {a b : Q.Crossing} (h : Relation.EqvGen (Q.AdjacentOff c) a b) =>
    Relation.EqvGen.symm a b h
  have t := fun {a b d : Q.Crossing} (h : Relation.EqvGen (Q.AdjacentOff c) a b)
    (h' : Relation.EqvGen (Q.AdjacentOff c) b d) => Relation.EqvGen.trans a b d h h'
  have hsym : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 2)).1 (Q.edge (c, 0)).1 ↔
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 0)).1 (Q.edge (c, 2)).1 := ⟨s, s⟩
  simp only [hsym] at a2
  by_cases e01 : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 0)).1 (Q.edge (c, 1)).1 <;>
    by_cases e03 : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 0)).1 (Q.edge (c, 3)).1 <;>
    by_cases e21 : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 2)).1 (Q.edge (c, 1)).1 <;>
    by_cases e23 : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 2)).1 (Q.edge (c, 3)).1
  all_goals first
    | exact Or.inl ⟨e01, e23⟩
    | exact Or.inr ⟨e03, e21⟩
    | (exfalso
       by_cases e02 : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, 0)).1 (Q.edge (c, 2)).1
       · first
           | exact e23 (t (s e02) e03)
           | exact e21 (t (s e02) e01)
           | (simp only [e01, e03, e21, e23, e02, if_true, if_false] at a0 a2
              cases hout0 : out (c, 0) <;> simp [hout0] at a0 a2)
       · first
           | exact e02 (t e01 (s e21))
           | exact e02 (t e03 (s e23))
           | (simp only [e01, e03, e21, e23, e02, if_true, if_false] at a0 a2
              cases hout0 : out (c, 0) <;> simp [hout0] at a0 a2))

end PD

end Diagram

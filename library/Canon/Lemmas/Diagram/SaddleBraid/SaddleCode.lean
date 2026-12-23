/-
The code of a saddle with the numbers of both sides.
-/
import Canon.Lemmas.Diagram.SaddleResolve

/-!
# Saddle codes with numbers

A saddle code of two numbered links is a code with a crossing around which the directions
alternate, with one number for every dart on each side, each of the two smoothings being the code
of a diagram of one of the links.  The code of a saddle of plane diagrams is one.

## Main definitions

* `Diagram.PD.IsSaddleCode`: the conditions on the code and the numbers.

## Main results

* `Diagram.PD.IsSaddleMarking.notMem_range_comp_iff`: the numbers of a code at a saddle.
* `Diagram.PD.IsSaddleMarking.isSaddleCode`: a code placed at a saddle is a saddle code.
-/

open scoped Manifold
open Metric

namespace Diagram

namespace PD

/-- The directions `out` of `Q` alternate around `c` and pass straight on at the other crossings;
for each of the two values `b` the numbers `comp b` are constant along the arcs and along the
smoothing `b` of `c`, and that smoothing is marked with them on a diagram of the link `L b`. -/
structure IsSaddleCode (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) {n : Bool → ℕ}
    (comp : ∀ b, Q.Dart → Fin (n b))
    (L : ∀ b, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b)) :
    Prop where
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (Q.edge d) = !out d
  /-- A strand passes straight on at the other crossings. -/
  out_opp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d
  /-- The directions alternate around the crossing of the saddle. -/
  out_alt : ∀ j, out (c, j + 1) = !out (c, j)
  /-- The numbers are constant along the arcs. -/
  comp_edge : ∀ b d, comp b (Q.edge d) = comp b d
  /-- The numbers of a side are constant along its smoothing. -/
  comp_smooth : ∀ b j, comp b (Q.smooth (fun _ => b) (c, j)) = comp b (c, j)
  /-- Each smoothing is a numbered code of its link. -/
  marked : ∀ b, ∃ (o : (Q.resolve c b).Orientation) (D : PlaneDiagram (n b))
      (par : (Q.resolve c b).Dart → ℝ),
    (∀ u, o.out u = out (Q.resolveDart c b u)) ∧ D.IsDiagramOf (L b) ∧
      (Q.resolve c b).IsMarking o D (fun u => comp b (Q.resolveDart c b u)) par
  /-- The numbers of a side are those of its darts and one for each loop of the code. -/
  card_range : ∀ b, Nat.card (Set.range (comp b)) + Q.loops = n b

/-- The numbers of the darts of a code at a saddle are those of the curves that meet the disc or
a crossing. -/
theorem IsSaddleMarking.notMem_range_comp_iff {Q : PD} {c : Q.Crossing}
    {out : Q.Dart → Bool} {k : ℕ} {D : PlaneDiagram k}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ} {b : Bool}
    (hm : Q.IsSaddleMarking c out D x r comp par) (ha : Q.HasSaddleArcs c b D x r comp par)
    (i : Fin k) :
    i ∉ Set.range comp ↔ (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r := by
  refine ⟨fun hi => ⟨fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨c', hc', hpt⟩ := hm.bij.surjOn ht
    obtain ⟨hp1, hp2⟩ := hm.point c' hc'
    rcases D.sameParam_or_sameParam hp1 hpt.symm hp2 with hsp | hsp <;> exact hi ⟨_, hsp.1.symm⟩
  · rcases ha.cover i t ht with e | e <;> exact hi ⟨_, e.symm⟩
  · rintro ⟨h₁, h₂⟩ ⟨d, rfl⟩
    by_cases hd : d.1 = c
    · obtain ⟨c', j⟩ := d
      obtain rfl : c' = c := hd
      exact h₂ _ (sphere_subset_closedBall (hm.mem_sphere j))
    · exact h₁ _ (hm.mem_crossings hd)

/-- **A code placed at a saddle is a saddle code.** -/
theorem IsSaddleMarking.isSaddleCode {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool}
    {n : Bool → ℕ} {D : ∀ b, PlaneDiagram (n b)} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {comp : ∀ b, Q.Dart → Fin (n b)} {par : Bool → Q.Dart → ℝ}
    (h : ∀ b, Q.IsSaddleMarking c out (D b) x r (comp b) (par b))
    (ha : ∀ b, Q.HasSaddleArcs c b (D b) x r (comp b) (par b))
    {L : ∀ b, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b)}
    (hL : ∀ b, (D b).IsDiagramOf (L b)) : Q.IsSaddleCode c out comp L where
  out_edge := (h false).out_edge
  out_opp := (h false).out_opp
  out_alt j := by
    rw [(h false).out_saddle, (h false).out_saddle]
    exact (by decide : ∀ j : ZMod 4,
      decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3)) j
  comp_edge b := (h b).comp_edge
  comp_smooth b j := by
    have h02 : ∀ i : ZMod 4, i = 0 ∨ i = 2 →
        comp b (Q.smooth (fun _ => b) (c, i)) = comp b (c, i) := fun i hi =>
      (h b).comp_smooth (ha b) hi
    cases ho : out (c, j)
    · refine h02 j ?_
      rcases (h b).eq_zero_or_two (d := (c, j)) rfl ho with e | e
      exacts [Or.inl (congrArg Prod.snd e), Or.inr (congrArg Prod.snd e)]
    · obtain ⟨i, hi, he⟩ : ∃ i, (i = 0 ∨ i = 2) ∧ Q.smooth (fun _ => b) (c, j) = (c, i) := by
        have hs : out (Q.smooth (fun _ => b) (c, j)) = false := by
          rw [(h b).out_smooth b rfl, ho]
          rfl
        rcases (h b).eq_zero_or_two (Q.smooth_fst _ _) hs with e | e
        exacts [⟨0, Or.inl rfl, e⟩, ⟨2, Or.inr rfl, e⟩]
      have e := h02 i hi
      rw [← he, Q.smooth_involutive] at e
      exact e.symm
  card_range b := by
    have hcompl : Nat.card {i : Fin (n b) // i ∉ Set.range (comp b)} = Q.loops := by
      rw [(h b).loops]
      exact Nat.card_congr
        (Equiv.subtypeEquivRight fun i => (h b).notMem_range_comp_iff (ha b) i)
    classical
    rw [← hcompl, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (· ∈ Set.range (comp b))),
      Nat.card_fin]
  marked b := by
    obtain ⟨o, ho⟩ := (h b).exists_orientation b
    exact ⟨o, D b, _, ho, hL b, (h b).isMarking_resolve (ha b) o ho⟩

end PD

end Diagram

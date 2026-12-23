/-
The blackboard framing numbers of a link turned over.
-/
import Canon.Bridge.Proofs.Hennings.TurnedLink
import Canon.Diagram.SelfWrithe
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe

/-!
# The blackboard framing of a link turned over

A link turned over, reversed and drawn by a code has at every crossing the sign of the crossing
of the plane diagram below it: the orientations of both branches change, as do over and under and
the orientation of the plane. So its blackboard framing numbers are the self-writhes of the
plane diagram.

## Main results

* `Knot.Link.framingNumber_blackboard_turned`: the framing numbers.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Knot.Link

variable {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (α : ℝ)
  {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf K) {d : Canon.LinkDiagram}
  (V : d.Visits (K.turned α))

/-- The point of the plane diagram below a crossing of a code of the turned link. -/
def turnedCrossing (c : Fin d.numCrossings) : EuclideanSpace ℝ (Fin 2) :=
  D (V.strand (c, true)).1 (-(2 * π * (V.strand (c, true)).2))

include hD

theorem turnedCrossing_eq (c : Fin d.numCrossings) (o : Bool) :
    K.turnedCrossing α (D := D) V c = D (V.strand (c, o)).1 (-(2 * π * (V.strand (c, o)).2)) := by
  cases o
  · exact (K.shadow_turned_eq_iff α hD).1 (V.meets c)
  · rfl

omit hD in
theorem not_sameParam_turnedCrossing {x y : Fin d.numCrossings × Bool} (h : x ≠ y) :
    ¬ Diagram.SameParam (V.strand x).1 (V.strand y).1 (-(2 * π * (V.strand x).2))
      (-(2 * π * (V.strand y).2)) := by
  intro hs
  obtain ⟨h1, z, hz⟩ := (congr_iff_sameParam (n := n)).2 hs
  have hx := ((V.mem_range _).1 ⟨x, rfl⟩).1
  have hy := ((V.mem_range _).1 ⟨y, rfl⟩).1
  have h3 : (z : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h4 : (-1 : ℝ) < z := by linarith [hx.1, hy.2]
  have h3' : z < (1 : ℤ) := by exact_mod_cast h3
  have h4' : (-1 : ℤ) < z := by exact_mod_cast h4
  rw [show z = 0 by omega, Int.cast_zero, add_zero] at hz
  exact h (V.injective (Prod.ext h1.symm hz))

theorem turnedCrossing_injective : Function.Injective (K.turnedCrossing α (D := D) V) := by
  intro c c' h
  have hm : ∀ x, (V.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((V.mem_range _).1 ⟨x, rfl⟩).1
  rcases V.generic.double (V.strand (c, true)) (V.strand (c, false)) (V.strand (c', true))
      (hm _) (hm _) (hm _) (V.meets c) ((K.shadow_turned_eq_iff α hD).2 h) with e | e | e
  · simpa using congrArg Prod.snd (V.injective e)
  · exact congrArg Prod.fst (V.injective e)
  · exact congrArg Prod.fst (V.injective e)

/-- Every parameter over a crossing is, up to periods, that of a strand of the code. -/
theorem exists_strand_turned {i : Fin n} {s : ℝ} (h : D i s ∈ D.crossings) :
    ∃ x, (V.strand x).1 = i ∧ Diagram.SameParam i i s (-(2 * π * (V.strand x).2)) := by
  have hs : Diagram.SameParam i i (-(2 * π * Int.fract (-s / (2 * π)))) s := by
    refine ⟨rfl, ⌊-s / (2 * π)⌋, ?_⟩
    rw [Int.fract]
    field_simp
    ring
  obtain ⟨x, hx⟩ := (V.mem_range (i, Int.fract (-s / (2 * π)))).2
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (K.isDoublePoint_turned_iff α hD i _).2 (by rwa [D.apply_eq_of_sameParam hs])⟩
  exact ⟨x, congrArg Prod.fst hx, by rw [hx]; exact hs.symm⟩

/-- The self-crossings are the points below the crossings of the code with both strands on the
component. -/
theorem image_turnedCrossing (i : Fin n) :
    K.turnedCrossing α (D := D) V ''
        {c | (V.strand (c, true)).1 = i ∧ (V.strand (c, false)).1 = i} =
      {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ Diagram.SameParam i i s t} := by
  ext p
  constructor
  · rintro ⟨c, ⟨ht, hf⟩, rfl⟩
    refine ⟨-(2 * π * (V.strand (c, true)).2), -(2 * π * (V.strand (c, false)).2), ?_, ?_, ?_⟩
    · exact (ht ▸ (K.turnedCrossing_eq α hD V c true).symm :)
    · exact (hf ▸ (K.turnedCrossing_eq α hD V c false).symm :)
    · exact fun h => K.not_sameParam_turnedCrossing α V
        (x := (c, true)) (y := (c, false)) (by simp) (by rw [ht, hf]; exact h)
  · rintro ⟨s, t, rfl, ht, hne⟩
    have hp := D.mem_crossings ht.symm hne
    obtain ⟨⟨c, o⟩, hc, hcs⟩ := K.exists_strand_turned α hD V (i := i) (s := s) hp
    obtain ⟨⟨c', o'⟩, hc', hcs'⟩ := K.exists_strand_turned α hD V (i := i) (s := t) (ht ▸ hp)
    have e : K.turnedCrossing α (D := D) V c = D i s := by
      rw [K.turnedCrossing_eq α hD V c o, hc, D.apply_eq_of_sameParam hcs]
    have e' : K.turnedCrossing α (D := D) V c' = D i t := by
      rw [K.turnedCrossing_eq α hD V c' o', hc', D.apply_eq_of_sameParam hcs']
    obtain rfl := K.turnedCrossing_injective α hD V (e.trans (ht.symm.trans e'.symm))
    refine ⟨c, ?_, e⟩
    have ho : o ≠ o' := fun h => hne (hcs.trans (h ▸ hcs'.symm))
    cases o <;> cases o' <;> simp_all

/-- The sign of a crossing of the code is the local writhe of the point below it. -/
theorem localWrithe_turnedCrossing (c : Fin d.numCrossings) :
    D.localWrithe (K.turnedCrossing α (D := D) V c) = d.sign c := by
  have heq := ((K.turnedCrossing_eq α hD V c false).symm.trans
    (K.turnedCrossing_eq α hD V c true))
  have hns := K.not_sameParam_turnedCrossing α V (x := (c, false)) (y := (c, true)) (by simp)
  have ho : D.IsOver (V.strand (c, false)).1 (-(2 * π * (V.strand (c, false)).2)) := by
    rw [hD.2 _ _ _ _ heq hns]
    have h := V.higher c
    rw [K.turned_height, K.turned_height, neg_lt_neg_iff] at h
    exact h
  have hu := (D.isOver_xor heq hns).1 ho
  have hp := V.positive c
  rw [K.planeCross_turned α hD] at hp
  have hdet := D.planeDet_deriv_ne_zero heq hns
  have hanti : ∀ a b : EuclideanSpace ℝ (Fin 2),
      Diagram.planeDet a b = -Diagram.planeDet b a := fun a b => by
    simp only [Diagram.planeDet]; ring
  rw [K.turnedCrossing_eq α hD V c false, Canon.LinkDiagram.sign]
  have h4 : 0 < (2 * π) ^ 2 := by positivity
  rcases lt_or_gt_of_ne hdet with h | h
  · rw [D.localWrithe_eq_neg_one heq ho hu h, if_neg]
    rw [hp, neg_mul, Left.neg_pos_iff, hanti]
    exact fun h' => absurd h' (not_lt.2 (mul_nonneg h4.le (neg_nonneg.2 h.le)))
  · rw [D.localWrithe_eq_one heq ho hu h, if_pos]
    rw [hp, neg_mul, Left.neg_pos_iff, hanti]
    exact mul_neg_of_pos_of_neg h4 (neg_neg_of_pos h)

/-- The blackboard framing numbers of the turned link are the self-writhes of the diagram. -/
theorem framingNumber_blackboard_turned (hd : d.IsProjectionOf (K.turned α)) (i : Fin n) :
    ((K.turned α).blackboard hd.1.immersed).framingNumber i = D.selfWrithe i := by
  obtain ⟨V⟩ := hd.nonempty_visits
  classical
  rw [V.framingNumber_blackboard i, Diagram.PlaneDiagram.selfWrithe,
    ← K.image_turnedCrossing α hD V i,
    finsum_mem_image (K.turnedCrossing_injective α hD V).injOn,
    finsum_mem_eq_toFinset_sum, Set.toFinset_ofPred, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [K.localWrithe_turnedCrossing α hD V c]

end Knot.Link

end

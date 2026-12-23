/-
A smoothing frame at a crossing of a marked plane diagram: the new curves without crossings.
-/
import Canon.Lemmas.Diagram.SmoothingMarking

/-!
# The new curves without crossings of a smoothing frame

Let `(comp, par)` place the darts of a code `P` on a plane diagram `D`, and let `F` be a smoothing
frame of `D` at the crossing of `D` marked by the crossing `c` of `P`.  The new family of curves
of the frame has as many curves without crossings of `D` on them as `D` has components without
crossings, plus the number of circles that the oriented smoothing of `c` closes up in the code.

## Main definitions and results

* `Diagram.PlaneDiagram.SmoothingFrame.IsCleanArc`: an arc of the frame meets no crossing between
  its ends.
* `Diagram.PlaneDiagram.SmoothingFrame.newCurve_free_iff`: a curve of the frame is free of
  crossings exactly when the arcs of its junctions are clean.
* `Diagram.PlaneDiagram.SmoothingFrame.IsAt.edge_endDart_iff`: the arcs of the code at `c`, read
  off from the arcs of the frame.
* `Diagram.PlaneDiagram.SmoothingFrame.IsAt.natCard_free`: the count of the new curves without
  crossings.
-/

open scoped ContDiff

namespace Diagram

namespace PlaneDiagram

namespace SmoothingFrame

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {Q : Type} {F : D.SmoothingFrame Q} {c : P.Crossing}

/-- The arc of `D` that leaves the junction `a` is clean: strictly between the cut where it
starts and the cut where it ends it passes through no crossing of `D`. -/
def IsCleanArc (F : D.SmoothingFrame Q) (a : Bool) : Prop :=
  ∀ t, 0 < t → t < F.len a → D (F.cut (!a)).1 ((F.cut (!a)).2 + t) ∉ D.crossings

/-- A parameter point of `D` near a cut, other than the cut itself, does not lie over a
crossing. -/
theorem notMem_crossings_of_near (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ}
    (ht : |t| ≤ 3 * F.ε) (h0 : t ≠ 0) : D (F.cut a).1 ((F.cut a).2 + t) ∉ D.crossings := by
  rintro ⟨i, j, s, s', h1, h2, hne⟩
  by_cases hs : SameParam (F.cut a).1 i ((F.cut a).2 + t) s
  · exact h0 (F.eq_zero_of_double h2.symm (fun h' => hne (hs.symm.trans h')) a ht
      (SameParam.refl _ _))
  · exact h0 (F.eq_zero_of_double h1.symm hs a ht (SameParam.refl _ _))

/-- A curve of the frame passes through no crossing of `D` exactly when the arcs that leave the
junctions on it are clean. -/
theorem newCurve_free_iff (F : D.SmoothingFrame Q) (q : Q) :
    (∀ θ, F.newCurve (Sum.inr q) θ ∉ D.crossings) ↔ ∀ a, F.comp a = q → F.IsCleanArc a := by
  have hε := F.eps_pos
  constructor
  · intro hfree a ha t ht0 ht1
    subst ha
    rcases lt_or_ge t F.ε with h1 | h1
    · exact F.notMem_crossings_of_near (!a) (by rw [abs_of_pos ht0]; linarith) ht0.ne'
    · rcases le_or_gt t (F.len a - F.ε) with h2 | h2
      · have e : F.newCurve (Sum.inr (F.comp a)) (F.dev a t + ((0 : ℤ) : ℝ) * (2 * Real.pi)) =
            D (F.cut (!a)).1 ((F.cut (!a)).2 + t) := (F.org_of_ge a h1 h2 0).apply_eq
        rw [← e]
        exact hfree _
      · rw [D.apply_eq_of_sameParam (F.sameParam_arc a t)]
        exact F.notMem_crossings_of_near (F.nx a)
          (by rw [abs_of_neg (by linarith)]; linarith) (by linarith)
  · intro hclean θ
    rcases F.exists_org_or_corner (Sum.inr q) θ with ⟨x, hx⟩ | ⟨a, t, m, hj, ht, rfl⟩
    · rw [hx.apply_eq]
      obtain ⟨a, t, m, ha, h1, h2, -, hs⟩ := hx
      rw [D.apply_eq_of_sameParam hs]
      have h3 := F.two_eps_lt_len a
      exact hclean a ha t (by linarith) (by linarith)
    · obtain rfl : q = F.comp a := Sum.inr.inj hj
      rw [F.newCurve_corner a ht m]
      exact F.win_notMem_crossings a ht

/-- The arc of the code that leaves the crossing `c` on the strand `!a` ends at the dart at
which the curve arrives at `c` on the strand `a'` exactly when the arc of `D` that leaves the
junction `a` is clean and ends at the junction `a'`. -/
theorem IsAt.edge_endDart_iff (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par)
    (a a' : Bool) :
    P.edge (endDart o c (!a) true) = endDart o c a' false ↔ F.IsCleanArc a ∧ F.nx a = a' := by
  have hε := F.eps_pos
  have hlen := F.two_eps_lt_len a
  have hX : SameParam (comp (endDart o c (!a) true)) (F.cut (!a)).1
      (par (endDart o c (!a) true)) ((F.cut (!a)).2 + 0) := by
    rw [add_zero]
    exact hF.sameParam_endDart h (!a) true
  obtain ⟨δ, hδ, hfree, hpos, hcases⟩ :=
    hF.run h (out_endDart o c (!a) true) (a := a) le_rfl (by linarith) hX
  rw [zero_add] at hpos hcases
  constructor
  · intro he
    rcases hcases with ⟨hne, -, -⟩ | ⟨hδa, hed⟩
    · exact absurd (by rw [he, endDart_fst]) hne
    · refine ⟨fun t ht0 ht1 => ?_, ?_⟩
      · have := hfree t ⟨ht0, by rw [hδa]; exact ht1⟩
        rwa [zero_add] at this
      · have e : endDart o c (F.nx a) false = endDart o c a' false := hed.symm.trans he
        have h1 := strand_endDart o c (F.nx a) false
        rw [e, strand_endDart] at h1
        exact h1.symm
  · rintro ⟨hclean, rfl⟩
    rcases hcases with ⟨-, h1, h2⟩ | ⟨-, hed⟩
    · exfalso
      refine hclean δ hδ (by linarith) ?_
      rw [← D.apply_eq_of_sameParam hpos]
      exact h.mem_crossings _
    · exact hed

/-- The number of elements with a property in a type all of whose elements are equal to `x`. -/
private theorem natCard_subtype_of_forall_eq {α : Type*} (x : α) (hx : ∀ y : α, y = x) (p : α → Prop)
    [Decidable (p x)] : Nat.card {y // p y} = if p x then 1 else 0 := by
  by_cases hp : p x
  · rw [if_pos hp]
    have : Nonempty {y // p y} := ⟨⟨x, hp⟩⟩
    have : Subsingleton {y // p y} := ⟨fun y z => Subtype.ext ((hx y).trans (hx z).symm)⟩
    exact Nat.card_unique
  · rw [if_neg hp]
    have : IsEmpty {y // p y} := ⟨fun y => hp (hx y.1 ▸ y.2)⟩
    exact Nat.card_of_isEmpty

/-- The number of truth values with a property. -/
private theorem natCard_subtype_bool (p : Bool → Prop) [DecidablePred p] :
    Nat.card {b // p b} = (if p false then 1 else 0) + (if p true then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_bool,
    add_comm]

/-- **The new curves without crossings.**  The curves of the new family of a smoothing frame at
the crossing marked by `c` that pass through no crossing of `D` are as many as the components of
`D` without crossings and the circles closed up in the code by the oriented smoothing of `c`. -/
theorem IsAt.natCard_free [Finite Q] (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par) :
    Nat.card {j : F.Index // ∀ θ, F.newCurve j θ ∉ D.crossings} =
      Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} +
        P.resolveLoops c (P.orientedState o c) := by
  classical
  -- the new family splits into the old components away from the crossing and the new curves
  have e1 : Nat.card {j : F.Index // ∀ θ, F.newCurve j θ ∉ D.crossings} =
      Nat.card {i : {i : Fin k // i ≠ (F.cut false).1 ∧ i ≠ (F.cut true).1} //
        ∀ θ, F.newCurve (Sum.inl i) θ ∉ D.crossings} +
      Nat.card {q : Q // ∀ θ, F.newCurve (Sum.inr q) θ ∉ D.crossings} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr Equiv.subtypeSum
  have e2 : Nat.card {i : {i : Fin k // i ≠ (F.cut false).1 ∧ i ≠ (F.cut true).1} //
        ∀ θ, F.newCurve (Sum.inl i) θ ∉ D.crossings} =
      Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype
      (p := fun i : Fin k => i ≠ (F.cut false).1 ∧ i ≠ (F.cut true).1)
      (q := fun i : Fin k => ∀ t, D i t ∉ D.crossings)
      (fun {i} hi => ⟨fun e => hi (F.cut false).2 (by rw [e]; exact F.cut_mem_crossings false),
        fun e => hi (F.cut true).2 (by rw [e]; exact F.cut_mem_crossings true)⟩))
  have e3 : Nat.card {q : Q // ∀ θ, F.newCurve (Sum.inr q) θ ∉ D.crossings} =
      Nat.card {q : Q // ∀ a, F.comp a = q → F.IsCleanArc a} :=
    Nat.card_congr (Equiv.subtypeEquivRight F.newCurve_free_iff)
  rw [e1, e2, e3]
  congr 1
  -- the circles closed up by the smoothing, through the darts that leave the two junctions
  set S := P.smooth (fun _ => P.orientedState o c) with hSdef
  have hinv : Function.Involutive S := P.smooth_involutive _
  set x := endDart o c true true with hxdef
  set y := endDart o c false true with hydef
  have hSx' : S (endDart o c false false) = x := smooth_endDart o c false
  have hSy' : S (endDart o c true false) = y := smooth_endDart o c true
  have hSx : S x = endDart o c false false := by rw [← hSx']; exact hinv _
  have hSy : S y = endDart o c true false := by rw [← hSy']; exact hinv _
  have hxy : y ≠ x := by
    intro e
    have h1 := strand_endDart o c false true
    rw [← hydef, e, hxdef, strand_endDart] at h1
    exact absurd h1 (by decide)
  have hxy' : y ≠ S x := by
    intro e
    have h1 := out_endDart o c false true
    rw [← hydef, e, hSx, out_endDart] at h1
    exact absurd h1 (by decide)
  have hT1 : P.edge x = S x ↔ F.IsCleanArc false ∧ F.nx false = false := by
    rw [hSx]
    exact hF.edge_endDart_iff h false false
  have hT2 : P.edge y = S y ↔ F.IsCleanArc true ∧ F.nx true = true := by
    rw [hSy]
    exact hF.edge_endDart_iff h true true
  have hT3a : ¬ P.edge x = y := by
    intro e
    have h1 := o.out_edge x
    rw [e, hxdef, hydef, out_endDart, out_endDart] at h1
    exact absurd h1 (by decide)
  have hT3b : P.edge x = S y ↔ F.IsCleanArc false ∧ F.nx false = true := by
    rw [hSy]
    exact hF.edge_endDart_iff h false true
  have hT3c : P.edge (S x) = y ↔ F.IsCleanArc true ∧ F.nx true = false := by
    have h1 : P.edge y = S x ↔ F.IsCleanArc true ∧ F.nx true = false := by
      rw [hSx]
      exact hF.edge_endDart_iff h true false
    rw [← h1]
    constructor
    · intro e
      rw [← e, P.edge_edge]
    · intro e
      rw [← e, P.edge_edge]
  rw [P.resolveLoops_eq c (P.orientedState o c) x y (endDart_fst o c true true)
    (endDart_fst o c false true) hxy hxy', ← hSdef]
  simp only [hT1, hT2, hT3a, hT3b, hT3c, false_and, false_or]
  -- the curves of the frame
  cases hnf : F.nx false
  · -- each junction is followed by itself: two new curves
    have hnt : F.nx true = true := by
      have h1 := F.nx_nx true
      cases hnt : F.nx true
      · rw [hnt, hnf] at h1
        exact absurd h1 (by decide)
      · rfl
    have hnx : ∀ a, F.nx a = a := fun a => by cases a <;> assumption
    have hinj : Function.Injective F.comp := by
      intro a a' he
      rcases (F.comp_eq_iff a a').1 he with h1 | h1
      · exact h1.symm
      · rw [hnx] at h1
        exact h1.symm
    have hsurj : Function.Surjective F.comp := fun q => by
      obtain ⟨a, ha, -⟩ := F.cover q 0
      exact ⟨a, ha⟩
    have e4 : Nat.card {q : Q // ∀ a, F.comp a = q → F.IsCleanArc a} =
        Nat.card {b : Bool // F.IsCleanArc b} :=
      (Nat.card_congr ((Equiv.ofBijective F.comp ⟨hinj, hsurj⟩).subtypeEquiv fun b =>
        ⟨fun hb a ha => by rw [hinj ha]; exact hb, fun H => H b rfl⟩)).symm
    rw [e4, natCard_subtype_bool, hnt]
    by_cases hc0 : F.IsCleanArc false <;> by_cases hc1 : F.IsCleanArc true <;> simp [hc0, hc1]
  · -- the two junctions follow each other: one new curve
    have hnt : F.nx true = false := by
      have h1 := F.nx_nx false
      rw [hnf] at h1
      exact h1
    have hcomp : F.comp false = F.comp true := (F.comp_eq_iff false true).2 (Or.inr hnf.symm)
    have hall : ∀ q : Q, q = F.comp false := fun q => by
      obtain ⟨a, ha, -⟩ := F.cover q 0
      cases a
      · exact ha.symm
      · exact ha.symm.trans hcomp.symm
    have hiff : (∀ a, F.comp a = F.comp false → F.IsCleanArc a) ↔
        F.IsCleanArc false ∧ F.IsCleanArc true :=
      ⟨fun H => ⟨H false rfl, H true hcomp.symm⟩, fun H a _ => by
        cases a
        · exact H.1
        · exact H.2⟩
    rw [natCard_subtype_of_forall_eq (F.comp false) hall, hnt]
    simp only [hiff]
    by_cases hc0 : F.IsCleanArc false <;> by_cases hc1 : F.IsCleanArc true <;> simp [hc0, hc1]

end SmoothingFrame

end PlaneDiagram

end Diagram

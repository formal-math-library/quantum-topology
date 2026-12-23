/-
Changing a crossing of a plane diagram on which a code is placed.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.SkeinWrithe

/-!
# Crossing changes of marked plane diagrams

A crossing change of a plane diagram keeps the curves and moves the overcrossing to the other
branch at one crossing.  If a code is placed on the diagram, the same placing puts the code with
the corresponding crossing changed on the new diagram.  Conversely, the overcrossings at the
crossings of the code determine the plane diagram among those with the same curves.

## Main results

* `Diagram.PlaneDiagram.exists_isOver_switch`: the overcrossing of a plane diagram can be moved
  to the other branch at any one crossing.
* `Diagram.PD.IsMarking.exists_crossingChange`: a placing of a code on a plane diagram places the
  code with one crossing changed on the plane diagram with that crossing changed.
* `Diagram.PD.IsMarking.eq_of_isOver_iff`: two plane diagrams with the same curves and the same
  overcrossings at the crossings of a code placed on one of them are equal.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- **Crossing change of a plane diagram.**  For every crossing `p` of a plane diagram there is a
plane diagram with the same curves in which the overcrossing at `p` is the other branch and the
overcrossings at the other crossings are the same. -/
theorem exists_isOver_switch (D : PlaneDiagram n) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) :
    ∃ D' : PlaneDiagram n, D'.toFun = D.toFun ∧
      ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ p) := by
  obtain ⟨i₀, j₀, s₀, t₀, h1, h2, hne⟩ := hp
  refine ⟨{ toFun := D.toFun
            contDiff' := D.contDiff'
            periodic' := D.periodic'
            deriv_ne_zero' := D.deriv_ne_zero'
            transversal' := D.transversal'
            no_triple' := D.no_triple'
            IsOver := fun i t => (D.IsOver i t ↔ D i t ≠ p)
            isOver_periodic' := ?_
            isOver_crossing' := ?_
            isOver_xor' := ?_ }, rfl, fun _ _ => Iff.rfl⟩
  · intro i t
    rw [D.isOver_periodic, D.periodic i t]
  · intro i s h
    by_cases hs : D i s = p
    · by_cases hi : SameParam i i₀ s s₀
      · exact ⟨j₀, t₀, hs.trans h2.symm, fun h' => hne (hi.symm.trans h')⟩
      · exact ⟨i₀, s₀, hs.trans h1.symm, hi⟩
    · exact D.isOver_crossing (h.2 hs)
  · intro i j s t h hne'
    have hx := D.isOver_xor h hne'
    by_cases hs : D i s = p
    · have ht : D j t = p := h.symm.trans hs
      have e1 : (D.IsOver i s ↔ D i s ≠ p) ↔ ¬ D.IsOver i s :=
        ⟨fun h' ho => h'.1 ho hs, fun h' => ⟨fun ho => absurd ho h', fun hn => absurd hs hn⟩⟩
      have e2 : (D.IsOver j t ↔ D j t ≠ p) ↔ ¬ D.IsOver j t :=
        ⟨fun h' ho => h'.1 ho ht, fun h' => ⟨fun ho => absurd ho h', fun hn => absurd ht hn⟩⟩
      show (D.IsOver i s ↔ D i s ≠ p) ↔ ¬ (D.IsOver j t ↔ D j t ≠ p)
      rw [e1, e2, hx]
    · have ht : D j t ≠ p := fun h' => hs (h.trans h')
      have e1 : (D.IsOver i s ↔ D i s ≠ p) ↔ D.IsOver i s :=
        ⟨fun h' => h'.2 hs, fun h' => ⟨fun _ => hs, fun _ => h'⟩⟩
      have e2 : (D.IsOver j t ↔ D j t ≠ p) ↔ D.IsOver j t :=
        ⟨fun h' => h'.2 ht, fun h' => ⟨fun _ => ht, fun _ => h'⟩⟩
      show (D.IsOver i s ↔ D i s ≠ p) ↔ ¬ (D.IsOver j t ↔ D j t ≠ p)
      rw [e1, e2, hx]

end PlaneDiagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Two crossings of a code placed on a plane diagram that sit at the same crossing of the
diagram are equal. -/
theorem IsMarking.eq_of_apply_eq (h : P.IsMarking o D comp par) {c c' : P.Crossing}
    (hcc : D (comp (c', 0)) (par (c', 0)) = D (comp (c, 0)) (par (c, 0))) : c' = c :=
  h.bijOn.injOn (Set.mem_univ c') (Set.mem_univ c) hcc

/-- **Crossing change of a marked plane diagram.**  Let the code `P` be placed on the plane
diagram `D` and let `c` be a crossing of `P`.  There is a plane diagram `D'` with the same curves
as `D`, in which the overcrossing at the crossing of `D` where `c` sits is the other branch and
the overcrossings at the other crossings are those of `D`; the same placing puts the code `P`
with the crossing `c` changed, directed as before, on `D'`. -/
theorem IsMarking.exists_crossingChange (h : P.IsMarking o D comp par) (c : P.Crossing) :
    ∃ D' : PlaneDiagram k, (∀ i t, D' i t = D i t) ∧
      (∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D (comp (c, 0)) (par (c, 0)))) ∧
      (P.crossingChange c).IsMarking (o.crossingChange c) D' comp par := by
  obtain ⟨D', hfun, hov⟩ :=
    D.exists_isOver_switch (D.mem_crossings (h.apply_eq c) (h.not_sameParam c))
  obtain ⟨f, a1, a2, a3, a4, a5, ov, a6, a7, a8⟩ := D'
  change f = D.toFun at hfun
  subst hfun
  refine ⟨⟨D.toFun, a1, a2, a3, a4, a5, ov, a6, a7, a8⟩, fun _ _ => rfl, hov, h.1, h.2.1,
    fun (c' : P.Crossing) => ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hodd := h.oddOver_iff c'
  have h1 : ov (comp (c', 1)) (par (c', 1)) ↔ (D.IsOver (comp (c', 1)) (par (c', 1)) ↔
      D (comp (c', 1)) (par (c', 1)) ≠ D (comp (c, 0)) (par (c, 0))) :=
    hov (comp (c', 1)) (par (c', 1))
  rw [← h.apply_eq c'] at h1
  show (P.crossingChange c).oddOver c' = true ↔ ov (comp (c', 1)) (par (c', 1))
  rw [oddOver_crossingChange, h1, ← hodd]
  by_cases hc : c' = c
  · subst hc
    rw [if_pos rfl]
    cases P.oddOver c' <;> simp
  · have hne : D (comp (c', 0)) (par (c', 0)) ≠ D (comp (c, 0)) (par (c, 0)) :=
      fun h' => hc (h.eq_of_apply_eq h')
    rw [if_neg hc]
    exact ⟨fun h' => ⟨fun _ => hne, fun _ => h'⟩, fun h' => h'.2 hne⟩

/-- After a crossing change at `c`, the overcrossings at the crossings of the code are those of
the diagram before the change, except at `c`, where the other branch is chosen. -/
theorem IsMarking.isOver_crossingChange_iff (h : P.IsMarking o D comp par) {c : P.Crossing}
    {D' : PlaneDiagram k}
    (h' : (P.crossingChange c).IsMarking (o.crossingChange c) D' comp par) (c' : P.Crossing) :
    D'.IsOver (comp (c', 1)) (par (c', 1)) ↔ (D.IsOver (comp (c', 1)) (par (c', 1)) ↔ c' ≠ c) := by
  have h1 : (P.crossingChange c).oddOver c' = true ↔ D'.IsOver (comp (c', 1)) (par (c', 1)) :=
    h'.oddOver_iff c'
  rw [← h1, ← h.oddOver_iff c', oddOver_crossingChange]
  by_cases hc : c' = c
  · rw [if_pos hc]
    cases P.oddOver c' <;> simp [hc]
  · rw [if_neg hc]
    exact ⟨fun h2 => ⟨fun _ => hc, fun _ => h2⟩, fun h2 => h2.2 hc⟩

/-- **The overcrossings at the crossings of a code determine the plane diagram.**  Let the code
`P` be placed on the plane diagram `D`.  A plane diagram with the same curves as `D` and the same
choice of overcrossing at the place of every crossing of `P` is equal to `D`. -/
theorem IsMarking.eq_of_isOver_iff {D₀ : PlaneDiagram k} (h : P.IsMarking o D comp par)
    (hc : ∀ i t, D₀ i t = D i t)
    (ho : ∀ c : P.Crossing, D₀.IsOver (comp (c, 1)) (par (c, 1)) ↔
      D.IsOver (comp (c, 1)) (par (c, 1))) : D₀ = D := by
  refine PlaneDiagram.ext hc fun i t => ?_
  by_cases hx : ∃ j u, D i t = D j u ∧ ¬ SameParam i j t u
  · obtain ⟨j, u, hiu, hne⟩ := hx
    obtain ⟨c, -, hcp⟩ := h.bijOn.surjOn (D.mem_crossings hiu hne)
    change D (comp (c, 0)) (par (c, 0)) = D i t at hcp
    have heq := h.apply_eq c
    have hns := h.not_sameParam c
    have heq₀ : D₀ (comp (c, 0)) (par (c, 0)) = D₀ (comp (c, 1)) (par (c, 1)) := by
      rw [hc, hc, heq]
    rcases D.sameParam_or_sameParam heq hcp.symm hns with h0 | h1
    · rw [D₀.over_iff_of_sameParam h0, D.over_iff_of_sameParam h0, D₀.isOver_xor heq₀ hns,
        D.isOver_xor heq hns, ho c]
    · rw [D₀.over_iff_of_sameParam h1, D.over_iff_of_sameParam h1, ho c]
  · refine iff_of_false (fun h₀ => hx ?_) fun h₀ => hx (D.isOver_crossing h₀)
    obtain ⟨j, u, h1, h2⟩ := D₀.isOver_crossing h₀
    exact ⟨j, u, by rw [← hc, ← hc, h1], h2⟩

end PD

end Diagram

/-
A smoothing frame at a crossing of a marked plane diagram: the darts of the code and the arcs.
-/
import Canon.Lemmas.Diagram.SmoothingCurves
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Diagram.ResolveOriented

/-!
# Smoothing frames and markings

Let `(comp, par)` place the darts of a code `P` on a plane diagram `D`, and let `F` be a smoothing
frame of `D` at the crossing of `D` marked by the crossing `c` of `P`.  This file relates the darts
of `P` to the cuts, the corners and the arcs of the frame.

## Main definitions and results

* `Diagram.PlaneDiagram.SmoothingFrame.IsAt`: the frame smooths the crossing of `D` marked by `c`.
* `Diagram.PlaneDiagram.SmoothingFrame.endDart`: the dart at `c` on a given strand at which the
  curve arrives, or leaves.
* `Diagram.PlaneDiagram.SmoothingFrame.IsAt.run`: the arc of the code that starts at a dart on
  an arc of the frame ends before the next cut, or at the next cut.
-/

open scoped ContDiff

namespace Diagram

namespace PlaneDiagram

namespace SmoothingFrame

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {Q : Type} {F : D.SmoothingFrame Q} {c : P.Crossing}

/-- The frame `F` smooths the crossing of `D` marked by the crossing `c` of the code: the cut
`false` is the parameter point of the dart `(c, 0)` and the cut `true` that of the dart
`(c, 1)`. -/
def IsAt (F : D.SmoothingFrame Q) (comp : P.Dart → Fin k) (par : P.Dart → ℝ)
    (c : P.Crossing) : Prop :=
  SameParam (comp (c, 0)) (F.cut false).1 (par (c, 0)) (F.cut false).2 ∧
    SameParam (comp (c, 1)) (F.cut true).1 (par (c, 1)) (F.cut true).2

/-- The dart at the crossing `c` on the strand `a` (`false` for the strand of the darts `0` and
`2`, `true` for the strand of the darts `1` and `3`) at which the curve leaves the crossing if
`io` is true, and arrives if `io` is false. -/
def endDart (o : P.Orientation) (c : P.Crossing) (a io : Bool) : P.Dart :=
  if o.out (c, bif a then 1 else 0) = io then (c, bif a then 1 else 0)
  else (c, bif a then 3 else 2)

/-- The dart `endDart o c a io` is a dart at the crossing `c`. -/
theorem endDart_fst (o : P.Orientation) (c : P.Crossing) (a io : Bool) :
    (endDart o c a io).1 = c := by
  unfold endDart
  split <;> rfl

/-- The curve leaves the crossing along `endDart o c a io` exactly when `io` is true. -/
theorem out_endDart (o : P.Orientation) (c : P.Crossing) (a io : Bool) :
    o.out (endDart o c a io) = io := by
  unfold endDart
  split
  · assumption
  · rename_i hne
    have h2 : ∀ i : ZMod 4, o.out (c, i + 2) = !o.out (c, i) := fun i => o.out_opp (c, i)
    cases a
    · have := h2 0
      rw [zero_add] at this
      show o.out (c, 2) = io
      rw [this]
      revert hne
      show ¬ o.out (c, 0) = io → _
      cases o.out (c, 0) <;> cases io <;> simp
    · have := h2 1
      have e : (1 : ZMod 4) + 2 = 3 := by decide
      rw [e] at this
      show o.out (c, 3) = io
      rw [this]
      revert hne
      show ¬ o.out (c, 1) = io → _
      cases o.out (c, 1) <;> cases io <;> simp

/-- The dart `endDart o c a io`, with its position at the crossing written out. -/
theorem endDart_eq (o : P.Orientation) (c : P.Crossing) (a io : Bool) :
    endDart o c a io = (c, if o.out (c, bif a then 1 else 0) = io then (bif a then 1 else 0)
      else (bif a then 3 else 2)) := by
  unfold endDart
  split <;> rfl

/-- The dart `endDart o c a io` lies on the strand `a`. -/
theorem strand_endDart (o : P.Orientation) (c : P.Crossing) (a io : Bool) :
    decide ((endDart o c a io).2 = 1 ∨ (endDart o c a io).2 = 3) = a := by
  have key : ∀ (f : ZMod 4 → Bool) (a io : Bool),
      decide ((if f (bif a then 1 else 0) = io then (bif a then (1 : ZMod 4) else 0)
        else (bif a then 3 else 2)) = 1 ∨
        (if f (bif a then 1 else 0) = io then (bif a then (1 : ZMod 4) else 0)
        else (bif a then 3 else 2)) = 3) = a := by decide
  rw [endDart_eq]
  exact key (fun i => o.out (c, i)) a io

/-- A dart at `c` is determined by its strand and its direction. -/
theorem eq_endDart (o : P.Orientation) {c : P.Crossing} {d : P.Dart} (hd : d.1 = c) :
    d = endDart o c (decide (d.2 = 1 ∨ d.2 = 3)) (o.out d) := by
  obtain ⟨c', i⟩ := d
  obtain rfl : c' = c := hd
  have key : ∀ (f : ZMod 4 → Bool), (∀ i, f (i + 2) = !f i) → ∀ i : ZMod 4,
      i = if f (bif decide (i = 1 ∨ i = 3) then 1 else 0) = f i then
        (bif decide (i = 1 ∨ i = 3) then (1 : ZMod 4) else 0)
        else (bif decide (i = 1 ∨ i = 3) then 3 else 2) := by decide
  rw [endDart_eq]
  exact Prod.ext rfl (key (fun i => o.out (c', i)) (fun i => o.out_opp (c', i)) i)

/-- The oriented smoothing joins the dart at which the curve arrives on a strand to the dart at
which it leaves on the other strand. -/
theorem smooth_endDart (o : P.Orientation) (c : P.Crossing) (a : Bool) :
    P.smooth (fun _ => P.orientedState o c) (endDart o c a false) = endDart o c (!a) true := by
  set d := endDart o c a false with hd
  have h1 : (P.smooth (fun _ => P.orientedState o c) d).1 = c := by
    rw [PD.smooth_fst, hd, endDart_fst]
  have h2 : o.out (P.smooth (fun _ => P.orientedState o c) d) = true := by
    have e : d = (c, d.2) := Prod.ext (endDart_fst o c a false) rfl
    rw [e, P.out_smooth_orientedState c o d.2, ← e, hd, out_endDart]
    rfl
  have h3 : decide ((P.smooth (fun _ => P.orientedState o c) d).2 = 1 ∨
      (P.smooth (fun _ => P.orientedState o c) d).2 = 3) = !a := by
    have key : ∀ i : ZMod 4, decide (i + 1 = 1 ∨ i + 1 = 3) = !decide (i = 1 ∨ i = 3) := by decide
    have key' : ∀ i : ZMod 4, decide (i - 1 = 1 ∨ i - 1 = 3) = !decide (i = 1 ∨ i = 3) := by
      decide
    have hs := strand_endDart o c a false
    rw [← hd] at hs
    unfold PD.smooth
    split
    · show decide (d.2 + 1 = 1 ∨ d.2 + 1 = 3) = !a
      rw [key, hs]
    · show decide (d.2 - 1 = 1 ∨ d.2 - 1 = 3) = !a
      rw [key', hs]
  have := eq_endDart o h1
  rw [h2, h3] at this
  exact this

/-- The crossing of the frame is the crossing of `D` marked by `c`. -/
theorem IsAt.apply_cut (hF : F.IsAt comp par c) (a : Bool) :
    D (F.cut a).1 (F.cut a).2 = D (comp (c, 0)) (par (c, 0)) := by
  have h0 := D.apply_eq_of_sameParam hF.1
  cases a
  · exact h0.symm
  · rw [← F.cut_eq]
    exact h0.symm

/-- The darts at `c` sit at the cuts: the darts `0`, `2` at the cut `false` and the darts `1`,
`3` at the cut `true`. -/
theorem IsAt.sameParam_dart (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par)
    (i : ZMod 4) :
    SameParam (comp (c, i)) (F.cut (decide (i = 1 ∨ i = 3))).1 (par (c, i))
      (F.cut (decide (i = 1 ∨ i = 3))).2 := by
  rcases h.dart_cases c i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e : decide (i = 1 ∨ i = 3) = false := by
      rcases h3 with rfl | rfl <;> decide
    rw [e, h1, h2]
    exact hF.1
  · have e : decide (i = 1 ∨ i = 3) = true := by
      rcases h3 with rfl | rfl <;> decide
    rw [e, h1, h2]
    exact hF.2

/-- The dart at `c` on the strand `a` sits at the cut `a`. -/
theorem IsAt.sameParam_endDart (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par)
    (a io : Bool) :
    SameParam (comp (endDart o c a io)) (F.cut a).1 (par (endDart o c a io)) (F.cut a).2 := by
  have h1 := hF.sameParam_dart h (endDart o c a io).2
  rw [strand_endDart] at h1
  have e : endDart o c a io = (c, (endDart o c a io).2) := Prod.ext (endDart_fst o c a io) rfl
  rw [e]
  exact h1

/-- A dart that sits at the cut `a` is a dart at `c` on the strand `a`. -/
theorem IsAt.eq_endDart_of_sameParam (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par)
    {d : P.Dart} {a : Bool} (hd : SameParam (comp d) (F.cut a).1 (par d) (F.cut a).2) :
    d = endDart o c a (o.out d) := by
  have h1 : D (comp (d.1, 0)) (par (d.1, 0)) = D (comp (c, 0)) (par (c, 0)) := by
    rw [← h.apply_dart_eq d, D.apply_eq_of_sameParam hd]
    exact hF.apply_cut a
  have hc : d.1 = c := h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h1
  have h2 := hF.sameParam_dart h d.2
  have e : d = (c, d.2) := Prod.ext hc rfl
  rw [← e] at h2
  have h3 := (F.sameParam_cut_iff _ _).1 (h2.symm.trans hd)
  have h4 := eq_endDart o hc
  rw [h3] at h4
  exact h4

/-- The darts away from `c` sit outside the corners. -/
theorem IsAt.offZone (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par) {d : P.Dart}
    (hd : d.1 ≠ c) : F.OffZone (comp d, par d) := by
  have hne := PD.marking_not_sameParam (D := D) h.1 h.2.1 d.1 d.2
  have he : D (comp d) (par d) = D (comp (d.1, d.2 + 1)) (par (d.1, d.2 + 1)) := by
    rw [h.apply_dart_eq d, h.apply_dart_eq (d.1, d.2 + 1)]
  refine F.offZone_of_double he hne fun a ha => hd ?_
  have := hF.eq_endDart_of_sameParam h ha
  rw [this, endDart_fst]

/-- The smoothed crossing is a crossing of `D`. -/
theorem cut_mem_crossings (F : D.SmoothingFrame Q) (a : Bool) :
    D (F.cut a).1 (F.cut a).2 ∈ D.crossings := by
  have h := D.mem_crossings F.cut_eq F.cut_ne
  cases a
  · exact h
  · rw [← F.cut_eq]
    exact h

/-- **The arc of the code from a dart on an arc of the frame.**  Let the dart `d`, at which the
curve leaves its crossing, sit on the arc that leaves the junction `a`, at the parameter `t₀`
after the cut `cut (!a)` (`t₀ = 0` is allowed).  Then the curve runs from `d` to the dart
`P.edge d` without meeting a crossing, and either `P.edge d` is a dart away from `c` that sits
on the same arc outside the corners, or the run ends at the end of the arc and `P.edge d` is the
dart at `c` at which the curve arrives on the strand `nx a`. -/
theorem IsAt.run (hF : F.IsAt comp par c) (h : P.IsMarking o D comp par) {d : P.Dart}
    (ho : o.out d = true) {a : Bool} {t₀ : ℝ} (h0 : 0 ≤ t₀) (h1 : t₀ < F.len a)
    (hX : SameParam (comp d) (F.cut (!a)).1 (par d) ((F.cut (!a)).2 + t₀)) :
    ∃ δ > 0, (∀ s ∈ Set.Ioo 0 δ, D (F.cut (!a)).1 ((F.cut (!a)).2 + (t₀ + s)) ∉ D.crossings) ∧
      SameParam (comp (P.edge d)) (F.cut (!a)).1 (par (P.edge d)) ((F.cut (!a)).2 + (t₀ + δ)) ∧
      (((P.edge d).1 ≠ c ∧ F.ε ≤ t₀ + δ ∧ t₀ + δ ≤ F.len a - F.ε) ∨
        (t₀ + δ = F.len a ∧ P.edge d = endDart o c (F.nx a) false)) := by
  have hε := F.eps_pos
  obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d ho
  have hshift : ∀ s : ℝ, SameParam (comp d) (F.cut (!a)).1 (par d + s)
      ((F.cut (!a)).2 + (t₀ + s)) := by
    intro s
    have := sameParam_add_right hX s
    rwa [add_assoc] at this
  have hpos : SameParam (comp (P.edge d)) (F.cut (!a)).1 (par (P.edge d))
      ((F.cut (!a)).2 + (t₀ + δ)) := hs.trans (hshift δ)
  have hfree' : ∀ s ∈ Set.Ioo 0 δ,
      D (F.cut (!a)).1 ((F.cut (!a)).2 + (t₀ + s)) ∉ D.crossings := by
    intro s hs'
    rw [← D.apply_eq_of_sameParam (hshift s)]
    exact hfree s hs'
  have hend : SameParam (F.cut (!a)).1 (F.cut (F.nx a)).1 ((F.cut (!a)).2 + F.len a)
      (F.cut (F.nx a)).2 := F.arc_end a
  have hle : t₀ + δ ≤ F.len a := by
    by_contra hlt
    refine hfree' (F.len a - t₀) ⟨by linarith, by linarith⟩ ?_
    have e : t₀ + (F.len a - t₀) = F.len a := by ring
    rw [e, D.apply_eq_of_sameParam hend]
    exact F.cut_mem_crossings _
  have hout : o.out (P.edge d) = false := by rw [o.out_edge, ho]; rfl
  refine ⟨δ, hδ, hfree', hpos, ?_⟩
  rcases eq_or_lt_of_le hle with heq | hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [heq] at hpos
    have := hF.eq_endDart_of_sameParam h (hpos.trans hend)
    rwa [hout] at this
  · have hne : (P.edge d).1 ≠ c := by
      intro hc
      have h2 := hF.sameParam_dart h (P.edge d).2
      have e : P.edge d = (c, (P.edge d).2) := Prod.ext hc rfl
      rw [← e] at h2
      exact F.arc_ne_cut a _ (t₀ + δ) (by linarith) hlt (hpos.symm.trans h2)
    have hoff := hF.offZone h hne
    refine Or.inl ⟨hne, ?_, ?_⟩
    · by_contra hlt'
      exact hoff (!a) (t₀ + δ) (by rw [abs_lt]; constructor <;> linarith) hpos
    · by_contra hlt'
      exact hoff (F.nx a) (t₀ + δ - F.len a) (by rw [abs_lt]; constructor <;> linarith)
        (hpos.trans (F.sameParam_arc a _))

/-- The interior of a corner contains no crossing of `D`. -/
theorem win_notMem_crossings (F : D.SmoothingFrame Q) (a : Bool) {t : ℝ} (ht : |t| < F.ε) :
    F.win a t ∉ D.crossings := by
  rintro ⟨i, j, s, t', h1, -, -⟩
  exact F.win_ne a ht i s h1.symm

/-- **A run inside the window of a junction.**  Let `t₁ < t₂` be parameters of the window of the
junction `a`.  If the arc of `D` that arrives at the junction has no crossing at the parameters
between `t₁` and `t₂` before the corner, and the arc that leaves it has none at the parameters
between `t₁` and `t₂` after the corner, then the new curve has no crossing of `D` strictly
between its points at the parameters `t₁` and `t₂` of the window. -/
theorem window_free (F : D.SmoothingFrame Q) (a : Bool) {t₁ t₂ : ℝ}
    (hw1 : -(F.len (F.nx a) - F.ε) ≤ t₁) (hw2 : t₂ ≤ F.len a - F.ε)
    (hin : ∀ t, t₁ < t → t < t₂ → t ≤ -F.ε → D (F.cut a).1 ((F.cut a).2 + t) ∉ D.crossings)
    (hout : ∀ t, t₁ < t → t < t₂ → F.ε ≤ t →
      D (F.cut (!a)).1 ((F.cut (!a)).2 + t) ∉ D.crossings)
    (m : ℤ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < F.speed a * (t₂ - t₁)) :
    F.newCurve (Sum.inr (F.comp a)) (F.dev a t₁ + m * (2 * Real.pi) + s) ∉ D.crossings := by
  have hsp := F.speed_pos a
  set t := t₁ + s / F.speed a with ht
  have h1 : t₁ < t := by
    rw [ht]
    have := div_pos hs0 hsp
    linarith
  have h2 : t < t₂ := by
    rw [ht]
    have : s / F.speed a < t₂ - t₁ := by
      rw [div_lt_iff₀ hsp]
      linarith
    linarith
  have e : F.dev a t₁ + m * (2 * Real.pi) + s = F.dev a t + m * (2 * Real.pi) := by
    rw [ht, dev, dev]
    field_simp
    ring
  rw [e]
  show F.curve (F.comp a) _ ∉ _
  rw [F.curve_dev a (by linarith) (by linarith) m]
  rcases le_or_gt t (-F.ε) with h3 | h3
  · rw [F.win_of_le a h3]
    exact hin t h1 h2 h3
  · rcases le_or_gt F.ε t with h4 | h4
    · rw [F.win_of_ge a h4]
      exact hout t h1 h2 h4
    · exact F.win_notMem_crossings a (abs_lt.2 ⟨h3, h4⟩)

end SmoothingFrame

end PlaneDiagram

end Diagram

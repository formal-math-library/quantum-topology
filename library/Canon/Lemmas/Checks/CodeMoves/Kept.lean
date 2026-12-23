/-
The frame of a course whose nodes are some of the crossings.
-/
import Canon.Lemmas.Checks.CodeMoves.Stations
import Canon.Lemmas.Diagram.PresentsTriangle

/-!
# Frames of some crossings of a code

A course of an oriented code and a set of crossings give a frame: its arcs run from each dart at
which a strand leaves a crossing of the set to the next such crossing.

## Main definitions and results

* `Checks.CodeMoves.keptFrame`: the frame, with the arcs `keptArc`.
* `Checks.CodeMoves.inArc_keptFrame`, `samePoint_keptFrame`: the points inside an arc, and its end.
* `Checks.CodeMoves.sameNode_keptFrame`: the darts of one crossing are at one node.
-/

open Set Diagram Diagram.Layout Diagram.PD

noncomputable section

namespace Checks.CodeMoves

variable {k : ℕ} {Z : PD} {o : Z.Orientation} {comp : Z.Dart → Fin k} {par : Z.Dart → ℝ}

/-- The dart at which the strand of a dart leaves the crossing. -/
def lead (o : Z.Orientation) (d : Z.Dart) : Z.Dart := if o.out d then d else Z.opp d

/-- The leaving dart is one of the two darts of the strand. -/
theorem lead_eq_or (o : Z.Orientation) (d : Z.Dart) : lead o d = d ∨ lead o d = Z.opp d := by
  unfold lead
  split_ifs <;> simp

/-- The strand leaves at its leaving dart. -/
theorem out_lead (o : Z.Orientation) (d : Z.Dart) : o.out (lead o d) = true := by
  unfold lead
  split_ifs with h
  · exact h
  · rw [o.out_opp]
    simpa using h

/-- The leaving dart is at the same crossing. -/
theorem lead_fst (o : Z.Orientation) (d : Z.Dart) : (lead o d).1 = d.1 := by
  rcases lead_eq_or o d with h | h <;> rw [h]
  rfl

/-- The leaving dart carries the label of its strand. -/
theorem isOver_lead (o : Z.Orientation) (d : Z.Dart) : Z.isOver (lead o d) = Z.isOver d := by
  rcases lead_eq_or o d with h | h <;> rw [h]
  exact isOver_opp' Z d

/-- The over dart is over, the under dart is not. -/
theorem isOver_overDart (Z : PD) (c : Z.Crossing) :
    Z.isOver (Z.overDart c) = true ∧ Z.isOver (Z.underDart c) = false := by
  unfold overDart underDart
  rw [Z.isOver_eq, Z.isOver_eq]
  cases Z.oddOver c <;> simp <;> decide

/-- **The frame of the crossings in `K`**: an arc runs from every dart at which a strand leaves a
crossing of `K` to the next crossing of `K`. -/
def keptFrame (h : IsCourse o comp par) (K : Set Z.Crossing) : Frame k :=
  stationFrame (S := {d : Z.Dart // d.1 ∈ K ∧ o.out d = true}) (C := K)
    (fun s => (comp s.1, par s.1))
    (fun s t hst => Subtype.ext (h.inj _ _ hst (s.2.2.trans t.2.2.symm)))
    (fun c => ⟨lead o (Z.overDart c), by rw [lead_fst]; exact c.2, out_lead o _⟩)
    (fun c => ⟨lead o (Z.underDart c), by rw [lead_fst]; exact c.2, out_lead o _⟩)
    (fun c c' e => Subtype.ext <| (lead_fst o (Z.overDart c)).symm.trans <|
      (congrArg (fun s => s.1.1) e).trans (lead_fst o (Z.overDart c')))
    (fun c c' e => Subtype.ext <| (lead_fst o (Z.underDart c)).symm.trans <|
      (congrArg (fun s => s.1.1) e).trans (lead_fst o (Z.underDart c')))
    (fun c c' e => by
      have := congrArg (fun s => Z.isOver s.1) e
      simp only [isOver_lead, (isOver_overDart Z _).1, (isOver_overDart Z _).2] at this
      exact absurd this (by simp))
    fun c => (o.out (c.1, 0) == o.out (c.1, 1)) != Z.oddOver c.1

variable (h : IsCourse o comp par) {K : Set Z.Crossing}

/-- The arc from a dart at which a strand leaves a crossing of `K`. -/
def keptArc {d : Z.Dart} (hd : d.1 ∈ K ∧ o.out d = true) : (keptFrame h K).Arc :=
  Sum.inl ⟨d, hd⟩

/-- An arc determines its first dart. -/
theorem keptArc_inj {d e : Z.Dart} {hd : d.1 ∈ K ∧ o.out d = true}
    {he : e.1 ∈ K ∧ o.out e = true} (hde : keptArc h hd = keptArc h he) : d = e :=
  congrArg Subtype.val (Sum.inl.inj hde)

/-- The branches of a crossing are at the places of its darts. -/
theorem over_keptFrame (c : K) :
    (keptFrame h K).over c = (comp (Z.overDart c), par (Z.overDart c)) ∧
      (keptFrame h K).under c = (comp (Z.underDart c), par (Z.underDart c)) := by
  refine ⟨?_, ?_⟩
  · have := h.place_eq (lead_eq_or o (Z.overDart c))
    exact Prod.ext this.1 this.2
  · have := h.place_eq (lead_eq_or o (Z.underDart c))
    exact Prod.ext this.1 this.2

/-- A point that follows the place of a leaving dart, with no crossing of `K` between, is inside
its arc. -/
theorem inArc_keptFrame {d : Z.Dart} (hd : d.1 ∈ K ∧ o.out d = true) {i : Fin k} {a t : ℝ}
    (ha : SameParam (comp d) i (par d) a) (hat : a < t)
    (hfree : ∀ u ∈ Ioc a t, ∀ e : Z.Dart, e.1 ∈ K → ¬ SameParam (comp e) i (par e) u) :
    (keptFrame h K).InArc (keptArc h hd) (i, t) := by
  unfold keptFrame keptArc
  exact inArc_stationFrame ha hat fun u hu s' => hfree u hu s'.1 s'.2.1

/-- The arc from a leaving dart ends at the next crossing of `K`. -/
theorem samePoint_keptFrame {d d' : Z.Dart} (hd : d.1 ∈ K ∧ o.out d = true) (hd' : d'.1 ∈ K)
    {i : Fin k} {a b : ℝ} (ha : SameParam (comp d) i (par d) a) (hab : a < b)
    (hb : SameParam (comp d') i (par d') b)
    (hfree : ∀ u ∈ Ioo a b, ∀ e : Z.Dart, e.1 ∈ K → ¬ SameParam (comp e) i (par e) u) :
    SamePoint (comp d', par d') ((keptFrame h K).endPoint (keptArc h hd) true) := by
  have hp := h.place_eq (lead_eq_or o d')
  rw [← hp.1, ← hp.2] at hb ⊢
  unfold keptFrame keptArc
  exact samePoint_endPoint_stationFrame
    (pt := fun s : {d : Z.Dart // d.1 ∈ K ∧ o.out d = true} => (comp s.1, par s.1))
    (s' := ⟨lead o d', by rw [lead_fst]; exact hd', out_lead o d'⟩) ha hab hb
    fun u hu s' => hfree u hu s'.1 s'.2.1

/-- The places of two darts of one crossing of `K` are one node. -/
theorem sameNode_keptFrame {d e : Z.Dart} (hd : d.1 ∈ K) (he : d.1 = e.1) :
    (keptFrame h K).SameNode (comp d, par d) (comp e, par e) := by
  have hp : ∀ {a b : Z.Dart}, (a = b ∨ a = Z.opp b) →
      SamePoint (comp b, par b) (comp a, par a) := fun hab =>
    ⟨(h.place_eq hab).1.symm, 0, by simp [(h.place_eq hab).2]⟩
  obtain ⟨h1, h2⟩ := over_keptFrame h ⟨d.1, hd⟩
  rcases Z.eq_overDart_or_underDart d with ⟨hd', -⟩ | ⟨hd', -⟩ <;>
    rcases Z.eq_overDart_or_underDart e with ⟨he', -⟩ | ⟨he', -⟩ <;> rw [← he] at he'
  · exact Or.inl ((hp hd').trans (hp he').symm)
  · exact Or.inr ⟨⟨d.1, hd⟩, Or.inl ⟨by rw [h1]; exact hp hd', by rw [h2]; exact hp he'⟩⟩
  · exact Or.inr ⟨⟨d.1, hd⟩, Or.inr ⟨by rw [h2]; exact hp hd', by rw [h1]; exact hp he'⟩⟩
  · exact Or.inl ((hp hd').trans (hp he').symm)

end Checks.CodeMoves

/-
The laws of the colour of a coloured comparison.
-/
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn

/-!
# The laws of the colour of a coloured comparison

A colour by which a comparison is coloured is one along the edges and along the arcs of the
oriented resolution and differs on the two strands at each crossing: the former is read at the
oriented state, whose circles have no marks, the latter at a mark of the state that disorients
just that crossing.

## Main results

* `Export.FormalComparison.IsColouredBy.edge_eq`, `smooth_eq`, `opp_ne`.
-/

open BarNatan ClarkMorrisonWalker Sum

namespace Export.FormalComparison.IsColouredBy

variable {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}
  {κ : FormalComparison R ω X} {k : CodePoint X.toCode → Bool}

/-- On a circle of the oriented resolution the colour is one. -/
theorem eq_of_dartCircle_eq (hκ : κ.IsColouredBy k) {d e : X.toCode.1.Dart}
    (h : X.toCode.1.dartCircle (X.toCode.1.orientedState X.toCode.2) d =
      X.toCode.1.dartCircle (X.toCode.1.orientedState X.toCode.2) e) :
    k (inl d) = k (inl e) := by
  obtain ⟨colour, hc, -⟩ := hκ (X.toCode.1.orientedState X.toCode.2)
  obtain ⟨a, ha⟩ := Diagram.PD.exists_liesOn (D := X.toCode.1) (o := X.toCode.2)
    (s := X.toCode.1.orientedState X.toCode.2) (inl e)
  rcases a with C | x
  · exact (hc (inl C) (inl d) (h.trans ha)).symm.trans (hc (inl C) (inl e) ha)
  · exact absurd rfl x.1.2

/-- The two ends of an edge have one colour. -/
theorem edge_eq (hκ : κ.IsColouredBy k) (d : X.toCode.1.Dart) :
    k (inl (X.toCode.1.edge d)) = k (inl d) :=
  hκ.eq_of_dartCircle_eq (X.toCode.1.dartCircle_edge _ d)

/-- An arc of the oriented resolution has one colour. -/
theorem smooth_eq (hκ : κ.IsColouredBy k) (d : X.toCode.1.Dart) :
    k (inl (X.toCode.1.smooth (X.toCode.1.orientedState X.toCode.2) d)) = k (inl d) :=
  hκ.eq_of_dartCircle_eq (X.toCode.1.dartCircle_smooth _ d)

/-- The two strands at a crossing differ. -/
theorem opp_ne (hκ : κ.IsColouredBy k) (d : X.toCode.1.Dart) :
    k (inl (X.toCode.1.opp d)) ≠ k (inl d) := by
  classical
  let P := X.toCode.1
  let o := X.toCode.2
  let s₀ := P.orientedState o
  let e : P.Dart := P.smooth s₀ (P.opp d)
  have he : e.1 = d.1 := P.smooth_fst s₀ _
  have hne : e.2 ≠ d.2 := by
    have key : ∀ i : ZMod 4, i + 2 + 1 ≠ i ∧ i + 2 - 1 ≠ i := by decide
    show (P.smooth s₀ (P.opp d)).2 ≠ d.2
    unfold Diagram.PD.smooth
    split_ifs
    exacts [(key d.2).1, (key d.2).2]
  have hout : o.out e = o.out d := by
    have hnd : ¬ P.IsDisorientedAt o s₀ (P.opp d).1 := fun h => h rfl
    have h := P.out_markStop o s₀ hnd
    rw [Diagram.PD.markStop, if_neg hnd, o.out_opp, Bool.not_not] at h
    exact h
  have hrot : o.out (P.rot e) = !o.out (P.rot d) := by
    obtain ⟨c, i⟩ := d
    generalize e = e' at he hne hout
    obtain ⟨c', j⟩ := e'
    obtain rfl : c' = c := he
    refine Bool.eq_not_iff.2 fun h => hne ?_
    exact (P.dirs_bijective o c').1 (Prod.ext hout h)
  let s : X.State := Function.update s₀ d.1 (!s₀ d.1)
  have hd : P.IsDisorientedAt o s d.1 := by
    show s d.1 ≠ s₀ d.1
    have hv : s d.1 = !s₀ d.1 := Function.update_self d.1 _ s₀
    rw [hv]
    exact Bool.not_ne_self _
  have hmark : P.markSide o s ⟨e, by rw [he]; exact hd⟩ =
      ((P.markSide o s ⟨d, hd⟩).1, !(P.markSide o s ⟨d, hd⟩).2) :=
    Prod.ext (Prod.ext (Subtype.ext he) (congrArg (!·) hout)) hrot
  obtain ⟨colour, hc, ⟨u, Y, -, -, -, ⟨col, -, -, hT⟩, -, -⟩, -⟩ := hκ s
  have hread : ∀ (f : P.Dart) (hf : P.IsDisorientedAt o s f.1),
      colour (inr (P.markEquiv o s (P.markSide o s ⟨f, hf⟩).1,
        (P.markSide o s ⟨f, hf⟩).2)) = k (inl f) := fun f hf => by
    refine hc _ _ ?_
    show (inl f : CodePoint X.toCode) = _
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun z => inl z.1) (P.markDart_markSide o s ⟨f, hf⟩).symm
  have key : ∀ m, colour (inr (m, false)) = !colour (inr (m, true)) := fun m => by
    rw [← hT m false, ← hT m true]
    exact col.2 (Y.seamOf (inr m))
  have hopp : k (inl e) = !k (inl d) := by
    rw [← hread e (by rw [he]; exact hd), ← hread d hd, hmark]
    cases (P.markSide o s ⟨d, hd⟩).2
    · rw [key]; exact (Bool.not_not _).symm
    · exact key _
  have hs : k (inl e) = k (inl (P.opp d)) := hκ.smooth_eq (P.opp d)
  show k (inl (P.opp d)) ≠ k (inl d)
  rw [← hs, hopp]
  cases k (inl d) <;> simp

end Export.FormalComparison.IsColouredBy

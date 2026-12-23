/-
Admissibility of the code without the first arc of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteCode
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FlatCorners
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror

/-!
# A resolved code is admissible

A periodic domain without negative values of the code without the first arc of a strip fills in
to a flat function.  Its jump along the second arc is the difference of its values on the two
halves of the first square; it is non-negative at the start, where the basepoint lies on one side,
and non-positive at the end.  So the halves agree and the function is a periodic domain of the
code, which vanishes.

## Main results

* `FloerAnalysis.Gadget.IsStrip.isAdmissibleCode_deleteEdge`: the code without the first arc.
* `FloerAnalysis.Gadget.IsStrip.isAdmissibleCode_deleteEdge_mirror`: the code without the second
  arc, read from the other side.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap endColour alternation)

variable {m m' g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {e : Fin m' → Fin m}

/-- A flat function without negative values and without end points is constant on regions. -/
theorem IsStrip.flat_periodic_faceNext (h : IsStrip hc o P L k N)
    (hd : IsDeletable hc (outsideArc hc o k) P) {D : Fin m × ZMod 4 → ℤ}
    (hD : IsFlat edge (outsideArc hc o k) P D) (heq : ∀ p, alternation D p = 0)
    (hpos : ∀ d, 0 ≤ D d) (d : Fin m × ZMod 4) : D (faceNext edge d) = D d := by
  have := h.lt_right
  have := h.lt_left
  have := h.one_le
  have hx : IsAt hc o L {pt hc o 0} 0 :=
    ⟨h.pos_pos, fun i hi => by rw [mem_singleton, h.pt_eq_iff hi h.pos_pos]⟩
  have heq' : ∀ p, alternation D p = (if p ∈ ({pt hc o 0} : Finset (Fin m)) then 1 else 0) -
      (if p ∈ ({pt hc o 0} : Finset (Fin m)) then 1 else 0) := fun p => by rw [heq, sub_self]
  have hstart := h.flat_jump_start hD heq' hx hx
  have hend := h.flat_jump hD heq' hx hx (show k + 1 ≤ k + N + 1 by omega)
    (show k + N + 1 ≤ L by omega)
  have h0 : D (corner hc o (k + N + 1) 1) = 0 := by
    rw [← (h.flat_next hD (show k < k + N by omega) (by omega)).1]
    exact hD.apply_of_mem hd ((h.faceNext_rung le_rfl).1 ▸ (hd.sat _).2 h.bottom)
  rw [jump, hD.apply_of_mem hd h.top] at hstart
  rw [jump, h0] at hend
  have hAB : D (corner hc o 0 3) = D (corner hc o (k + 1) 1) := by
    have := hpos (corner hc o 0 1)
    have := hpos (corner hc o (k + N + 1) 2)
    omega
  obtain ⟨⟨e0, -, -⟩, f0, -, -⟩ := h.flat_corners hD
  by_cases h1 : d = corner hc o 1 2
  · subst h1
    rw [faceNext_corner_two, f0, hAB]
  by_cases h2 : d = corner hc o k 0
  · subst h2
    rw [faceNext_corner_zero, e0, hAB]
  exact h.flat_faceNext hd hD h1 h2

/-- **An admissible code stays admissible without the first arc of a strip.** -/
theorem IsStrip.isAdmissibleCode_deleteEdge (h : IsStrip hc o P L k N)
    (hrange : Set.range e = outsideArc hc o k) (hd : IsDeletable hc (Set.range e) P)
    (he : Injective e) (hadm : IsAdmissibleCode edge P) :
    IsAdmissibleCode (deleteEdge e hd.meets (hc := hc)) (deleteBase hc e P) := by
  intro G hG hpos d
  have hk := hd.isKeptInvariant_liftFun he hG.1 hG.2.1
  have hl := hd.fill_liftFun_liftDart he hG.1 hG.2.1
  set D := fill hc (Set.range e) (liftFun e G) with hDdef
  have hflat : IsFlat edge (Set.range e) P D := hd.isFlat_fill hk
  have heq : ∀ p, alternation D p = 0 := by
    intro p
    by_cases hp : p ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hp
      have e1 := hG.2.2 q
      simp only [← hl, liftDart, notMem_empty, if_false, sub_zero] at e1
      exact e1
    · exact hflat.balanced hp
  have hD0 : ∀ u, 0 ≤ D u := by
    intro u
    rw [hDdef, fill]
    split_ifs <;>
    · obtain ⟨d', h'⟩ := exists_liftDart_eq (start_mem (hc := hc) hd.meets _)
      rw [← h', liftFun_apply he]
      exact hpos d'
  have hd' : IsDeletable hc (outsideArc hc o k) P := hrange ▸ hd
  have hflat' : IsFlat edge (outsideArc hc o k) P D := hrange ▸ hflat
  have hdom : IsDomain edge P D ∅ ∅ :=
    ⟨h.flat_periodic_faceNext hd' hflat' heq hD0, fun u hu => hflat.apply_of_mem hd hu,
      fun p => by simpa [alternation] using heq p⟩
  rw [← hl d]
  exact hadm D hdom hD0 _

/-- **An admissible code stays admissible without the second arc**, read from the other side. -/
theorem IsStrip.isAdmissibleCode_deleteEdge_mirror (h : IsStrip hc o P L k N)
    (hP : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    (hrange : Set.range e = outsideArc (isDartCode_mirror hc) (mirrorDart hc o k) (L - k))
    (hd : IsDeletable (isDartCode_mirror hc) (Set.range e) (mirrorBase P)) (he : Injective e)
    (hadm : IsAdmissibleCode edge P) :
    IsAdmissibleCode (deleteEdge e hd.meets (hc := isDartCode_mirror hc))
      (deleteBase (isDartCode_mirror hc) e (mirrorBase P)) :=
  (h.mirror hP).isAdmissibleCode_deleteEdge hrange hd he
    ((isAdmissibleCode_mirror hc.edge_edge).2 hadm)

end FloerAnalysis.Gadget

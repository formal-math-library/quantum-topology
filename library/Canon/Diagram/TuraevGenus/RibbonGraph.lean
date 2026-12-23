/-
The all-A ribbon graph of a link diagram.
-/
import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Circle

/-!
# The all-A ribbon graph of a link diagram

Smoothing every crossing of a link diagram in the `A` manner gives circles, the circles of the
all-`A` state, and a band at each crossing between the two arcs that replace it.  The discs
bounded by the circles and these bands form an orientable surface, the all-`A` ribbon graph.

To orient the circles compatibly, take a checkerboard colouring of the diagram and let every arc
run with its white region on the right.  The colouring passes to the regions of the smoothed
diagram, so the circles are oriented by this, and at every crossing the band lies on the same
side of both of its arcs.

## Main definitions

* `Diagram.PD.allARibbonGraph`: the all-`A` ribbon graph.
-/

namespace Diagram

namespace PD

variable {D : PD} {χ : D.Dart → Bool}

/-- The colour changes from each corner at a crossing to the next. -/
theorem IsCheckerboardColouring.apply_add_one (hχ : D.IsCheckerboardColouring χ)
    (c : D.Crossing) (i : ZMod 4) : χ (c, i + 1) = !χ (c, i) := by
  have h : χ (D.rot (D.edge (D.edge (c, i)))) = χ (D.edge (c, i)) := hχ.1 (D.edge (c, i))
  rw [D.edge_edge, hχ.2] at h
  exact h

/-- Opposite corners at a crossing have one colour. -/
theorem IsCheckerboardColouring.apply_opp (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    χ (D.opp d) = χ d := by
  obtain ⟨c, i⟩ := d
  have e : i + 2 = i + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
  show χ (c, i + 2) = χ (c, i)
  rw [e, hχ.apply_add_one, hχ.apply_add_one, Bool.not_not]

/-- The two darts joined by a smoothing arc have different colours. -/
theorem IsCheckerboardColouring.apply_smooth (hχ : D.IsCheckerboardColouring χ) (s : D.State)
    (d : D.Dart) : χ (D.smooth s d) = !χ d := by
  obtain ⟨c, i⟩ := d
  have h2 := hχ.apply_add_one c (i - 1)
  rw [sub_add_cancel] at h2
  unfold smooth
  split
  · exact hχ.apply_add_one c i
  · rw [h2, Bool.not_not]

/-- Passing along an arc and then along a smoothing arc keeps the colour. -/
theorem IsCheckerboardColouring.apply_smoothPerm_mul_edgePerm (hχ : D.IsCheckerboardColouring χ)
    (s : D.State) (d : D.Dart) : χ ((D.smoothPerm s * D.edgePerm) d) = χ d := by
  show χ (D.smooth s (D.edge d)) = χ d
  rw [hχ.apply_smooth, hχ.2, Bool.not_not]

/-- The all-`A` ribbon graph of a link diagram.  Its vertices are the circles of the state with
the `A`-smoothing at every crossing, and its edges correspond to the crossings, the edge of a
crossing joining the circles of the two arcs that replace it.  Each circle is directed so that
the regions coloured white by the checkerboard colouring `χ` are on the right of its arcs, and
the half-edges at a vertex are ordered as they are met along the circle.

In the code, a half-edge is a dart `d` with `χ d = false`, a dart along which a circle leaves a
crossing; each of the two smoothing arcs at a crossing has one of them, the two being opposite;
and the next half-edge on the circle is reached along the arc of `d` and then the smoothing arc.
Exchanging the two colours reverses every cyclic order.

See more: dfkls-jones-polynomial-graphs p.4
See more: dfkls-jones-polynomial-graphs p.6
Convention: the source directs a circle by the parity of its nesting; the code does not record the outer region, so the parity is given by a checkerboard colouring, white (`false`) on the right of every directed arc; a circle without crossings is a vertex without half-edges. -/
def allARibbonGraph (D : PD) (χ : Fin D.numCrossings × ZMod 4 → Bool)
    (hχ : D.IsCheckerboardColouring χ) :
    Combinatorics.RibbonGraph (D.Circle fun _ : Fin D.numCrossings => false)
      {d : Fin D.numCrossings × ZMod 4 // χ d = false} where
  vert h := D.dartCircle (fun _ => false) h.1
  flip h := ⟨D.opp h.1, (hχ.apply_opp h.1).trans h.2⟩
  flip_flip h := by
    obtain ⟨⟨c, i⟩, _⟩ := h
    refine Subtype.ext (Prod.ext rfl ?_)
    show i + 2 + 2 = i
    rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  flip_ne h e := by
    obtain ⟨⟨c, i⟩, _⟩ := h
    have e' : i + 2 = i := congrArg (fun x => x.1.2) e
    exact absurd (add_eq_left.mp e') (by decide)
  next := (D.smoothPerm (fun _ => false) * D.edgePerm).subtypePerm fun d =>
    iff_of_eq (congrArg (· = false) (hχ.apply_smoothPerm_mul_edgePerm _ d))
  vert_next h := (D.dartCircle_smooth _ (D.edge h.1)).trans (D.dartCircle_edge _ h.1)
  exists_pow_next_eq h h' e := by
    rcases (D.dartCircle_eq_iff _ h.1 h'.1).1 e with e | e
    · obtain ⟨n, hn⟩ := e.exists_nat_pow_eq
      refine ⟨n, ?_⟩
      rw [Equiv.Perm.subtypePerm_pow]
      exact Subtype.ext hn
    · obtain ⟨n, hn⟩ := e.exists_nat_pow_eq
      have key : ∀ m : ℕ, χ (((D.smoothPerm (fun _ => false) * D.edgePerm) ^ m) h.1) = χ h.1 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, hχ.apply_smoothPerm_mul_edgePerm, ih]
      have h1 := key n
      rw [hn] at h1
      have h2 : χ (D.edge h'.1) = χ h.1 := h1
      rw [hχ.2, h.2, h'.2] at h2
      exact absurd h2 (by decide)

end PD

end Diagram

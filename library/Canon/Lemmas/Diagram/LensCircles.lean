/-
The two small circles of a lens with a strand through it.
-/
import Canon.Lemmas.Diagram.LensMove
import Canon.Diagram.Circle

/-!
# The small circles of a lens

Let four crossings of a diagram code form a lens with a strand through it
(`Diagram.PD.IsLensAt`): the braid `σ₁ σ₂ σ₁ σ₂⁻¹`.  Sixteen darts end at these crossings, ten
of them joined in pairs by the five arcs inside the braid.  Among the sixteen ways of smoothing
the four crossings, four contain a circle that stays inside the braid: a circle through the
crossings `1`, `2`, `3` on the right when these are smoothed horizontally, vertically and
horizontally, and a circle through the crossings `0`, `1`, `2` on the left under the same
condition on them.  These circles carry the cancellations by which the Khovanov stable homotopy
type is shown to be invariant under the third Reidemeister move.

The darts of the lens are addressed by a crossing `i` of the braid and a position `k`, counted
counterclockwise from the lower left dart: `0` lower left, `1` lower right, `2` upper right,
`3` upper left.

## Main definitions and results

* `Diagram.PD.lensDart a (i, k)`: the dart at the position `k` of the crossing `i`.
* `Diagram.PD.lensVertex a s`: how the state `s` smooths the four crossings: `true` at `i` when
  the lower left dart is joined to the lower right one.
* `Diagram.PD.lensArc`: the five arcs inside the braid, on addresses.
* `Diagram.PD.IsLensAt.edge_lensDart`, `Diagram.PD.smooth_lensDart`: arcs and smoothing arcs on
  addresses.
* `Diagram.PD.lensCircle side`: the addresses of the darts of the small circle on the right
  (`side = true`) or on the left, and `Diagram.PD.lensPresent side g`: the smoothings in which
  it is there.
* `Diagram.PD.IsLensAt.dartCircle_ne_of_lensCircle`: in such a smoothing a dart of the small
  circle and a dart off it lie on different circles.
* `Diagram.PD.IsLensAt.dartCircle_eq_of_lensCircle`: and two darts of it lie on one circle.
-/

namespace Diagram

namespace PD

variable {D : PD} {mirror : Bool} {a : Fin 4 → D.Dart}

/-- The dart at the position `k` of the crossing `i` of a lens given by its lower left darts
`a`: the positions are counted counterclockwise from the lower left dart. -/
def lensDart (D : PD) (a : Fin 4 → D.Dart) (x : Fin 4 × ZMod 4) : D.Dart :=
  ((a x.1).1, (a x.1).2 + x.2)

/-- How a state smooths the four crossings of a lens: the value at `i` is `true` when the
smoothing joins the lower left dart of the crossing `i` to its lower right dart, and the upper
right dart to the upper left one. -/
def lensVertex (D : PD) (a : Fin 4 → D.Dart) (s : D.State) (i : Fin 4) : Bool :=
  s (a i).1 == D.isOver (a i)

/-- The position to which a smoothing joins the position `k` of a crossing: the next position
when the smoothing joins lower left to lower right and `k` is even, or joins lower left to
upper left and `k` is odd, and the previous position otherwise. -/
def lensTurn (g : Bool) (k : ZMod 4) : ZMod 4 :=
  if g = decide (k = 0 ∨ k = 2) then k + 1 else k - 1

/-- The other end of the arc inside the braid that starts at an address; the six addresses at
which the braid is left are sent to themselves. -/
def lensArc (x : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  if x = (0, 3) then (2, 0) else if x = (2, 0) then (0, 3)
  else if x = (0, 2) then (1, 0) else if x = (1, 0) then (0, 2)
  else if x = (1, 3) then (2, 1) else if x = (2, 1) then (1, 3)
  else if x = (1, 2) then (3, 1) else if x = (3, 1) then (1, 2)
  else if x = (2, 2) then (3, 0) else if x = (3, 0) then (2, 2)
  else x

/-- The address reached from an address inside the braid by following its arc and then the
smoothing arc at the other end, for the smoothings `g` of the four crossings. -/
def lensNext (g : Fin 4 → Bool) (x : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  ((lensArc x).1, lensTurn (g (lensArc x).1) (lensArc x).2)

/-- The addresses of the darts of the small circle on the right (`side = true`), through the
crossings `1`, `2`, `3`, or on the left, through the crossings `0`, `1`, `2`. -/
def lensCircle (side : Bool) (x : Fin 4 × ZMod 4) : Bool :=
  if side then
    decide (x = (1, 2) ∨ x = (1, 3) ∨ x = (2, 2) ∨ x = (2, 1) ∨ x = (3, 1) ∨ x = (3, 0))
  else decide (x = (0, 2) ∨ x = (0, 3) ∨ x = (1, 3) ∨ x = (1, 0) ∨ x = (2, 1) ∨ x = (2, 0))

/-- The smoothings of the four crossings in which the small circle on the right
(`side = true`) or on the left is there: its three crossings are smoothed horizontally,
vertically and horizontally. -/
def lensPresent (side : Bool) (g : Fin 4 → Bool) : Bool :=
  if side then g 1 && !g 2 && g 3 else g 0 && !g 1 && g 2

/-- The lower left dart of a crossing of the lens is its dart at the position `0`. -/
theorem lensDart_zero (a : Fin 4 → D.Dart) (i : Fin 4) : D.lensDart a (i, 0) = a i :=
  Prod.ext rfl (add_zero _)

/-- The dart at the position `k + 2` is opposite to the dart at the position `k`. -/
theorem lensDart_add_two (a : Fin 4 → D.Dart) (i : Fin 4) (k : ZMod 4) :
    D.lensDart a (i, k + 2) = ((a i).1, (a i).2 + k + 2) :=
  Prod.ext rfl (add_assoc _ _ _).symm

/-- The labels of the darts around a crossing, from the label of one of them. -/
theorem isOver_add (D : PD) (c : D.Crossing) (j k : ZMod 4) :
    D.isOver (c, j + k) = (D.isOver (c, j) != decide (k = 1 ∨ k = 3)) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      ∀ j k, f (j + k) = (f j != decide (k = 1 ∨ k = 3)) := by decide
  exact key (fun j => D.isOver (c, j)) (D.isOver_rot c) j k

/-- **Smoothing arcs on addresses.**  The smoothing of a state joins the dart at the position
`k` of a crossing of the lens to the dart at the position that `Diagram.PD.lensTurn` gives. -/
theorem smooth_lensDart (a : Fin 4 → D.Dart) (s : D.State) (x : Fin 4 × ZMod 4) :
    D.smooth s (D.lensDart a x) = D.lensDart a (x.1, lensTurn (D.lensVertex a s x.1) x.2) := by
  obtain ⟨i, k⟩ := x
  have key : ∀ (o v : Bool) (k : ZMod 4), ((o != decide (k = 1 ∨ k = 3)) = v) ↔
      ((v == o) = decide (k = 0 ∨ k = 2)) := by decide
  have hover : D.isOver ((a i).1, (a i).2 + k) = s (a i).1 ↔
      D.lensVertex a s i = decide (k = 0 ∨ k = 2) := by
    rw [D.isOver_add]
    exact key _ _ _
  by_cases hc : D.lensVertex a s i = decide (k = 0 ∨ k = 2)
  · have e1 : D.smooth s ((a i).1, (a i).2 + k) = ((a i).1, (a i).2 + k + 1) :=
      if_pos (hover.2 hc)
    have e2 : lensTurn (D.lensVertex a s i) k = k + 1 := if_pos hc
    change D.smooth s ((a i).1, (a i).2 + k) = ((a i).1, (a i).2 + lensTurn (D.lensVertex a s i) k)
    rw [e1, e2, add_assoc]
  · have e1 : D.smooth s ((a i).1, (a i).2 + k) = ((a i).1, (a i).2 + k - 1) :=
      if_neg fun h' => hc (hover.1 h')
    have e2 : lensTurn (D.lensVertex a s i) k = k - 1 := if_neg hc
    change D.smooth s ((a i).1, (a i).2 + k) = ((a i).1, (a i).2 + lensTurn (D.lensVertex a s i) k)
    rw [e1, e2, add_sub_assoc]

namespace IsLensAt

/-- Different addresses of a lens are different darts. -/
theorem lensDart_injective (h : D.IsLensAt mirror a) : Function.Injective (D.lensDart a) := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ hxy
  have h1 : (D.lensDart a (i, k)).1 = (D.lensDart a (i', k')).1 := congrArg Prod.fst hxy
  have hi : i = i' := h.1 h1
  subst hi
  have hk : (a i).2 + k = (a i).2 + k' := congrArg Prod.snd hxy
  rw [add_left_cancel hk]

/-- **Arcs on addresses.**  The arc that starts at an address inside the braid ends at the
address that `Diagram.PD.lensArc` gives. -/
theorem edge_lensDart (h : D.IsLensAt mirror a) (x : Fin 4 × ZMod 4) (hx : lensArc x ≠ x) :
    D.edge (D.lensDart a x) = D.lensDart a (lensArc x) := by
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := h
  have e3 : ∀ i, D.lensDart a (i, 3) = D.rot (D.opp (a i)) := fun i =>
    Prod.ext rfl (by change (a i).2 + 3 = (a i).2 + 2 + 1; rw [add_assoc]; rfl)
  have e2 : ∀ i, D.lensDart a (i, 2) = D.opp (a i) := fun i => rfl
  have e1 : ∀ i, D.lensDart a (i, 1) = D.rot (a i) := fun i => rfl
  have e0 : ∀ i, D.lensDart a (i, 0) = a i := D.lensDart_zero a
  have k1 : D.edge (D.lensDart a (0, 3)) = D.lensDart a (2, 0) := by rw [e3, e0]; exact h1
  have k2 : D.edge (D.lensDart a (0, 2)) = D.lensDart a (1, 0) := by rw [e2, e0]; exact h2
  have k3 : D.edge (D.lensDart a (1, 3)) = D.lensDart a (2, 1) := by rw [e3, e1]; exact h3
  have k4 : D.edge (D.lensDart a (1, 2)) = D.lensDart a (3, 1) := by rw [e2, e1]; exact h4
  have k5 : D.edge (D.lensDart a (2, 2)) = D.lensDart a (3, 0) := by rw [e2, e0]; exact h5
  have key : ∀ x : Fin 4 × ZMod 4, lensArc x ≠ x →
      (x = (0, 3) ∧ lensArc x = (2, 0)) ∨ (x = (2, 0) ∧ lensArc x = (0, 3)) ∨
      (x = (0, 2) ∧ lensArc x = (1, 0)) ∨ (x = (1, 0) ∧ lensArc x = (0, 2)) ∨
      (x = (1, 3) ∧ lensArc x = (2, 1)) ∨ (x = (2, 1) ∧ lensArc x = (1, 3)) ∨
      (x = (1, 2) ∧ lensArc x = (3, 1)) ∨ (x = (3, 1) ∧ lensArc x = (1, 2)) ∨
      (x = (2, 2) ∧ lensArc x = (3, 0)) ∨ (x = (3, 0) ∧ lensArc x = (2, 2)) := by decide
  rcases key x hx with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
    ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
  · exact k1
  · rw [← k1, D.edge_edge]
  · exact k2
  · rw [← k2, D.edge_edge]
  · exact k3
  · rw [← k3, D.edge_edge]
  · exact k4
  · rw [← k4, D.edge_edge]
  · exact k5
  · rw [← k5, D.edge_edge]

/-- The darts of a small circle of the lens, as a set of darts of the diagram. -/
theorem mem_image_lensCircle_iff (h : D.IsLensAt mirror a) (side : Bool) (x : Fin 4 × ZMod 4) :
    D.lensDart a x ∈ D.lensDart a '' {y | lensCircle side y = true} ↔ lensCircle side x = true :=
  h.lensDart_injective.mem_set_image

/-- The arcs of the diagram do not lead out of a small circle of the lens. -/
theorem edge_mem_lensCircle (h : D.IsLensAt mirror a) (side : Bool) :
    ∀ d ∈ D.lensDart a '' {y | lensCircle side y = true},
      D.edge d ∈ D.lensDart a '' {y | lensCircle side y = true} := by
  rintro _ ⟨x, hx, rfl⟩
  have key : ∀ (side : Bool) (x : Fin 4 × ZMod 4), lensCircle side x = true →
      lensArc x ≠ x ∧ lensCircle side (lensArc x) = true := by decide
  rw [h.edge_lensDart x (key side x hx).1]
  exact ⟨_, (key side x hx).2, rfl⟩

/-- In a state in which a small circle of the lens is there, the smoothing arcs do not lead
out of it. -/
theorem smooth_mem_lensCircle (side : Bool) {s : D.State}
    (hs : lensPresent side (D.lensVertex a s) = true) :
    ∀ d ∈ D.lensDart a '' {y | lensCircle side y = true},
      D.smooth s d ∈ D.lensDart a '' {y | lensCircle side y = true} := by
  rintro _ ⟨x, hx, rfl⟩
  have key : ∀ (side : Bool) (g : Fin 4 → Bool), lensPresent side g = true →
      ∀ x : Fin 4 × ZMod 4, lensCircle side x = true →
        lensCircle side (x.1, lensTurn (g x.1) x.2) = true := by decide
  rw [D.smooth_lensDart]
  exact ⟨_, key side _ hs x hx, rfl⟩

/-- **The small circles are circles.**  In a state in which a small circle of the lens is
there, a dart of it and a dart that is not one of its darts lie on different circles. -/
theorem dartCircle_ne_of_lensCircle (h : D.IsLensAt mirror a) (side : Bool) {s : D.State}
    (hs : lensPresent side (D.lensVertex a s) = true) {x : Fin 4 × ZMod 4}
    (hx : lensCircle side x = true) {d : D.Dart}
    (hd : d ∉ D.lensDart a '' {y | lensCircle side y = true}) :
    D.dartCircle s (D.lensDart a x) ≠ D.dartCircle s d := by
  intro heq
  rw [D.dartCircle_eq_iff_circleSetoid] at heq
  have hsat : ∀ u v, Relation.EqvGen (fun x y => y = D.edge x ∨ y = D.smooth s x) u v →
      (u ∈ D.lensDart a '' {y | lensCircle side y = true} ↔
        v ∈ D.lensDart a '' {y | lensCircle side y = true}) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · refine ⟨h.edge_mem_lensCircle side u, fun hu => ?_⟩
        have := h.edge_mem_lensCircle side _ hu
        rwa [D.edge_edge] at this
      · refine ⟨smooth_mem_lensCircle side hs u, fun hu => ?_⟩
        have := smooth_mem_lensCircle side hs _ hu
        rwa [D.smooth_involutive s u] at this
    | refl u => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  exact hd ((hsat _ _ heq).1 ⟨x, hx, rfl⟩)

/-- **The small circles are connected.**  In a state in which a small circle of the lens is
there, any two of its darts lie on one circle. -/
theorem dartCircle_eq_of_lensCircle (h : D.IsLensAt mirror a) (side : Bool) {s : D.State}
    (hs : lensPresent side (D.lensVertex a s) = true) {x y : Fin 4 × ZMod 4}
    (hx : lensCircle side x = true) (hy : lensCircle side y = true) :
    D.dartCircle s (D.lensDart a x) = D.dartCircle s (D.lensDart a y) := by
  -- every dart of the circle is reached from one of them in at most two steps, each along an
  -- arc and then along a smoothing arc, followed by at most one more arc
  have hbase : ∀ side : Bool, lensCircle side (if side then (1, 2) else (0, 2)) = true := by
    decide
  have hclosed : ∀ (side : Bool) (g : Fin 4 → Bool), lensPresent side g = true →
      ∀ x : Fin 4 × ZMod 4, lensCircle side x = true →
        lensArc x ≠ x ∧ lensCircle side (lensNext g x) = true := by decide
  have hreach : ∀ (side : Bool) (g : Fin 4 → Bool), lensPresent side g = true →
      ∀ x : Fin 4 × ZMod 4, lensCircle side x = true →
        ∃ n : Fin 3, (lensNext g)^[n] (if side then (1, 2) else (0, 2)) = x ∨
          lensArc ((lensNext g)^[n] (if side then (1, 2) else (0, 2))) = x := by decide
  have step : ∀ x : Fin 4 × ZMod 4, lensArc x ≠ x →
      D.dartCircle s (D.lensDart a (lensNext (D.lensVertex a s) x)) =
        D.dartCircle s (D.lensDart a x) := by
    intro x hx
    unfold lensNext
    rw [← D.smooth_lensDart, D.dartCircle_smooth, ← h.edge_lensDart x hx, D.dartCircle_edge]
  have hall : ∀ n : ℕ,
      lensCircle side ((lensNext (D.lensVertex a s))^[n] (if side then (1, 2) else (0, 2))) =
          true ∧
        D.dartCircle s (D.lensDart a
            ((lensNext (D.lensVertex a s))^[n] (if side then (1, 2) else (0, 2)))) =
          D.dartCircle s (D.lensDart a (if side then (1, 2) else (0, 2))) := by
    intro n
    induction n with
    | zero => exact ⟨hbase side, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hclosed side _ hs _ ih.1).2, (step _ (hclosed side _ hs _ ih.1).1).trans ih.2⟩
  have hbase' : ∀ x : Fin 4 × ZMod 4, lensCircle side x = true →
      D.dartCircle s (D.lensDart a x) =
        D.dartCircle s (D.lensDart a (if side then (1, 2) else (0, 2))) := by
    intro x hx
    obtain ⟨n, rfl | rfl⟩ := hreach side _ hs x hx
    · exact (hall n).2
    · rw [← h.edge_lensDart _ (hclosed side _ hs _ (hall n).1).1, D.dartCircle_edge]
      exact (hall n).2
  rw [hbase' x hx, hbase' y hy]

end IsLensAt

end PD

end Diagram

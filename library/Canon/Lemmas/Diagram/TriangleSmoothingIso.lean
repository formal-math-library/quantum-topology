/-
The oriented smoothings at a corner of a triangle, before and after the third Reidemeister move.
-/
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.LinkPoly.DescentValue
import Canon.Lemmas.LinkPoly.TriangleStateSum
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# Smoothing a corner of a triangle commutes with the third move

Let `a`, `b`, `c` be the corners of a triangular face of an oriented diagram, at three different
crossings, and let the two strands through the crossing of `a` point the same way along the two
sides of the triangle that meet there, so that the smoothing of this crossing which respects the
orientation does not cut the corner off.  If moreover `b` and `c` carry different labels, this
smoothing turns the triangle into a face with two sides whose two crossings have the same strand
on top, and moving the strand across the triangle before smoothing only exchanges the two
crossings of this face.  Hence the two smoothed oriented diagrams differ by a relabelling.

The relabelling exchanges the crossings of `b` and `c` and turns the labels of their darts by a
quarter turn (`LinkPoly.Descent.cornerExchange`).  The arcs of the two smoothings are the arcs of
the diagram carried along by explicit products of exchanges of darts
(`LinkPoly.Descent.resolveEdge_eq_swap`), so that the comparison of the arcs is an identity
between permutations of the twelve darts at the three crossings, checked on the standard
triangle of `Canon.Lemmas.StateCircles.Triangle`.  The numbers of circles without crossings
agree because one state has the same number of circles in both diagrams
(`LinkPoly.Descent.numCircles_arcs_eq`).

## Main results

* `LinkPoly.Descent.resolveEdge_cornerExchange`: the exchange of the two crossings carries the
  arcs of one smoothing to the arcs of the other.
* `LinkPoly.Descent.iso_resolve_flipTriangle`: without orientations, the smoothing of the corner
  that does not cut it off gives, before and after the move, two codes that differ by a
  relabelling.
* `LinkPoly.Descent.triangle_smoothings_iso`: the two oriented smoothings differ by a relabelling
  that carries the directions.
-/

namespace LinkPoly

namespace Descent

open Diagram PD Equiv

/-! ### Cutting the arcs of a smoothing out of a pairing -/

/-- Cutting an arc of a smoothing out of a pairing does not depend on which of the two ends of
the arc is used to name it. -/
theorem detach_smooth_congr {D : PD} {g : D.Dart → D.Dart} (hg : ∀ d, g (g d) = d)
    (hg' : ∀ d, g d ≠ d) (s : D.State) {z w : D.Dart} (h : w = z ∨ w = D.smooth s z) :
    detach g w (D.smooth s w) = detach g z (D.smooth s z) := by
  rcases h with rfl | rfl
  · rfl
  · rw [D.smooth_involutive s z]
    exact detach_comm hg hg' (D.smooth_ne s z)

/-- The arcs of a smoothing of the crossing `A` are the arcs of the diagram with the two arcs of
the smoothing cut out, whichever darts `x`, `y` at `A` on different arcs of the smoothing are
used to name these. -/
theorem resolveEdge_eq_detach_of (D : PD) (A : D.Crossing) (t : Bool) {x y : D.Dart}
    (hx : x.1 = A) (hy : y.1 = A) (hyx : y ≠ x) (hyx' : y ≠ D.smooth (fun _ => t) x) :
    D.resolveEdge A t = detach (detach D.edge x (D.smooth (fun _ => t) x)) y
      (D.smooth (fun _ => t) y) := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => t) A
  have i1 := detach_involutive D.edge_edge (A, 0) (D.smooth (fun _ => t) (A, 0))
  have m1 := detach_ne D.edge_ne (A, 0) (D.smooth (fun _ => t) (A, 0))
  have i2 := detach_involutive D.edge_edge (A, 2) (D.smooth (fun _ => t) (A, 2))
  have m2 := detach_ne D.edge_ne (A, 2) (D.smooth (fun _ => t) (A, 2))
  have hx2 : (x = (A, 0) ∨ x = D.smooth (fun _ => t) (A, 0)) ∨
      (x = (A, 2) ∨ x = D.smooth (fun _ => t) (A, 2)) := by
    rcases D.eq_of_fst_eq A (fun _ => t) hx with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hy2 : (y = (A, 0) ∨ y = D.smooth (fun _ => t) (A, 0)) ∨
      (y = (A, 2) ∨ y = D.smooth (fun _ => t) (A, 2)) := by
    rcases D.eq_of_fst_eq A (fun _ => t) hy with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsame : ∀ z : D.Dart, (x = z ∨ x = D.smooth (fun _ => t) z) →
      (y = z ∨ y = D.smooth (fun _ => t) z) → False := by
    intro z hxz hyz
    rcases hxz with rfl | rfl <;> rcases hyz with rfl | rfl
    · exact hyx rfl
    · exact hyx' rfl
    · exact hyx' (D.smooth_involutive _ _).symm
    · exact hyx rfl
  rw [D.resolveEdge_eq_detach A t]
  rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2
  · exact absurd (hsame _ hx2 hy2) id
  · rw [detach_smooth_congr D.edge_edge D.edge_ne _ hx2, detach_smooth_congr i1 m1 _ hy2]
  · rw [detach_smooth_congr D.edge_edge D.edge_ne _ hx2, detach_smooth_congr i2 m2 _ hy2]
    exact detach_detach_comm D.edge_edge D.edge_ne n1 n6 n2 n3 n4 n5
  · exact absurd (hsame _ hx2 hy2) id

/-- Two cuts of a pairing one after the other, when the first cut does not touch the second
pair: the pairing is carried along by the two exchanges of a cut point with the partner of the
other point of its pair. -/
theorem detach_detach_eq_swap {α : Type*} [DecidableEq α] {g : α → α}
    (hg : ∀ d, g (g d) = d) {x x' y y' : α} (h1 : y' ≠ x) (h2 : y' ≠ x') (h3 : g y' ≠ x)
    (h4 : g y' ≠ x') (d : α) :
    detach (detach g x x') y y' d =
      swap y (g y') (swap x (g x') (g (swap x (g x') (swap y (g y') d)))) := by
  have h : detach g x x' y' = g y' := detach_of_apply_ne hg h1 h2 h3 h4
  show swap y (detach g x x' y') (detach g x x' (swap y (detach g x x' y') d)) = _
  rw [h]
  rfl

/-- An involution that exchanges `p` with `s` and `q` with `r` commutes with the product of the
exchange of `p` with `q` and the exchange of `r` with `s`. -/
theorem apply_swap_swap_comm {α : Type*} [DecidableEq α] {g : α → α} (hg : ∀ d, g (g d) = d)
    {p q r s : α} (hp : g p = s) (hq : g q = r) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hrs : r ≠ s) (z : α) :
    g (swap p q (swap r s z)) = swap p q (swap r s (g z)) := by
  have hs : g s = p := by rw [← hp, hg]
  have hr : g r = q := by rw [← hq, hg]
  have inv : ∀ u v, g u = v → g v = u := fun u v h => by rw [← h, hg]
  simp only [Equiv.swap_apply_def]
  grind

/-- The arcs of a smoothing of the crossing `A`, in terms of two darts `x`, `y` at `A` on
different arcs of the smoothing such that the arc of the diagram at the partner of `y` leads
away from `A`: the arcs of the diagram carried along by two exchanges of darts. -/
theorem resolveEdge_eq_swap (D : PD) (A : D.Crossing) (t : Bool) {x y : D.Dart}
    (hx : x.1 = A) (hy : y.1 = A) (hyx : y ≠ x) (hyx' : y ≠ D.smooth (fun _ => t) x)
    (h : (D.edge (D.smooth (fun _ => t) y)).1 ≠ A) (d : D.Dart) :
    D.resolveEdge A t d = swap y (D.edge (D.smooth (fun _ => t) y))
      (swap x (D.edge (D.smooth (fun _ => t) x))
        (D.edge (swap x (D.edge (D.smooth (fun _ => t) x))
          (swap y (D.edge (D.smooth (fun _ => t) y)) d)))) := by
  rw [resolveEdge_eq_detach_of D A t hx hy hyx hyx']
  refine detach_detach_eq_swap D.edge_edge ?_ ?_ ?_ ?_ d
  · intro h'
    apply hyx'
    rw [← h', D.smooth_involutive]
  · intro h'
    exact hyx ((D.smooth_involutive _).injective h')
  · intro h'
    exact h ((congrArg Prod.fst h').trans hx)
  · intro h'
    exact h ((congrArg Prod.fst h').trans ((D.smooth_fst _ x).trans hx))

/-! ### The exchange of two crossings -/

/-- The rotation of the labels of the four darts at a crossing in the exchange of the crossings
of the darts `b` and `c`. -/
def cornerShift (D : PD) (b c : D.Dart) (x : D.Crossing) : ZMod 4 :=
  if x = b.1 then c.2 + 1 - b.2 else if x = c.1 then b.2 - 1 - c.2 else 0

/-- The exchange of the crossings of the darts `b` and `c`, on the darts: the dart `i` places
after `b` goes to the dart `i + 1` places after `c`, the dart `i` places after `c` goes to the
dart `i - 1` places after `b`, and the darts at the other crossings are fixed. -/
def cornerExchange (D : PD) (b c : D.Dart) (d : D.Dart) : D.Dart :=
  (swap b.1 c.1 d.1, d.2 + cornerShift D b c d.1)

/-- The exchange of the second and the third corner in the standard triangle of twelve darts,
with the same quarter turns as `LinkPoly.Descent.cornerExchange`. -/
def exchangeModel (z : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  if z.1 = 1 then (2, z.2 + 1) else if z.1 = 2 then (1, z.2 - 1) else z

variable {D : PD} {a b c : D.Dart}

/-- The exchange carries the darts at the crossing of `b` to the darts at the crossing of `c`. -/
theorem cornerExchange_left (i : ZMod 4) :
    cornerExchange D b c (b.1, i) = (c.1, i + (c.2 + 1 - b.2)) := by
  unfold cornerExchange cornerShift
  rw [swap_apply_left, if_pos rfl]

/-- The exchange carries the darts at the crossing of `c` to the darts at the crossing of `b`. -/
theorem cornerExchange_right (hbc : b.1 ≠ c.1) (i : ZMod 4) :
    cornerExchange D b c (c.1, i) = (b.1, i + (b.2 - 1 - c.2)) := by
  unfold cornerExchange cornerShift
  rw [swap_apply_right, if_neg hbc.symm, if_pos rfl]

/-- The exchange fixes the darts at the other crossings. -/
theorem cornerExchange_of_ne {d : D.Dart} (h1 : d.1 ≠ b.1) (h2 : d.1 ≠ c.1) :
    cornerExchange D b c d = d := by
  unfold cornerExchange cornerShift
  rw [swap_apply_of_ne_of_ne h1 h2, if_neg h1, if_neg h2, add_zero]

/-- A function on the darts that takes the same values at the dart `i` places after `b` and at
the dart `i + 1` places after `c`, for all `i`, is unchanged by the exchange of the two
crossings. -/
theorem apply_cornerExchange (hbc : b.1 ≠ c.1) {β : Type*} {P : D.Dart → β}
    (h : ∀ i, P (c.1, i + (c.2 + 1 - b.2)) = P (b.1, i)) (d : D.Dart) :
    P (cornerExchange D b c d) = P d := by
  obtain ⟨x, i⟩ := d
  by_cases h1 : x = b.1
  · subst h1
    rw [cornerExchange_left, h]
  · by_cases h2 : x = c.1
    · subst h2
      rw [cornerExchange_right hbc, ← h]
      exact congrArg P (Prod.ext rfl (by ring))
    · rw [cornerExchange_of_ne h1 h2]

/-- The exchange of the crossings of `b` and `c` keeps the labels of the darts when `b` and `c`
carry different labels. -/
theorem isOver_cornerExchange (hbc : b.1 ≠ c.1) (hov : D.isOver b ≠ D.isOver c) (d : D.Dart) :
    D.isOver (cornerExchange D b c d) = D.isOver d := by
  have key : ∀ F G : ZMod 4 → Bool, (∀ k, F (k + 1) = !F k) → (∀ k, G (k + 1) = !G k) →
      F 0 = G 0 → ∀ k, F k = G k := by decide
  refine apply_cornerExchange hbc (fun i => ?_) d
  have h := key (fun k => D.isOver (c.1, c.2 + 1 + k)) (fun k => D.isOver (b.1, b.2 + k))
    (fun k => by rw [← add_assoc, D.isOver_rot]) (fun k => by rw [← add_assoc, D.isOver_rot])
    (by
      rw [add_zero, add_zero, D.isOver_rot]
      revert hov
      cases D.isOver b <;> cases D.isOver c <;> simp) (i - b.2)
  have e1 : c.2 + 1 + (i - b.2) = i + (c.2 + 1 - b.2) := by ring
  have e2 : b.2 + (i - b.2) = i := by ring
  rw [← e1]
  rw [e2] at h
  exact h

/-- The exchange of the crossings of `b` and `c` keeps the directions of the strands when
`a`, `b`, `c` are the corners of a triangle and the strands at `a` and at the next dart
counterclockwise point the same way. -/
theorem out_cornerExchange (o : D.Orientation) (hbc : b.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b)
    (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) (hout : o.out a = o.out (D.rot a))
    (d : D.Dart) : o.out (cornerExchange D b c d) = o.out d := by
  have key₀ : ∀ F : ZMod 4 → Bool, (∀ k, F (k + 2) = !F k) → ∀ k, F k =
      (if k = 0 then F 0 else if k = 1 then F 1 else if k = 2 then !F 0 else !F 1) := by decide
  have key : ∀ F G : ZMod 4 → Bool, (∀ k, F (k + 2) = !F k) → (∀ k, G (k + 2) = !G k) →
      F 0 = G 0 → F 1 = G 1 → ∀ k, F k = G k := fun F G hF hG h0 h1 k => by
    rw [key₀ F hF k, key₀ G hG k, h0, h1]
  have hb : o.out b = !o.out (D.rot a) := by rw [← h₁, o.out_edge]
  have hc : o.out c = !o.out (D.rot b) := by rw [← h₂, o.out_edge]
  have ha : o.out a = !o.out (D.rot c) := by rw [← h₃, o.out_edge]
  refine apply_cornerExchange hbc (fun i => ?_) d
  have h := key (fun k => o.out (c.1, c.2 + 1 + k)) (fun k => o.out (b.1, b.2 + k))
    (fun k => by rw [← add_assoc]; exact o.out_opp (c.1, c.2 + 1 + k))
    (fun k => by rw [← add_assoc]; exact o.out_opp (b.1, b.2 + k))
    (by
      show o.out (c.1, c.2 + 1 + 0) = o.out (b.1, b.2 + 0)
      rw [add_zero, add_zero]
      show o.out (D.rot c) = o.out b
      rw [hb, ← hout, ha, Bool.not_not])
    (by
      show o.out (c.1, c.2 + 1 + 1) = o.out (b.1, b.2 + 1)
      have e : c.2 + 1 + 1 = c.2 + 2 := by ring
      rw [e]
      show o.out (D.opp c) = o.out (D.rot b)
      rw [o.out_opp, hc, Bool.not_not]) (i - b.2)
  have e1 : c.2 + 1 + (i - b.2) = i + (c.2 + 1 - b.2) := by ring
  have e2 : b.2 + (i - b.2) = i := by ring
  rw [← e1]
  rw [e2] at h
  exact h

/-- On the twelve darts at the corners of a triangle, the exchange of the crossings of `b` and
`c` is the exchange of the second and the third corner of the standard triangle. -/
theorem cornerExchange_triDart (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (z : Fin 3 × ZMod 4) :
    cornerExchange D b c (triDart D a b c z) = triDart D a b c (exchangeModel z) := by
  obtain ⟨m, t⟩ := z
  fin_cases m
  · exact cornerExchange_of_ne (d := (a.1, t + a.2 + 1)) hab hac
  · refine (cornerExchange_left (t + b.2 + 1)).trans (Prod.ext rfl ?_)
    show t + b.2 + 1 + (c.2 + 1 - b.2) = t + 1 + c.2 + 1
    ring
  · refine (cornerExchange_right hbc (t + c.2 + 1)).trans (Prod.ext rfl ?_)
    show t + c.2 + 1 + (b.2 - 1 - c.2) = t - 1 + b.2 + 1
    ring

/-! ### The smoothing that does not cut the corner off -/

/-- At a crossing of an oriented diagram where the strands at the dart `a` and at the next dart
counterclockwise point the same way, the value of the oriented state is not the label of `a`. -/
theorem isOver_ne_orientedState (o : D.Orientation) (hout : o.out a = o.out (D.rot a)) :
    D.isOver a ≠ D.orientedState o a.1 := by
  obtain ⟨A, i⟩ := a
  intro hc
  have h := D.out_smooth_orientedState A o i
  have hs : D.smooth (fun _ => D.orientedState o A) (A, i) = (A, i + 1) := if_pos hc
  rw [hs] at h
  have h' : o.out (A, i) = !o.out (A, i) := hout.trans h
  revert h'
  cases o.out (A, i) <;> simp

/-- The smoothing of the crossing of `a` in a state whose value there is not the label of `a`
joins `a` to the dart before it, and the dart after `a` to the dart opposite to `a`. -/
theorem smooth_of_isOver_ne {t : Bool} (h : D.isOver a ≠ t) :
    D.smooth (fun _ => t) a = D.opp (D.rot a) ∧ D.smooth (fun _ => t) (D.rot a) = D.opp a := by
  obtain ⟨A, i⟩ := a
  have e1 : ∀ i : ZMod 4, i - 1 = i + 1 + 2 := by decide
  have e2 : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
  have h' : D.isOver (A, i + 1) = t := by
    rw [D.isOver_rot]
    revert h
    cases D.isOver (A, i) <;> cases t <;> simp
  exact ⟨(if_neg h).trans (Prod.ext rfl (e1 i)), (if_pos h').trans (Prod.ext rfl (e2 i))⟩

/-- **The arcs of the two smoothings at a corner of a triangle.**  Let `a`, `b`, `c` be the
corners of a triangle and let the crossing of `a` be smoothed so that `a` is joined to the dart
before it.  The exchange of the crossings of `b` and `c` carries the arcs of this smoothing of
the diagram to the arcs of the same smoothing of the diagram whose arcs `e'` are those of the
diagram carried along by the exchange of passages at the triangle. -/
theorem resolveEdge_cornerExchange (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₃ : D.edge (D.rot c) = a) {t : Bool} (ht : D.isOver a ≠ t)
    (e' : D.Dart → D.Dart) (i₁ : ∀ d, e' (e' d) = d) (i₂ : ∀ d, e' d ≠ d) (ip : Fact
        (IsPlanarPairing e'))
    (he' : ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (d : D.Dart) :
    PD.resolveEdge { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t
        (cornerExchange D b c d) = cornerExchange D b c (D.resolveEdge a.1 t d) := by
  have hj := triDart_injective hab hbc hac
  obtain ⟨hσ, hσ'⟩ := smooth_of_isOver_ne ht
  have hσ2 : D.smooth (fun _ => t) (D.opp a) = D.rot a := by rw [← hσ', D.smooth_involutive]
  have hσ3 : D.smooth (fun _ => t) (D.opp (D.rot a)) = a := by rw [← hσ, D.smooth_involutive]
  have a0 : triDart D a b c (0, 3) = a := cornerDart_three D a
  have a1 : triDart D a b c (0, 0) = D.rot a := cornerDart_zero D a
  have a2 : triDart D a b c (0, 1) = D.opp a := cornerDart_one D a
  have a3 : triDart D a b c (0, 2) = D.opp (D.rot a) := cornerDart_two D a
  have b0 : triDart D a b c (1, 3) = b := cornerDart_three D b
  have b2 : triDart D a b c (1, 1) = D.opp b := cornerDart_one D b
  have c1 : triDart D a b c (2, 0) = D.rot c := cornerDart_zero D c
  have c3 : triDart D a b c (2, 2) = D.opp (D.rot c) := cornerDart_two D c
  have ne : ∀ {z z' : Fin 3 × ZMod 4} {p q : D.Dart}, triDart D a b c z = p →
      triDart D a b c z' = q → z ≠ z' → p ≠ q := fun hp hq hz h =>
    hz (hj ((hp.trans h).trans hq.symm))
  have hτ : ∀ z, D.trianglePerm a b c (triDart D a b c z) =
      triDart D a b c (StateCircles.triSwap z) := trianglePerm_triDart hab hbc hac
  have hτs : ∀ z, (D.trianglePerm a b c).symm (triDart D a b c z) =
      triDart D a b c (StateCircles.triSwap z) := by
    intro z
    rw [Equiv.symm_apply_eq, hτ, StateCircles.triSwap_invol]
  have hea : D.edge a = D.rot c := by rw [← h₃, D.edge_edge]
  have heb : D.edge b = D.rot a := by rw [← h₁, D.edge_edge]
  have s02 : StateCircles.triSwap (0, 2) = (1, 3) := by decide
  have s00 : StateCircles.triSwap (0, 0) = (1, 1) := by decide
  have s01 : StateCircles.triSwap (0, 1) = (2, 0) := by decide
  have s03 : StateCircles.triSwap (0, 3) = (2, 2) := by decide
  have he3 : e' (D.opp (D.rot a)) = D.opp b := by
    rw [he', ← a3, hτs, s02, b0, heb, ← a1, hτ, s00, b2]
  have hτa : D.trianglePerm a b c a = D.opp (D.rot c) := by
    have h := hτ (0, 3)
    rw [a0, s03, c3] at h
    exact h
  have he2 : e' (D.opp a) = D.opp (D.rot c) := by
    rw [he', ← a2, hτs, s01, c1, h₃, hτa]
  -- the arcs of the smoothing of the diagram
  have F1 : ∀ d, D.resolveEdge a.1 t d =
      swap (triDart D a b c (0, 2)) (triDart D a b c (2, 0))
        (swap (triDart D a b c (0, 1)) (triDart D a b c (1, 3))
          (D.edge (swap (triDart D a b c (0, 1)) (triDart D a b c (1, 3))
            (swap (triDart D a b c (0, 2)) (triDart D a b c (2, 0)) d)))) := by
    intro d
    have h := resolveEdge_eq_swap D a.1 t (x := D.opp a) (y := D.opp (D.rot a)) rfl rfl
      (ne a3 a2 (by decide)) (by rw [hσ2]; exact ne a3 a1 (by decide))
      (by rw [hσ3, hea]; exact hac.symm) d
    rw [hσ2, hσ3, h₁, hea] at h
    rw [a2, a3, b0, c1]
    exact h
  -- the arcs of the smoothing of the diagram with the arcs `e'`
  have F2 : ∀ d, PD.resolveEdge { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip }
      a.1 t d =
      swap (triDart D a b c (0, 3)) (triDart D a b c (1, 1))
        (swap (triDart D a b c (0, 0)) (triDart D a b c (2, 2))
          (e' (swap (triDart D a b c (0, 0)) (triDart D a b c (2, 2))
            (swap (triDart D a b c (0, 3)) (triDart D a b c (1, 1)) d)))) := by
    intro d
    have h : PD.resolveEdge { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1
        t d =
        swap a (e' (D.smooth (fun _ => t) a))
          (swap (D.rot a) (e' (D.smooth (fun _ => t) (D.rot a)))
            (e' (swap (D.rot a) (e' (D.smooth (fun _ => t) (D.rot a)))
              (swap a (e' (D.smooth (fun _ => t) a)) d)))) :=
      resolveEdge_eq_swap { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t
        (x := D.rot a) (y := a) rfl rfl (ne a0 a1 (by decide))
        (fun h => ne a0 a2 (by decide) (h.trans hσ'))
        (fun h => hab.symm ((congrArg Prod.fst ((congrArg e' hσ).trans he3)).symm.trans h)) d
    rw [hσ, hσ', he3, he2] at h
    rw [a0, a1, b2, c3]
    exact h
  -- the two identities between permutations of the twelve darts
  have key1 : ∀ z : Fin 3 × ZMod 4,
      StateCircles.triSwap (swap ((0 : Fin 3), (0 : ZMod 4)) (2, 2)
        (swap ((0 : Fin 3), (3 : ZMod 4)) (1, 1) (exchangeModel z))) =
      swap ((0 : Fin 3), (3 : ZMod 4)) (0, 0) (swap ((1 : Fin 3), (3 : ZMod 4)) (2, 0)
        (swap ((0 : Fin 3), (1 : ZMod 4)) (1, 3)
          (swap ((0 : Fin 3), (2 : ZMod 4)) (2, 0) z))) := by
    decide
  have key2 : ∀ z : Fin 3 × ZMod 4, swap ((0 : Fin 3), (3 : ZMod 4)) (1, 1)
      (swap ((0 : Fin 3), (0 : ZMod 4)) (2, 2) (StateCircles.triSwap
        (swap ((0 : Fin 3), (3 : ZMod 4)) (0, 0) (swap ((1 : Fin 3), (3 : ZMod 4)) (2, 0) z)))) =
      exchangeModel (swap ((0 : Fin 3), (2 : ZMod 4)) (2, 0)
        (swap ((0 : Fin 3), (1 : ZMod 4)) (1, 3) z)) := by
    decide
  have out : ∀ d : D.Dart, d ∉ Set.range (triDart D a b c) →
      (∀ z z', swap (triDart D a b c z) (triDart D a b c z') d = d) ∧
        cornerExchange D b c d = d ∧ D.trianglePerm a b c d = d ∧
        (D.trianglePerm a b c).symm d = d := by
    intro d hd
    have hd' := mem_range_triDart.not.1 hd
    exact ⟨fun z z' => swap_apply_of_ne_of_ne (fun h' => hd ⟨z, h'.symm⟩)
        (fun h' => hd ⟨z', h'.symm⟩),
      cornerExchange_of_ne (fun h => hd' (Or.inr (Or.inl h))) (fun h => hd' (Or.inr (Or.inr h))),
      trianglePerm_of_notMem d hd,
      (Equiv.symm_apply_eq _).2 (trianglePerm_of_notMem d hd).symm⟩
  have P1 : ∀ d, (D.trianglePerm a b c).symm (swap (triDart D a b c (0, 0))
      (triDart D a b c (2, 2)) (swap (triDart D a b c (0, 3)) (triDart D a b c (1, 1))
        (cornerExchange D b c d))) =
      swap (triDart D a b c (0, 3)) (triDart D a b c (0, 0))
        (swap (triDart D a b c (1, 3)) (triDart D a b c (2, 0))
          (swap (triDart D a b c (0, 1)) (triDart D a b c (1, 3))
            (swap (triDart D a b c (0, 2)) (triDart D a b c (2, 0)) d))) := by
    intro d
    by_cases hd : d ∈ Set.range (triDart D a b c)
    · obtain ⟨z, rfl⟩ := hd
      simp only [cornerExchange_triDart hab hbc hac, hj.swap_apply, hτs]
      exact congrArg _ (key1 z)
    · obtain ⟨hs, hψ, -, hτd⟩ := out d hd
      simp only [hψ, hs, hτd]
  have P2 : ∀ d, swap (triDart D a b c (0, 3)) (triDart D a b c (1, 1))
      (swap (triDart D a b c (0, 0)) (triDart D a b c (2, 2)) (D.trianglePerm a b c
        (swap (triDart D a b c (0, 3)) (triDart D a b c (0, 0))
          (swap (triDart D a b c (1, 3)) (triDart D a b c (2, 0)) d)))) =
      cornerExchange D b c (swap (triDart D a b c (0, 2)) (triDart D a b c (2, 0))
        (swap (triDart D a b c (0, 1)) (triDart D a b c (1, 3)) d)) := by
    intro d
    by_cases hd : d ∈ Set.range (triDart D a b c)
    · obtain ⟨z, rfl⟩ := hd
      simp only [cornerExchange_triDart hab hbc hac, hj.swap_apply, hτ]
      exact congrArg _ (key2 z)
    · obtain ⟨hs, hψ, hτd, -⟩ := out d hd
      simp only [hψ, hs, hτd]
  have hM : ∀ z, D.edge (swap (triDart D a b c (0, 3)) (triDart D a b c (0, 0))
      (swap (triDart D a b c (1, 3)) (triDart D a b c (2, 0)) z)) =
      swap (triDart D a b c (0, 3)) (triDart D a b c (0, 0))
        (swap (triDart D a b c (1, 3)) (triDart D a b c (2, 0)) (D.edge z)) :=
    apply_swap_swap_comm D.edge_edge (by rw [a0, c1]; exact hea) (by rw [a1, b0]; exact h₁)
      (hj.ne (by decide)) (hj.ne (by decide)) (hj.ne (by decide)) (hj.ne (by decide))
  rw [F2, he', P1, hM, P2, ← F1]

/-! ### The circles and the relabelling -/

/-- **The circles of a state before and after the move.**  A state whose smoothings cut off the
corner `b` of a triangle, but not the corners `a` and `c`, has as many circles in the diagram
as in the diagram whose arcs `e'` are those of the diagram carried along by the exchange of
passages at the triangle. -/
theorem numCircles_arcs_eq (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (e' : D.Dart → D.Dart) (i₁ : ∀ d, e' (e' d) = d) (i₂ : ∀ d, e' d ≠ d) (ip : Fact
        (IsPlanarPairing e'))
    (he' : ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (S : D.State) (hA : (S a.1 == D.isOver a) = false) (hB : (S b.1 == D.isOver b) = true)
    (hC : (S c.1 == D.isOver c) = false) :
    PD.numCircles { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } S =
        D.numCircles S := by
  have hT : ∀ x, decide (x ∈ Finset.univ.filter fun x => S x = true) = S x := fun x => by simp
  have hS : (fun x => decide (x ∈ Finset.univ.filter fun x => S x = true)) = S := funext hT
  have k1 := numCircles_eq_triangleCount hab hbc hac h₁ h₂ h₃
    (Finset.univ.filter fun x => S x = true)
  have k2 := numCircles_conj_eq_triangleCount hab hbc hac h₁ h₂ h₃
    (Finset.univ.filter fun x => S x = true)
  have r : ∀ (Pc Ps Qx Qy Qz : Finset D.Crossing → ℕ) (T : Finset D.Crossing),
      StateSum.triangleCount Pc Ps Qx Qy Qz false true false T = Qy T := fun _ _ _ _ _ _ => rfl
  rw [hS, hT, hT, hT, hA, hB, hC, r] at k1 k2
  have k0 : PD.numCircles { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } S =
      StateCircles.numCircles e' (D.smooth S) + D.loops :=
    PD.numCircles_eq { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } S
  exact (k0.trans (congrArg (fun f => StateCircles.numCircles f (D.smooth S) + D.loops)
    (funext he'))).trans (k2.trans k1.symm)

/-- **The smoothing that does not cut the corner off, before and after the move.**  Let `a`,
`b`, `c` be the corners of a triangle whose third strand, opposite to `a`, passes over both or
under both strands through the crossing of `a`, and let the crossing of `a` be smoothed so that
`a` is joined to the dart before it.  The smoothing of the diagram and the same smoothing of the
diagram whose arcs `e'` are those of the diagram carried along by the exchange of passages at the
triangle differ by the relabelling that exchanges the crossings of `b` and `c`.  No orientation
is involved. -/
theorem isIsoVia_resolve_of_arcs (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hov : D.isOver b ≠ D.isOver c) (e' : D.Dart → D.Dart) (i₁ : ∀ d, e' (e' d) = d)
    (i₂ : ∀ d, e' d ≠ d) (ip : Fact (IsPlanarPairing e'))
    (he' : ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    {t : Bool} (hta : D.isOver a ≠ t) :
    ∃ ε : Equiv.Perm (Fin (D.numCrossings - 1)),
      (∀ y, skip a.1 (ε y) = swap b.1 c.1 (skip a.1 y)) ∧
      (D.resolve a.1 t).IsIsoVia
        (PD.resolve { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t) ε
        (fun y => cornerShift D b c (skip a.1 y)) := by
  -- the exchange of the two crossings, on the crossings of the smoothings
  obtain ⟨ε, hε⟩ : ∃ ε : Equiv.Perm (Fin (D.numCrossings - 1)),
      ∀ y, skip a.1 (ε y) = swap b.1 c.1 (skip a.1 y) := by
    refine ⟨swap (unskip a.1 b.1 (Ne.symm hab)) (unskip a.1 c.1 (Ne.symm hac)), fun y => ?_⟩
    have h := (skip_injective a.1).swap_apply (unskip a.1 b.1 (Ne.symm hab))
      (unskip a.1 c.1 (Ne.symm hac)) y
    rw [skip_unskip, skip_unskip] at h
    exact h.symm
  refine ⟨ε, hε, ?_⟩
  have hψ : ∀ (y : Fin (D.numCrossings - 1)) (i : ZMod 4),
      ((skip a.1 (ε y), i + cornerShift D b c (skip a.1 y)) : D.Dart) =
        cornerExchange D b c (skip a.1 y, i) := fun y i => Prod.ext (hε y) rfl
  have hE := resolveEdge_cornerExchange hab hbc hac h₁ h₃ hta e' i₁ i₂ ip he'
  have hedge : ∀ y i,
      (PD.resolve { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t).edge
          (ε y, i + cornerShift D b c (skip a.1 y)) =
        (ε ((D.resolve a.1 t).edge (y, i)).1, ((D.resolve a.1 t).edge (y, i)).2 +
          cornerShift D b c (skip a.1 ((D.resolve a.1 t).edge (y, i)).1)) := by
    intro y i
    apply PD.resolveDart_injective
        { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t
    rw [PD.resolveDart_edge { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1
        t]
    exact ((congrArg _ (hψ y i)).trans (hE _)).trans
      ((congrArg _ (D.resolveDart_edge a.1 t (y, i)).symm).trans (hψ _ _).symm)
  have hover : ∀ y i,
      (PD.resolve { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t).isOver
          (ε y, i + cornerShift D b c (skip a.1 y)) = (D.resolve a.1 t).isOver (y, i) :=
    fun y i => (congrArg D.isOver (hψ y i)).trans (isOver_cornerExchange hbc hov _)
  -- a state with the same number of circles in both diagrams
  obtain ⟨S, hS⟩ : ∃ S : D.State, S = fun x => if x = a.1 then t else D.isOver b := ⟨_, rfl⟩
  have hSA : S a.1 = t := by
    rw [hS]
    exact if_pos rfl
  have hSB : S b.1 = D.isOver b := by
    rw [hS]
    exact if_neg (Ne.symm hab)
  have hSC : S c.1 = D.isOver b := by
    rw [hS]
    exact if_neg (Ne.symm hac)
  have hSswap : ∀ x, S (swap b.1 c.1 x) = S x := by
    intro x
    by_cases h1 : x = b.1
    · rw [h1, swap_apply_left, hSC, hSB]
    · by_cases h2 : x = c.1
      · rw [h2, swap_apply_right, hSB, hSC]
      · rw [swap_apply_of_ne_of_ne h1 h2]
  have hnum : PD.numCircles { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } S =
      D.numCircles S := by
    refine numCircles_arcs_eq hab hbc hac h₁ h₂ h₃ e' i₁ i₂ ip he' S ?_ ?_ ?_
    · rw [hSA]
      revert hta
      cases D.isOver a <;> cases t <;> simp
    · rw [hSB]
      simp
    · rw [hSC]
      revert hov
      cases D.isOver b <;> cases D.isOver c <;> simp
  refine IsIsoVia.of_numCircles_eq hedge hover (fun y => S (skip a.1 y)) ?_
  have e1 : (fun y => S (skip a.1 (ε y))) = fun y => S (skip a.1 y) :=
    funext fun y => by rw [hε, hSswap]
  have e2 : (D.resolve a.1 t).numCircles (fun y => S (skip a.1 y)) = D.numCircles S :=
    D.numCircles_resolve_of_eq a.1 t S hSA
  have e3 : (PD.resolve { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1
      t).numCircles (fun y => S (skip a.1 y)) =
      PD.numCircles { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } S :=
    PD.numCircles_resolve_of_eq { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip }
        a.1 t S
      hSA
  exact ((congrArg (D.resolve a.1 t).numCircles e1).trans e2).trans (hnum.symm.trans e3.symm)

/-- The smoothing of a corner of a triangle that does not cut the corner off, before and after
the strand opposite to the corner is moved across it: when this strand passes over both or under
both strands through the corner, the two codes differ by a relabelling. -/
theorem iso_resolve_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hov : D.isOver b ≠ D.isOver c) {t : Bool} (ht : D.isOver a ≠ t) :
    (D.resolve a.1 t).Iso ((D.flipTriangle a b c).resolve a.1 t) := by
  obtain ⟨ε, -, h⟩ := isIsoVia_resolve_of_arcs hab hbc hac h₁ h₂ h₃ hov
    (D.flipTriangle a b c).edge (D.flipTriangle a b c).edge_edge (D.flipTriangle a b c).edge_ne
        (D.flipTriangle a b c).planar
    (PD.flipTriangle_edge hab hbc hac h₁ h₂ h₃) ht
  exact (iso_iff _ _).2 ⟨_, _, h⟩

/-- The two smoothings at a corner of a triangle are relabellings of each other, in the form
used by the proof: the crossing of `a` is smoothed as the oriented state prescribes, in the
diagram and in the diagram whose arcs `e'` are those of the diagram carried along by the
exchange of passages at the triangle, and `dir`, `dir'` are the directions of the orientation
on the darts of the two smoothings. -/
theorem isoCarrying_resolve_of_arcs (o : D.Orientation) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (hov : D.isOver b ≠ D.isOver c)
    (hout : o.out a = o.out (D.rot a)) (e' : D.Dart → D.Dart) (i₁ : ∀ d, e' (e' d) = d)
    (i₂ : ∀ d, e' d ≠ d) (ip : Fact (IsPlanarPairing e'))
    (he' : ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (t t' : Bool) (ht : t = D.orientedState o a.1) (ht' : t' = t)
    (dir : (D.resolve a.1 t).Dart → Bool)
    (dir' : (PD.resolve { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1
        t').Dart →
      Bool)
    (hdir : ∀ x, dir x = o.out (D.resolveDart a.1 t x))
    (hdir' : ∀ x, dir' x =
      o.out (PD.resolveDart { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1
          t' x)) :
    IsoCarrying (D.resolve a.1 t)
      (PD.resolve { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } a.1 t') dir
          dir' := by
  subst ht'
  have hta : D.isOver a ≠ t' := by
    rw [ht]
    exact isOver_ne_orientedState o hout
  obtain ⟨ε, hε, hiso⟩ := isIsoVia_resolve_of_arcs hab hbc hac h₁ h₂ h₃ hov e' i₁ i₂ ip he' hta
  refine ⟨hiso.1, ε, fun y => cornerShift D b c (skip a.1 y), hiso.2.1, hiso.2.2, fun y i => ?_⟩
  have hψ : ((skip a.1 (ε y), i + cornerShift D b c (skip a.1 y)) : D.Dart) =
      cornerExchange D b c (skip a.1 y, i) := Prod.ext (hε y) rfl
  rw [hdir', hdir]
  exact (congrArg o.out hψ).trans (out_cornerExchange o hbc h₁ h₂ h₃ hout _)

/-- The two oriented smoothings at a corner of a triangle are relabellings of each other, for
the diagram and the diagram whose arcs `e'` are those of the diagram carried along by the
exchange of passages at the triangle, with an orientation `o'` that has the directions of the
orientation `o` of the diagram. -/
theorem isoCarrying_smoothed_of_arcs (o : D.Orientation) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (hov : D.isOver b ≠ D.isOver c)
    (hout : o.out a = o.out (D.rot a)) (e' : D.Dart → D.Dart) (i₁ : ∀ d, e' (e' d) = d)
    (i₂ : ∀ d, e' d ≠ d) (ip : Fact (IsPlanarPairing e'))
    (he' : ∀ d, e' d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (o' : PD.Orientation { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip })
    (ho' : o'.out = o.out) :
    IsoCarrying (smoothed ⟨D, o⟩ a.1).1
      (smoothed ⟨{ D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip }, o'⟩ a.1).1
      (smoothed ⟨D, o⟩ a.1).2.out
      (smoothed ⟨{ D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip }, o'⟩
          a.1).2.out := by
  have hs : PD.orientedState { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } o'
      a.1 =
      D.orientedState o a.1 := by
    refine (PD.orientedState_apply
        { D with edge := e', edge_edge := i₁, edge_ne := i₂, planar := ip } o'
      a.1).trans ?_
    rw [D.orientedState_apply o a.1]
    show ((o'.out (a.1, 0) == o'.out (a.1, 1)) == D.isOver (a.1, 1)) =
      ((o.out (a.1, 0) == o.out (a.1, 1)) == D.isOver (a.1, 1))
    rw [ho']
  exact isoCarrying_resolve_of_arcs o hab hbc hac h₁ h₂ h₃ hov hout e' i₁ i₂ ip he' _ _ rfl hs _ _
    (isInduced_smoothed ⟨D, o⟩ a.1).1
    (fun x => ((isInduced_smoothed ⟨_, o'⟩ a.1).1 x).trans (congrFun ho' _))

/-- **The smoothings at a corner of a triangle, before and after the third move.**  Let `a`,
`b`, `c` be the corners of a triangle of an oriented diagram at three different crossings, such
that `b` and `c` carry different labels and the strands at `a` and at the next dart
counterclockwise point the same way.  Then the smoothing of the crossing of `a` that respects
the orientation, in the diagram and in the diagram with the strand moved across the triangle,
gives two oriented diagrams that differ by a relabelling. -/
theorem triangle_smoothings_iso {X : Σ D : PD, D.Orientation} {a b c : X.1.Dart}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a)
    (hov : X.1.isOver b ≠ X.1.isOver c) (hout : X.2.out a = X.2.out (X.1.rot a)) :
    IsoCarrying (smoothed X a.1).1 (smoothed (flipped X h₁ h₂ h₃) a.1).1
      (smoothed X a.1).2.out (smoothed (flipped X h₁ h₂ h₃) a.1).2.out :=
  isoCarrying_smoothed_of_arcs X.2 hab hbc hac h₁ h₂ h₃ hov hout
    (X.1.flipTriangle a b c).edge (X.1.flipTriangle a b c).edge_edge
    (X.1.flipTriangle a b c).edge_ne (X.1.flipTriangle a b c).planar (PD.flipTriangle_edge hab hbc
        hac h₁ h₂ h₃)
    (flipped X h₁ h₂ h₃).2 rfl

end Descent

end LinkPoly

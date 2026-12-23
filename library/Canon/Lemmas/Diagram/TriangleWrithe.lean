import Canon.Lemmas.Diagram.MoveComponents

/-!
# The writhe and the third Reidemeister move

Moving a strand across a triangle exchanges, along each of the three strands, its passages
through two crossings (`Diagram.PD.trianglePerm`).  The exchanged darts point the same way along
their strand, so the directions of an orientation are kept: an orientation of a diagram is also
an orientation of the diagram with the triangle flipped, with the same local writhe at every
crossing.  Together with the fact that a relabelling which carries the directions keeps the
writhe, this shows that the third Reidemeister move between oriented diagrams keeps the writhe.

## Main results

* `Diagram.PD.sign_congr`, `Diagram.PD.writhe_congr`: the writhe only depends on the directions.
* `Diagram.PD.IsoCarrying.writhe_eq`: a relabelling that carries the directions keeps the writhe.
* `Diagram.PD.sign_eq_of_relabel`, `Diagram.PD.writhe_eq_of_relabel`,
  `Diagram.PD.card_filter_sign_eq_of_relabel`: the same for any relabelling of the crossings that
  carries over strands and directions, whatever the arcs are.
* `Diagram.PD.Orientation.out_trianglePerm`: the exchange of passages at a triangle keeps the
  directions.
* `Diagram.PD.writhe_eq_of_isOrientedMove_triangle`,
  `Diagram.PD.card_filter_sign_eq_of_isOrientedMove_triangle`: an oriented third move keeps the
  writhe and the number of crossings of each sign.
-/

open Equiv

namespace Diagram

namespace PD

variable {D : PD}

/-- The local writhe of a crossing only depends on the directions of the strands. -/
theorem sign_congr {o o' : D.Orientation} (h : o.out = o'.out) (c : D.Crossing) :
    D.sign o c = D.sign o' c := by
  unfold sign
  rw [h]

/-- The writhe only depends on the directions of the strands. -/
theorem writhe_congr {o o' : D.Orientation} (h : o.out = o'.out) : D.writhe o = D.writhe o' :=
  Finset.sum_congr rfl fun c _ => sign_congr h c

/-- A relabelling that carries the directions of one oriented diagram to those of another one
carries the first orientation to the second, up to the directions of the components without
crossings. -/
theorem IsoCarrying.exists_isIsoVia {D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : IsoCarrying D D' o.out o'.out) :
    ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) (hvia : D.IsIsoVia D' e r),
      o'.out = (hvia.mapOrientation o).out := by
  obtain ⟨hl, e, r, he, hov, hdir⟩ := h
  have hvia : D.IsIsoVia D' e r := ⟨hl, he, hov⟩
  refine ⟨e, r, hvia, funext fun d' => ?_⟩
  obtain ⟨d, rfl⟩ := hvia.dartEquiv.surjective d'
  rw [hvia.mapOrientation_out, hvia.dartEquiv_apply]
  exact hdir d.1 d.2

/-- A relabelling that carries the directions of one oriented diagram to those of another one
keeps the writhe. -/
theorem IsoCarrying.writhe_eq {D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : IsoCarrying D D' o.out o'.out) : D'.writhe o' = D.writhe o := by
  obtain ⟨e, r, hvia, hout⟩ := h.exists_isIsoVia
  rw [← hvia.writhe_mapOrientation o]
  exact writhe_congr hout

/-- A relabelling that carries the directions of one oriented diagram to those of another one
keeps the number of crossings of each sign. -/
theorem IsoCarrying.card_filter_sign {D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : IsoCarrying D D' o.out o'.out) (ε : ℤ) :
    (Finset.univ.filter fun c' => D'.sign o' c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card := by
  obtain ⟨e, r, hvia, hout⟩ := h.exists_isIsoVia
  rw [← hvia.card_filter_sign o ε]
  simp only [sign_congr hout]

/-- A relabelling that carries the directions keeps the number of crossings. -/
theorem IsoCarrying.numCrossings_eq {D' : PD} {dir : D.Dart → Bool} {dir' : D'.Dart → Bool}
    (h : IsoCarrying D D' dir dir') : D.numCrossings = D'.numCrossings :=
  h.iso.numCrossings_eq

/-- The local writhe of a crossing only depends on the over strands and on the directions at the
crossing, and not on the arcs: a bijection `e` of the crossings with a rotation `r c` of the dart
labels at each crossing which carries over strands to over strands and directions to directions
keeps it. -/
theorem sign_eq_of_relabel {D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (hov : ∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i))
    (hdir : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) (c : D.Crossing) :
    D'.sign o' (e c) = D.sign o c := by
  have hov' : (decide (0 + r c = 1 ∨ 0 + r c = 3) == D'.oddOver (e c)) =
      (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == D.oddOver c) := by
    have h0 := hov c 0
    rwa [isOver_eq, isOver_eq] at h0
  have hout : ∀ j : ZMod 4, o'.out (e c, j) =
      (if j - r c = 0 then o.out (c, 0) else if j - r c = 1 then o.out (c, 1)
        else if j - r c = 2 then !o.out (c, 0) else !o.out (c, 1)) := by
    intro j
    have h1 : o'.out (e c, j) = o.out (c, j - r c) := by
      have := hdir c (j - r c)
      rwa [sub_add_cancel] at this
    rw [h1]
    have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 (j - r c) with hk | hk | hk | hk <;> rw [hk]
    · rw [if_pos rfl]
    · rw [if_neg (by decide), if_pos rfl]
    · rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
      exact h2
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact h3
  unfold sign
  rw [hout 0, hout 1]
  have key := IsIsoVia.sign_rotation_aux (r c) (D.oddOver c) (D'.oddOver (e c)) (o.out (c, 0))
    (o.out (c, 1)) hov'
  rw [key]

/-- A relabelling of the crossings and of their dart labels which carries over strands to over
strands and directions to directions keeps the writhe, whatever the arcs are. -/
theorem writhe_eq_of_relabel {D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (hov : ∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i))
    (hdir : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) : D'.writhe o' = D.writhe o := by
  unfold writhe
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun c _ => sign_eq_of_relabel e r hov hdir c

/-- A relabelling of the crossings and of their dart labels which carries over strands to over
strands and directions to directions keeps the number of crossings of each sign, whatever the
arcs are. -/
theorem card_filter_sign_eq_of_relabel {D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (hov : ∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i))
    (hdir : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) (ε : ℤ) :
    (Finset.univ.filter fun c' => D'.sign o' c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext c'
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · intro hc
    refine ⟨e.symm c', ?_, by simp⟩
    rw [← sign_eq_of_relabel e r hov hdir, Equiv.apply_symm_apply]
    exact hc
  · rintro ⟨c, hc, rfl⟩
    rw [sign_eq_of_relabel e r hov hdir]
    exact hc

namespace Orientation

/-- Exchanging two darts with the same direction does not change the directions. -/
theorem out_swap (o : D.Orientation) {x y : D.Dart} (h : o.out x = o.out y) (d : D.Dart) :
    o.out (swap x y d) = o.out d := by
  by_cases hx : d = x
  · rw [hx, swap_apply_left, h]
  · by_cases hy : d = y
    · rw [hy, swap_apply_right, h]
    · rw [swap_apply_of_ne_of_ne hx hy]

/-- The two ends of an arc: each of them points the same way along its strand as the dart
opposite to the other one. -/
theorem out_eq_out_opp_of_edge (o : D.Orientation) {x y : D.Dart} (h : D.edge x = y) :
    o.out x = o.out (D.opp y) ∧ o.out (D.opp x) = o.out y := by
  subst h
  rw [o.out_opp, o.out_edge, o.out_opp, Bool.not_not]
  exact ⟨rfl, rfl⟩

/-- The exchange of passages at a triangle keeps the directions of the strands: the two passages
of a strand that are exchanged point the same way. -/
theorem out_trianglePerm (o : D.Orientation) {a b c : D.Dart} (h₁ : D.edge (D.rot a) = b)
    (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) (d : D.Dart) :
    o.out (D.trianglePerm a b c d) = o.out d := by
  unfold trianglePerm
  simp only [Perm.mul_apply]
  rw [o.out_swap (o.out_eq_out_opp_of_edge h₁).1, o.out_swap (o.out_eq_out_opp_of_edge h₁).2,
    o.out_swap (o.out_eq_out_opp_of_edge h₂).1, o.out_swap (o.out_eq_out_opp_of_edge h₂).2,
    o.out_swap (o.out_eq_out_opp_of_edge h₃).1, o.out_swap (o.out_eq_out_opp_of_edge h₃).2]

/-- The arcs carried along by a permutation of the darts that keeps the directions leave one of
their ends and arrive at the other. -/
theorem out_conj (o : D.Orientation) (ρ : Perm D.Dart) (hρ : ∀ d, o.out (ρ d) = o.out d)
    (d : D.Dart) : o.out (ρ (D.edge (ρ.symm d))) = !o.out d := by
  rw [hρ, o.out_edge, ← hρ (ρ.symm d), Equiv.apply_symm_apply]

/-- An orientation of a diagram, as an orientation of the diagram with its arcs carried along by
a permutation of the darts that keeps the directions. -/
def conjEdge (o : D.Orientation) (ρ : Perm D.Dart) (hρ : ∀ d, o.out (ρ d) = o.out d) :
    (D.conjEdge ρ).Orientation where
  out := o.out
  out_edge := fun d => by
    rcases D.conjEdge_edge_or ρ with h | h
    · rw [h]
      exact o.out_conj ρ hρ d
    · rw [h]
      exact o.out_edge d
  out_opp := o.out_opp
  loopDir := o.loopDir

end Orientation

/-- Carrying the arcs along by a permutation of the darts that keeps the directions does not
change the local writhe of a crossing. -/
theorem sign_conjEdge (o : D.Orientation) (ρ : Perm D.Dart) (hρ : ∀ d, o.out (ρ d) = o.out d)
    (c : D.Crossing) : (D.conjEdge ρ).sign (o.conjEdge ρ hρ) c = D.sign o c :=
  rfl

/-- Carrying the arcs along by a permutation of the darts that keeps the directions does not
change the writhe. -/
theorem writhe_conjEdge (o : D.Orientation) (ρ : Perm D.Dart) (hρ : ∀ d, o.out (ρ d) = o.out d) :
    (D.conjEdge ρ).writhe (o.conjEdge ρ hρ) = D.writhe o :=
  rfl

/-- A relabelling from a diagram with its arcs carried along by a permutation of the darts that
keeps the directions, carrying the directions to those of another oriented diagram, keeps the
writhe. -/
theorem writhe_eq_of_isoCarrying_conjEdge (o : D.Orientation) (ρ : Perm D.Dart)
    (hρ : ∀ d, o.out (ρ d) = o.out d) {D' : PD} {o' : D'.Orientation}
    (h : IsoCarrying (D.conjEdge ρ) D' o.out o'.out) : D'.writhe o' = D.writhe o :=
  (IsoCarrying.writhe_eq (o := o.conjEdge ρ hρ) h).trans (writhe_conjEdge o ρ hρ)

/-- A diagram related by a relabelling to a diagram with its arcs carried along by a permutation
of the darts has as many crossings as the latter. -/
theorem numCrossings_eq_of_isoCarrying_conjEdge (ρ : Perm D.Dart) {D' : PD}
    {dir : D.Dart → Bool} {dir' : D'.Dart → Bool} (h : IsoCarrying (D.conjEdge ρ) D' dir dir') :
    D'.numCrossings = D.numCrossings :=
  h.numCrossings_eq.symm

/-- A relabelling from a diagram with its arcs carried along by a permutation of the darts that
keeps the directions, carrying the directions to those of another oriented diagram, keeps the
number of crossings of each sign. -/
theorem card_filter_sign_eq_of_isoCarrying_conjEdge (o : D.Orientation) (ρ : Perm D.Dart)
    (hρ : ∀ d, o.out (ρ d) = o.out d) {D' : PD} {o' : D'.Orientation}
    (h : IsoCarrying (D.conjEdge ρ) D' o.out o'.out) (ε : ℤ) :
    (Finset.univ.filter fun c' => D'.sign o' c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card :=
  IsoCarrying.card_filter_sign (o := o.conjEdge ρ hρ) h ε

/-- In an oriented third Reidemeister move the crossings of the two diagrams correspond, with a
rotation of the dart labels at each crossing, so that over strands go to over strands and
directions to directions. -/
theorem exists_relabel_of_isOrientedMove_triangle {τ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove (.inr (.inr τ)) X Y) :
    ∃ (e : X.1.Crossing ≃ Y.1.Crossing) (r : X.1.Crossing → ZMod 4),
      (∀ c i, Y.1.isOver (e c, i + r c) = X.1.isOver (c, i)) ∧
        ∀ c i, Y.2.out (e c, i + r c) = X.2.out (c, i) := by
  obtain ⟨tm, tb, mb⟩ := τ
  obtain ⟨a, b, c, -, -, -, -, -, -, -, -, -, -, -, -, e, r, -, hov, hdir⟩ := h
  exact ⟨e, r, hov, hdir⟩

/-- **The third oriented Reidemeister move keeps the writhe.** -/
theorem writhe_eq_of_isOrientedMove_triangle {τ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove (.inr (.inr τ)) X Y) :
    Y.1.writhe Y.2 = X.1.writhe X.2 := by
  obtain ⟨e, r, hov, hdir⟩ := exists_relabel_of_isOrientedMove_triangle h
  exact writhe_eq_of_relabel e r hov hdir

/-- The third oriented Reidemeister move keeps the number of crossings of each sign. -/
theorem card_filter_sign_eq_of_isOrientedMove_triangle {τ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove (.inr (.inr τ)) X Y) (ε : ℤ) :
    (Finset.univ.filter fun c => Y.1.sign Y.2 c = ε).card =
      (Finset.univ.filter fun c => X.1.sign X.2 c = ε).card := by
  obtain ⟨e, r, hov, hdir⟩ := exists_relabel_of_isOrientedMove_triangle h
  exact card_filter_sign_eq_of_relabel e r hov hdir ε

/-- The third oriented Reidemeister move keeps the number of crossings. -/
theorem numCrossings_eq_of_isOrientedMove_triangle {τ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove (.inr (.inr τ)) X Y) :
    Y.1.numCrossings = X.1.numCrossings := by
  obtain ⟨e, -⟩ := exists_relabel_of_isOrientedMove_triangle h
  have he : Fintype.card X.1.Crossing = Fintype.card Y.1.Crossing := Fintype.card_congr e
  simpa using he.symm

end PD

end Diagram

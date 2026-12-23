/-
The tangle diagrams of the elementary string interactions are rigid.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.Assembly.Unique.Rigid

/-!
# Rigid tangle diagrams of string interactions

For every elementary string interaction but the saddle, one of the two tangle diagrams in the small
disk is rigid.

## Main results

* `BarNatan.OrientedTangleDiagram.isRigid_kink`: the first Reidemeister move.
* `BarNatan.OrientedTangleDiagram.isRigid_bigon`: the second Reidemeister move.
* `BarNatan.OrientedTangleDiagram.isRigid_triangle`,
  `BarNatan.OrientedTangleDiagram.isRigid_triangle'`: the third Reidemeister move.
* `BarNatan.OrientedTangleDiagram.isRigid_circles`: births and deaths.
-/

namespace BarNatan.OrientedTangleDiagram

/-- A finite check for rigidity. -/
theorem isRigid_of_forall {s : List Bool} {L : OrientedTangleDiagram s} (hl : L.arcs.loops = 0)
    (h1 : ∀ q, (L.arcs.pair (Sum.inl q)).isRight = true)
    (h2 : ∀ c, ∃ p : Fin 4, (L.arcs.pair (Sum.inr ⟨c, p⟩)).isRight = true)
    (h3 : ∀ (c : Fin L.numCrossings) (p : Fin 4) (c' : Fin L.numCrossings) (p' : Fin 4),
      (L.arcs.pair (Sum.inr ⟨c, p⟩)).isRight = true →
      (L.arcs.pair (Sum.inr ⟨c', p'⟩)).isRight = true →
      L.start (Sum.inr ⟨c, p⟩) = L.start (Sum.inr ⟨c', p'⟩) →
      L.isUnder ⟨c, p⟩ = L.isUnder ⟨c', p'⟩ →
      Sum.elim (fun _ => false) L.isUnder (L.arcs.pair (Sum.inr ⟨c, p⟩)) =
        Sum.elim (fun _ => false) L.isUnder (L.arcs.pair (Sum.inr ⟨c', p'⟩)) →
      (c : ℕ) = c' ∧ p = p') : L.IsRigid := by
  refine ⟨hl, fun q => Sum.isRight_iff.1 (h1 q), fun c => (h2 c).imp fun p h => Sum.isRight_iff.1 h,
    ?_⟩
  rintro ⟨c, p⟩ x' ⟨c', p'⟩ y' hx hy hs hu hu'
  have h := h3 c p c' p'
  rw [hx, hy] at h
  obtain ⟨h1, rfl⟩ := h rfl rfl hs hu hu'
  obtain rfl := Fin.ext h1
  rfl

theorem isRigid_kink (b a : Bool) : (kink b a).IsRigid := by
  refine isRigid_of_forall rfl ?_ ?_ ?_
  · change ∀ q : Fin 2, _
    decide +revert
  · change ∀ c : Fin 1, ∃ p : Fin 4, _
    decide +revert
  · change ∀ (c : Fin 1) (p : Fin 4) (c' : Fin 1) (p' : Fin 4), _
    decide +revert

theorem isRigid_bigon (a c : Bool) : (bigon a c).IsRigid := by
  refine isRigid_of_forall rfl ?_ ?_ ?_
  · change ∀ q : Fin 4, _
    decide +revert
  · change ∀ c : Fin 2, ∃ p : Fin 4, _
    decide +revert
  · change ∀ (c : Fin 2) (p : Fin 4) (c' : Fin 2) (p' : Fin 4), _
    decide +revert

theorem isRigid_circles : (circles 0 Fin.elim0).IsRigid :=
  isRigid_of_forall rfl (fun q => q.elim0) (fun q => q.elim0) fun q => q.elim0

/-- The arcs between the crossings of the two diagrams of the third Reidemeister move. -/
def triangleArcs (t : Bool) : ArcEnd (Fin 3) (fun _ => 4) 6 → ArcEnd (Fin 3) (fun _ => 4) 6 :=
  bif t then (TangleDiagram.triangle 1).arcs.pair else (TangleDiagram.triangle' 1).arcs.pair

/-- The arcs between the crossings of three strands are told apart by directions and heights. -/
theorem eq_of_triangleArcs (t a b c : Bool) (h : Equiv.Perm (Fin 3)) :
    let u : (Σ _ : Fin 3, Fin 4) → Bool := fun x =>
      ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] x.1 !=
        decide (x.2 = 1 ∨ x.2 = 3)
    ∀ (d : Fin 3) (p : Fin 4) (d' : Fin 3) (p' : Fin 4),
      (triangleArcs t (Sum.inr ⟨d, p⟩)).isRight = true →
      (triangleArcs t (Sum.inr ⟨d', p'⟩)).isRight = true →
      triangleStart a b c (Sum.inr ⟨d, p⟩) = triangleStart a b c (Sum.inr ⟨d', p'⟩) →
      u ⟨d, p⟩ = u ⟨d', p'⟩ →
      Sum.elim (fun _ => false) u (triangleArcs t (Sum.inr ⟨d, p⟩)) =
        Sum.elim (fun _ => false) u (triangleArcs t (Sum.inr ⟨d', p'⟩)) →
      (d : ℕ) = d' ∧ p = p' := by
  have h1 : decide (h 0 < h 1) = true → decide (h 1 < h 2) = true → decide (h 0 < h 2) = true := by
    simp only [decide_eq_true_eq]
    exact lt_trans
  have h2 : decide (h 0 < h 1) = false → decide (h 1 < h 2) = false →
      decide (h 0 < h 2) = false := by
    simp only [decide_eq_false_iff_not, not_lt]
    exact fun h h' => h'.trans h
  generalize decide (h 0 < h 1) = o at *
  generalize decide (h 0 < h 2) = o' at *
  generalize decide (h 1 < h 2) = o'' at *
  clear h
  cases o <;> cases o' <;> cases o'' <;> first
    | exact absurd (h1 rfl rfl) (by decide)
    | exact absurd (h2 rfl rfl) (by decide)
    | (clear h1 h2; decide +revert)

theorem isRigid_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) : (triangle h a b c).IsRigid := by
  refine isRigid_of_forall rfl ?_ ?_ (eq_of_triangleArcs true a b c h)
  · change ∀ q : Fin 6, ((TangleDiagram.triangle 1).arcs.pair (Sum.inl q)).isRight = true
    decide
  · change ∀ c : Fin 3, ∃ p : Fin 4,
      ((TangleDiagram.triangle 1).arcs.pair (Sum.inr ⟨c, p⟩)).isRight = true
    decide

theorem isRigid_triangle' (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (triangle' h a b c).IsRigid := by
  refine isRigid_of_forall rfl ?_ ?_ (eq_of_triangleArcs false a b c h)
  · change ∀ q : Fin 6, ((TangleDiagram.triangle' 1).arcs.pair (Sum.inl q)).isRight = true
    decide
  · change ∀ c : Fin 3, ∃ p : Fin 4,
      ((TangleDiagram.triangle' 1).arcs.pair (Sum.inr ⟨c, p⟩)).isRight = true
    decide

end BarNatan.OrientedTangleDiagram

/-
Every point of a diagram lies on exactly one piece of its smoothing at a state.
-/
import Canon.ClarkMorrisonWalker.StateSurface

/-!
# Points and pieces of a disoriented smoothing

Every point of an oriented diagram, a dart or a component without crossings, lies on exactly one
circle without marks or interval of the disoriented smoothing at a state, and every piece of the
smoothing has a point on it.
-/

namespace Diagram.PD

open Relation

variable {D : PD} {o : D.Orientation} {s : D.State}

/-- Darts joined along strands are on one circle of the state. -/
theorem dartCircle_eq_of_eqvGen {u v : D.Dart} (h : EqvGen (D.StrandStep o s) u v) :
    D.dartCircle s u = D.dartCircle s v := by
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact (D.dartCircle_edge s u).symm
    · unfold markStop
      split_ifs with h
      · rfl
      · exact (D.dartCircle_smooth s u).symm
  | refl u => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The side of an interval at which it starts and the side at which it ends are joined along the
strand. -/
theorem eqvGen_farSide (m : D.StateMark o s × Bool) :
    EqvGen (D.StrandStep o s) (D.markDart o s m).1 (D.markDart o s (D.farSide o s m)).1 := by
  simp only [farSide, markDart_markSide]
  exact PathEnd.eqvGen_otherEnd _ _ _ _

/-- Every point lies on some piece of the smoothing. -/
theorem exists_liesOn (p : D.Dart ⊕ Fin D.loops) : ∃ a, D.LiesOnPiece o s p a := by
  rcases p with d | l
  · by_cases hC : ∀ d' : D.Dart, D.IsDisorientedAt o s d'.1 →
        D.dartCircle s d' ≠ D.dartCircle s d
    · exact ⟨.inl ⟨_, hC⟩, rfl⟩
    · push Not at hC
      obtain ⟨d', hd', hC⟩ := hC
      let Q : D.Dart → Prop :=
        fun u => ∃ v : D.Dart, D.IsDisorientedAt o s v.1 ∧ EqvGen (D.StrandStep o s) u v
      have hedge : ∀ u, Q u → Q (D.edge u) := fun u ⟨v, hv, h⟩ =>
        ⟨v, hv, .trans _ _ _ (.rel _ _ (.inl (D.edge_edge u))) h⟩
      have hsmooth : ∀ u, Q u → Q (D.smooth s u) := fun u ⟨v, hv, h⟩ => by
        by_cases hu : D.IsDisorientedAt o s u.1
        · exact ⟨_, by rwa [smooth_fst], .refl _⟩
        · refine ⟨v, hv, .trans _ _ _ (.symm _ _ (.rel _ _ (.inr ?_))) h⟩
          simp [markStop, hu]
      have hQ : ∀ u v, StateCircles.circleSetoid D.edge (D.smooth s) u v → (Q u ↔ Q v) := by
        intro u v huv
        induction huv with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · exact ⟨hedge u, fun h => D.edge_edge u ▸ hedge _ h⟩
          · exact ⟨hsmooth u, fun h => D.smooth_involutive s u ▸ hsmooth _ h⟩
        | refl u => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      obtain ⟨v, hv, hdv⟩ :=
        (hQ _ _ ((D.dartCircle_eq_iff_circleSetoid s _ _).1 hC)).1 ⟨d', hd', .refl _⟩
      obtain ⟨⟨⟨c, t⟩, b⟩, hm⟩ : ∃ m, D.markDart o s m = ⟨v, hv⟩ :=
        ⟨_, D.markDart_markSide o s ⟨v, hv⟩⟩
      have hvm : (D.markDart o s ((c, t), b)).1 = v := congrArg Subtype.val hm
      cases t
      · exact ⟨.inr (c, b), .symm _ _ (hvm ▸ hdv)⟩
      · have hfar := D.isSink_farSide o s ((c, true), b)
        have hpair : (((D.farSide o s ((c, true), b)).1.1, false),
            (D.farSide o s ((c, true), b)).2) = D.farSide o s ((c, true), b) :=
          Prod.ext (Prod.ext rfl hfar.symm) rfl
        refine ⟨.inr ((D.farSide o s ((c, true), b)).1.1, (D.farSide o s ((c, true), b)).2), ?_⟩
        show EqvGen _ _ _
        rw [hpair]
        exact .trans _ _ _ (.symm _ _ (eqvGen_farSide _)) (hvm ▸ .symm _ _ hdv)
  · exact ⟨.inl ⟨D.loopCircle s l, fun d _ => D.dartCircle_ne_loopCircle s d l⟩, rfl⟩

/-- A point lies on only one piece. -/
theorem liesOn_unique {p : D.Dart ⊕ Fin D.loops}
    {a b : ClarkMorrisonWalker.Piece (D.disorientedSmoothing o s)}
    (ha : D.LiesOnPiece o s p a) (hb : D.LiesOnPiece o s p b) : a = b := by
  rcases p with d | l
  · rcases a with C | x <;> rcases b with C' | y
    · exact congrArg Sum.inl (Subtype.ext (ha.symm.trans hb))
    · exact absurd ((dartCircle_eq_of_eqvGen hb).trans ha) (C.2 _ (D.markDart o s _).2)
    · exact absurd ((dartCircle_eq_of_eqvGen ha).trans hb) (C'.2 _ (D.markDart o s _).2)
    · have h : EqvGen (D.StrandStep o s) (D.markDart o s ((x.1, false), x.2)).1
          (D.markDart o s ((y.1, false), y.2)).1 := .trans _ _ _ ha (.symm _ _ hb)
      rcases PathEnd.eq_or_eq_otherEnd D.edge_edge (D.markStop_involutive o s)
        (fun _ h => if_pos h) (D.isDisorientedAt_markStop o s) h with h' | h'
      · have := congrArg (D.markSide o s) h'
        simp only [markSide_markDart, Prod.mk.injEq] at this
        exact congrArg Sum.inr (Prod.ext (congrArg Prod.fst this.1).symm this.2.symm)
      · have := congrArg (fun m => (D.markSide o s m).1.2) h'
        change (D.markSide o s _).1.2 = (D.markSide o s (D.intervalEnd o s _)).1.2 at this
        rw [markSide_markDart] at this
        exact absurd (this.trans (D.isSink_farSide o s ((x.1, false), x.2))) Bool.false_ne_true
  · rcases a with C | x
    · rcases b with C' | y
      · exact congrArg Sum.inl (Subtype.ext (ha.symm.trans hb))
      · exact hb.elim
    · exact ha.elim

/-- Every piece of a smoothing has a point on it. -/
theorem exists_liesOn_piece (a : ClarkMorrisonWalker.Piece (D.disorientedSmoothing o s)) :
    ∃ p, D.LiesOnPiece o s p a := by
  rcases a with C | x
  · rcases D.exists_eq_dartCircle_or_eq_loopCircle s C.1 with ⟨d, h⟩ | ⟨l, h⟩
    · exact ⟨.inl d, h.symm⟩
    · exact ⟨.inr l, h.symm⟩
  · exact ⟨.inl (D.markDart o s ((x.1, false), x.2)).1, .refl _⟩

end Diagram.PD

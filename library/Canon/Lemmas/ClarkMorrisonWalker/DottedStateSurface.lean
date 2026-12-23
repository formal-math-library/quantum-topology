/-
Classes of state surfaces with a dot at a point of one of the two diagrams.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn

/-!
# Dotted classes of state surfaces

For every pairing of the marks by seams, every relation of joins and every point of either diagram
there is a class of the state surface with a dot at that point.  At a point on a circle without
marks the dot is on the region along that circle; at the dart on a side of a mark it is on the
region on that side of the seam that ends at the mark, whether the mark is a source or a sink.
A dot lowers the degree by two.

## Main results

* `ClarkMorrisonWalker.exists_isStateSurfaceClass`: existence, dotted or not.
* `ClarkMorrisonWalker.isStateSurfaceClass_some_iff`: the class of a dot at a point of a piece.
* `ClarkMorrisonWalker.isStateSurfaceClass_source_markDart_iff`,
  `ClarkMorrisonWalker.isStateSurfaceClass_target_markDart_iff`: a dot at a dart of a mark.
-/

namespace Diagram.PD

open ClarkMorrisonWalker Relation Sum

variable {D : PD} {o : D.Orientation} {s : D.State}

/-- The interval that ends at a side of a sink carries the dart at that side. -/
theorem liesOn_markDart_sink (c : {c : D.Crossing // D.IsDisorientedAt o s c}) (b : Bool) :
    D.LiesOnPiece o s (inl (D.markDart o s ((c, true), b)).1)
      (inr ((D.stateInterval o s).symm (c, b))) := by
  set x := (D.stateInterval o s).symm (c, b)
  have hx : D.stateInterval o s x = (c, b) := Equiv.apply_symm_apply _ _
  have e : D.farSide o s ((x.1, false), x.2) = ((c, true), b) :=
    Prod.ext (Prod.ext (congrArg Prod.fst hx :) (D.isSink_farSide o s ((x.1, false), x.2)))
      (congrArg Prod.snd hx :)
  exact e ▸ eqvGen_farSide ((x.1, false), x.2)

end Diagram.PD

namespace ClarkMorrisonWalker

open CategoryTheory Sum Diagram.PD

open scoped Classical

variable {R : Type} [CommRing R] {ω : Rˣ} {P : Diagram.PD} {o : P.Orientation} {s : P.State}
  {P' : Diagram.PD} {o' : P'.Orientation} {s' : P'.State}
  {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
  {join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
    (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop}
  {x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
    DisCob.of (P'.disorientedSmoothing o' s')}

/-- Every point of either diagram, or none, gives a class. -/
theorem exists_isStateSurfaceClass (h : IsSeamPairing (stateMate mate))
    (dot : Option ((P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops))) :
    ∃ x : (DisCob.of (P.disorientedSmoothing o s) : DisCob R ω) ⟶
      DisCob.of (P'.disorientedSmoothing o' s'), IsStateSurfaceClass mate join dot x := by
  rcases dot with _ | p | p
  · exact ⟨_, h, rfl⟩
  · obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := s) p
    exact ⟨_, h, inl a, .inl ha, rfl⟩
  · obtain ⟨a, ha⟩ := exists_liesOn (o := o') (s := s') p
    exact ⟨_, h, inr a, .inr ha, rfl⟩

/-- A dot at a point that lies on a piece is a dot on the region along that piece. -/
theorem isStateSurfaceClass_some_iff (h : IsSeamPairing (stateMate mate))
    {p : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops)}
    {e : Piece (P.disorientedSmoothing o s) ⊕ Piece (P'.disorientedSmoothing o' s')}
    (he : LiftRel (P.LiesOnPiece o s) (P'.LiesOnPiece o' s') p e) :
    IsStateSurfaceClass mate join (some p) x ↔
      x = DisCob.ofSurface ((stateSurface h join).withDots
        (Pi.single ((stateSurface h join).regionOf (endPiece (stateSurface h join).seamOf e))
            1)) := by
  refine ⟨?_, fun hx => ⟨h, e, he, hx⟩⟩
  rintro ⟨_, e', he', hx⟩
  obtain rfl : e' = e := by
    cases he with
    | inl he => cases he' with | inl he' => rw [liesOn_unique he' he]
    | inr he => cases he' with | inr he' => rw [liesOn_unique he' he]
  exact hx

/-- A dot at the dart on a side of a mark below is on that side of the seam at the mark. -/
theorem isStateSurfaceClass_source_markDart_iff (h : IsSeamPairing (stateMate mate))
    (m : P.StateMark o s) (b : Bool) :
    IsStateSurfaceClass mate join (some (inl (inl (P.markDart o s (m, b)).1))) x ↔
      x = DisCob.ofSurface ((stateSurface h join).withDots (Pi.single
        ((stateSurface h join).regionOf
          (sidePiece (stateSurface h join).seamOf (inl (P.markEquiv o s m)) b)) 1)) := by
  obtain ⟨c, t⟩ := m
  cases t
  · exact isStateSurfaceClass_some_iff h (e := inl (inr (c, b))) (.inl (.refl _))
  · rw [isStateSurfaceClass_some_iff h (.inl (liesOn_markDart_sink c b))]
    set y := (P.stateInterval o s).symm (c, b)
    have hy : P.stateInterval o s y = (c, b) := Equiv.apply_symm_apply _ _
    have hstep := (stateSurface h join).regionOf_step
      (sidePiece (stateSurface h join).seamOf (inl (inl y.1)) y.2)
      (sidePiece (stateSurface h join).seamOf (inl (inr (P.stateInterval o s y).1))
        (P.stateInterval o s y).2) (.inl ⟨y, rfl, rfl⟩)
    rw [hy] at hstep
    exact Eq.congr_right (congrArg (fun r => DisCob.ofSurface
      ((stateSurface h join).withDots (Pi.single r 1))) hstep)

/-- A dot at the dart on a side of a mark above is on that side of the seam at the mark. -/
theorem isStateSurfaceClass_target_markDart_iff (h : IsSeamPairing (stateMate mate))
    (m : P'.StateMark o' s') (b : Bool) :
    IsStateSurfaceClass mate join (some (inr (inl (P'.markDart o' s' (m, b)).1))) x ↔
      x = DisCob.ofSurface ((stateSurface h join).withDots (Pi.single
        ((stateSurface h join).regionOf
          (sidePiece (stateSurface h join).seamOf (inr (P'.markEquiv o' s' m)) b)) 1)) := by
  obtain ⟨c, t⟩ := m
  cases t
  · exact isStateSurfaceClass_some_iff h (e := inr (inr (c, b))) (.inr (.refl _))
  · rw [isStateSurfaceClass_some_iff h (.inr (liesOn_markDart_sink c b))]
    set y := (P'.stateInterval o' s').symm (c, b)
    have hy : P'.stateInterval o' s' y = (c, b) := Equiv.apply_symm_apply _ _
    have hstep := (stateSurface h join).regionOf_step
      (sidePiece (stateSurface h join).seamOf (inr (inl y.1)) y.2)
      (sidePiece (stateSurface h join).seamOf (inr (inr (P'.stateInterval o' s' y).1))
        (P'.stateInterval o' s' y).2) (.inr ⟨y, rfl, rfl⟩)
    rw [hy] at hstep
    exact Eq.congr_right (congrArg (fun r => DisCob.ofSurface
      ((stateSurface h join).withDots (Pi.single r 1))) hstep)

/-- One dot on a surface without dots lowers the degree by two. -/
theorem degree_withDots_single (Y : DisorientedSurface (P.disorientedSmoothing o s)
    (P'.disorientedSmoothing o' s')) (hY : ∀ r, Y.dots r = 0) (r : Y.Region) :
    (Y.withDots (Pi.single r 1)).degree = Y.degree - 2 := by
  have := Fintype.ofFinite Y.Region
  simp only [DisorientedSurface.degree, DisorientedSurface.eulerChar, DisorientedSurface.withDots,
    finsum_eq_sum_of_fintype, hY]
  simp [Pi.single_apply]

end ClarkMorrisonWalker

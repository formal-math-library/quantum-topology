/-
Oriented tangle diagrams seen in a mirror, joined to the diagrams themselves.
-/
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.Bend.Mirror

/-!
# Oriented tangle diagrams seen in a mirror

The mirror image of an oriented tangle diagram, seen from outside its disk, with all strands run
through backwards (`BarNatan.OrientedTangleDiagram.mirrored`), and the planar arc diagram that joins
its ends to those of the diagram (`BarNatan.closingCode`).
-/

namespace BarNatan

/-- The string of in and out symbols read along a circle in a mirror, all strands being run
through backwards. -/
def mirrorString (s : List Bool) : List Bool := (s.map not).reverse

/-- A circle has equally many marked points in a mirror. -/
theorem length_mirrorString (s : List Bool) : (mirrorString s).length = s.length := by
  simp [mirrorString]

/-- The ends of a diagram seen in a mirror. -/
def mirrorEnd (s : List Bool) : Fin s.length ≃ Fin (mirrorString s).length :=
  Fin.revPerm.trans (finCongr (length_mirrorString s).symm)

/-- The symbol at an end seen in a mirror. -/
theorem get_mirrorEnd (s : List Bool) (q : Fin s.length) :
    (mirrorString s).get (mirrorEnd s q) = !s.get q := by
  have h : (mirrorEnd s q : ℕ) = s.length - (q + 1) := rfl
  simp only [mirrorString, List.get_eq_getElem, List.getElem_reverse, List.getElem_map,
    List.length_map]
  congr 2
  omega

/-- Going round the boundary of the disk and back in the mirror. -/
theorem finRotate_mirrorEnd (s : List Bool) (q : Fin s.length) :
    finRotate _ (mirrorEnd s (finRotate _ q)) = mirrorEnd s q := by
  have key : ∀ (k k' : ℕ) (h : k = k') (q : Fin k),
      finRotate k' (finCongr h (finRotate k q).rev) = finCongr h q.rev := by
    rintro k _ rfl q
    exact ArcDiagram.finRotate_rev_finRotate q
  exact key _ _ (length_mirrorString s).symm q

namespace OrientedTangleDiagram

variable {s : List Bool} (X : OrientedTangleDiagram s)

/-- The marked points of a diagram seen in a mirror. -/
def mirrorPoint : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length ≃
    ArcEnd (Fin X.numCrossings) (fun _ => 4) (mirrorString s).length :=
  ArcDiagram.renumberEnd (mirrorEnd s) fun _ => Fin.revPerm

/-- The arcs of a diagram seen in a mirror. -/
def mirrorArcs : ArcDiagram (Fin X.numCrossings) (fun _ => 4) (mirrorString s).length :=
  X.arcs.renumber (mirrorEnd s) fun _ => Fin.revPerm

/-- The arcs of a diagram seen in a mirror can be drawn in the disk. -/
theorem isDrawable_mirrorArcs : X.mirrorArcs.IsDrawable :=
  X.planar.renumber (finRotate_mirrorEnd s) fun _ => ArcDiagram.finRotate_rev_finRotate

/-- **An oriented tangle diagram seen in a mirror** that stands upright on its plane, all strands
being run through backwards: the ends and the darts at every crossing are met in the opposite
order, and the over strands stay over strands.  The regions are chosen among the possible ones. -/
noncomputable def mirrored : OrientedTangleDiagram (mirrorString s) where
  numCrossings := X.numCrossings
  arcs := X.mirrorArcs
  oddOver c := !X.oddOver c
  regions := X.isDrawable_mirrorArcs.exists_isRegions.choose
  region := X.isDrawable_mirrorArcs.exists_isRegions.choose_spec.choose
  base := X.isDrawable_mirrorArcs.exists_isRegions.choose_spec.choose_spec.choose
  sides := X.isDrawable_mirrorArcs.exists_isRegions.choose_spec.choose_spec.choose_spec.choose
  isRegions :=
    X.isDrawable_mirrorArcs.exists_isRegions.choose_spec.choose_spec.choose_spec.choose_spec
  start x := !X.start (X.mirrorPoint.symm x)
  start_pair x := by
    obtain ⟨x, rfl⟩ := X.mirrorPoint.surjective x
    change (!X.start (X.mirrorPoint.symm (X.mirrorArcs.pair (X.mirrorPoint x)))) = _
    rw [show X.mirrorArcs.pair (X.mirrorPoint x) = X.mirrorPoint (X.arcs.pair x) from
      X.arcs.renumber_pair _ _ x, Equiv.symm_apply_apply, Equiv.symm_apply_apply, X.start_pair]
  start_opp c p := by
    have h : ∀ p : Fin 4, (p + 2).rev + 2 = p.rev := by decide
    change (!X.start (Sum.inr ⟨c, (p + 2).rev⟩)) = !!X.start (Sum.inr ⟨c, p.rev⟩)
    rw [← h p, X.start_opp, Bool.not_not]
  start_outer q := by
    obtain ⟨q, rfl⟩ := (mirrorEnd s).surjective q
    change (!X.start (Sum.inl ((mirrorEnd s).symm (mirrorEnd s q)))) = _
    rw [Equiv.symm_apply_apply, X.start_outer, get_mirrorEnd]
  left l := (Quot.out
    (X.isDrawable_mirrorArcs.exists_isRegions.choose_spec.choose_spec.choose_spec.choose l)).1
  left_mem _ := Sym2.out_fst_mem _

end OrientedTangleDiagram

/-- The wiring diagram that joins the ends of a diagram to those of a diagram seen in a mirror. -/
def closing (s : List Bool) : ArcDiagram (Fin (1 + 1))
    (fun j => (withActiveString s (fun _ : Fin 1 => mirrorString s) j).length)
    ([] : List Bool).length :=
  ArcDiagram.joining
    (ks := fun j => (withActiveString s (fun _ : Fin 1 => mirrorString s) j).length) (mirrorEnd s)

/-- The ends of a diagram and of its mirror image can be joined in the plane. -/
theorem isDrawable_closing (s : List Bool) : (closing s).IsDrawable :=
  ArcDiagram.isDrawable_joining _ (finRotate_mirrorEnd s)

/-- The arcs that join the ends of a diagram to those of a diagram seen in a mirror can be
directed. -/
theorem isOrientedBy_closing (s : List Bool) :
    (closing s).IsOrientedBy (withActiveString s fun _ : Fin 1 => mirrorString s) [] := by
  rintro (q | ⟨i, p⟩)
  · exact q.elim0
  · fin_cases i
    · exact congrArg (!·) (get_mirrorEnd s p)
    · obtain ⟨q, rfl⟩ := (mirrorEnd s).surjective p
      have h : (closing s).pair (Sum.inr ⟨1, mirrorEnd s q⟩) = Sum.inr ⟨0, q⟩ :=
        congrArg (fun p => (Sum.inr ⟨0, p⟩ : ArcEnd (Fin (1 + 1))
          (fun j => (withActiveString s (fun _ : Fin 1 => mirrorString s) j).length) 0))
          ((mirrorEnd s).symm_apply_apply q)
      refine (congrArg _ h).trans ?_
      change (!s.get q) = !!(mirrorString s).get (mirrorEnd s q)
      rw [get_mirrorEnd, Bool.not_not]

/-- **The planar arc diagram that joins the ends of a diagram to those of a diagram drawn outside
of it.** -/
noncomputable def closingCode (s : List Bool) :
    OrientedPlanarArcCode (Fin (1 + 1)) (withActiveString s fun _ : Fin 1 => mirrorString s) [] :=
  .mk (.mk (closing s) (isDrawable_closing s).exists_isRegions.choose
      (isDrawable_closing s).exists_isRegions.choose_spec.choose
      (isDrawable_closing s).exists_isRegions.choose_spec.choose_spec.choose
      (isDrawable_closing s).exists_isRegions.choose_spec.choose_spec.choose_spec.choose
      (isDrawable_closing s).exists_isRegions.choose_spec.choose_spec.choose_spec.choose_spec)
    (fun l => l.elim0) (fun l => l.elim0) (isOrientedBy_closing s)

end BarNatan

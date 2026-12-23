import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# The points on a circle of a state

The circles of the smoothing of a state are those of the state, through the same points.  All points
on a circle without marks have one colour in a colouring constant along the oriented resolution.  So
a circle may be read at any of its points.

## Main results

* `Export.loopThrough_eq_of_liesOn`, `Export.circle_eq_of_loopThrough_eq`
* `Export.loopThrough_surjective`
* `Export.colour_eq_of_liesOn`
-/

open BarNatan ClarkMorrisonWalker Sum Relation

namespace Export

variable {X : OrientedTangleDiagram []} {s : X.State}

/-- The smoothing of a crossing joins the darts that the smoothing of the state joins. -/
theorem pair_crossingSmoothing (s : X.State) (c : Fin X.numCrossings) (p : Fin 4) :
    (crossingSmoothing (X.oddOver c) (s c)).pair p = (X.toCode.1.smooth s (c, p)).2 := by
  unfold Diagram.PD.smooth
  by_cases h : X.toCode.1.isOver (c, p) = s c
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

/-- The loop through a dart is that through the dart at the other end of its arc, and that through
the dart to which the smoothing of the state joins it. -/
theorem loopThrough_inl_eq (d : X.toCode.1.Dart) :
    loopThrough X s (inl (X.toCode.1.edge d)) = loopThrough X s (inl d) ∧
      loopThrough X s (inl (X.toCode.1.smooth s d)) = loopThrough X s (inl d) := by
  obtain ⟨c, p⟩ := d
  let E := fun c => (crossingSmoothing (X.oddOver c) (s c)).toArcDiagram
  let ha := ArcDiagram.substArc_involutive X.arcs E
  let hb := ArcDiagram.substSeam_involutive (ι := Fin X.numCrossings) (ks := fun _ => 4) (k := 0)
    (κ := fun _ => Fin 0) (ls := fun _ i => i.elim0)
  have hseam : ∀ x, (curveSetoid ha hb).r x (ArcDiagram.substSeam x) := fun x =>
    Or.inr (Equiv.Perm.SameCycle.refl _ _)
  have harc : ∀ x, (curveSetoid ha hb).r x (ArcDiagram.substArc X.arcs E x) := fun x =>
    Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, hb]⟩
  constructor <;> refine congrArg (fun z => inr (inr z)) (Subtype.ext (Quotient.sound ?_))
  · refine (curveSetoid ha hb).symm ?_
    show (curveSetoid ha hb).r _ (inl (inr ⟨(OrientedTangleDiagram.dartOf _).1,
      (OrientedTangleDiagram.dartOf _).2⟩))
    rw [OrientedTangleDiagram.inr_dartOf]
    exact harc (inl (inr ⟨c, p⟩))
  · refine (curveSetoid ha hb).symm ((curveSetoid ha hb).trans (hseam (inl (inr ⟨c, p⟩)))
      ((curveSetoid ha hb).trans (harc _) ?_))
    refine (curveSetoid ha hb).trans (hseam _) ?_
    have key := pair_crossingSmoothing s c p
    have h1 : (X.toCode.1.smooth s (c, p)).1 = c := X.toCode.1.smooth_fst s (c, p)
    generalize X.toCode.1.smooth s (c, p) = e at key h1 ⊢
    obtain ⟨c', p'⟩ := e
    dsimp only at key h1
    obtain rfl := h1
    obtain rfl := key
    exact (curveSetoid ha hb).refl _

/-- All points on a circle without marks of a state are on one circle of the smoothing. -/
theorem loopThrough_eq_of_liesOn {p q : CodePoint X.toCode}
    {C : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle}
    (hp : X.toCode.1.LiesOnPiece X.toCode.2 s p (inl C))
    (hq : X.toCode.1.LiesOnPiece X.toCode.2 s q (inl C)) :
    loopThrough X s p = loopThrough X s q := by
  rcases p with d | l <;> rcases q with d' | l'
  · have h := (X.toCode.1.dartCircle_eq_iff_circleSetoid s d d').1 (hp.trans hq.symm)
    clear hp hq
    induction h with
    | rel u v h =>
      rcases h with rfl | rfl
      exacts [(loopThrough_inl_eq u).1.symm, (loopThrough_inl_eq u).2.symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · exact absurd (hp.trans hq.symm) (X.toCode.1.dartCircle_ne_loopCircle s d l')
  · exact absurd (hq.trans hp.symm) (X.toCode.1.dartCircle_ne_loopCircle s d' l)
  · exact congrArg _ (congrArg Sum.inr (Sum.inr_injective (hp.trans hq.symm)))

/-- Points on one circle of the smoothing of a state are on one circle of the state. -/
theorem circle_eq_of_loopThrough_eq {p q : CodePoint X.toCode}
    (h : loopThrough X s p = loopThrough X s q) :
    Sum.elim (X.toCode.1.dartCircle s) (X.toCode.1.loopCircle s) p =
      Sum.elim (X.toCode.1.dartCircle s) (X.toCode.1.loopCircle s) q := by
  rcases p with ⟨c, i⟩ | l <;> rcases q with ⟨c', i'⟩ | l'
  · have h' := Quotient.exact (congrArg Subtype.val (Sum.inr_injective (Sum.inr_injective h)))
    let Φ : ArcDiagram.SubstEnd (Fin X.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
        (fun _ i => i.elim0) → X.toCode.1.Circle s := fun x => match x with
      | inl (inl q) => q.elim0
      | inl (inr ⟨c, i⟩) => X.toCode.1.dartCircle s (c, i)
      | inr ⟨c, inl i⟩ => X.toCode.1.dartCircle s (c, i)
      | inr ⟨_, inr q⟩ => q.1.elim0
    refine apply_eq_of_curveSetoid _ _ Φ ?_ ?_ h'
    · rintro ((q | ⟨c, i⟩) | ⟨c, i | q⟩)
      · exact q.elim0
      · have hΦ : ∀ x, Φ (inl x) = X.toCode.1.dartCircle s (OrientedTangleDiagram.dartOf x) := by
          rintro (q | ⟨c, i⟩)
          exacts [q.elim0, rfl]
        exact (hΦ _).trans (X.toCode.1.dartCircle_edge s (c, i))
      · refine Eq.trans ?_ (X.toCode.1.dartCircle_smooth s (c, i))
        refine congrArg (X.toCode.1.dartCircle s)
          (Prod.ext (X.toCode.1.smooth_fst s (c, i)).symm ?_)
        exact pair_crossingSmoothing s c i
      · exact q.1.elim0
    · rintro ((q | ⟨c, i⟩) | ⟨c, i | q⟩)
      · exact q.elim0
      · rfl
      · rfl
      · exact q.1.elim0
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · obtain rfl : l = l' := Sum.inl_injective h
    rfl

/-- Every circle of the smoothing of a state runs through a point of the code. -/
theorem loopThrough_surjective (s : X.State) : Function.Surjective (loopThrough X s) := by
  rintro (l | p | ⟨l, hl⟩)
  · exact ⟨inr l, rfl⟩
  · exact p.2.elim0
  · induction l using Quotient.ind with
    | _ x =>
      rcases x with (q | ⟨c, p⟩) | ⟨c, p | q⟩
      · exact q.elim0
      · exact ⟨inl (c, p), rfl⟩
      · exact ⟨inl (c, p), congrArg (fun z => inr (inr z)) (Subtype.ext (Quotient.sound
          (Or.inr (Equiv.Perm.SameCycle.refl _ _))))⟩
      · exact q.1.elim0

/-- A colouring that is constant along the edges and along the arcs of the oriented resolution has
one colour on all points of a piece of a state. -/
theorem colour_eq_of_liesOn {k : CodePoint X.toCode → Bool}
    (hedge : ∀ d, k (inl (X.toCode.1.edge d)) = k (inl d))
    (hsmooth : ∀ d, k (inl (X.toCode.1.smooth (X.toCode.1.orientedState X.toCode.2) d)) = k (inl d))
    {p q : CodePoint X.toCode}
    {a : Piece (X.toCode.1.disorientedSmoothing X.toCode.2 s)}
    (hp : X.toCode.1.LiesOnPiece X.toCode.2 s p a)
    (hq : X.toCode.1.LiesOnPiece X.toCode.2 s q a) : k p = k q :=
  Diagram.PD.apply_eq_of_cutClass_eq k hedge
    (fun c i b _ => by rw [← X.toCode.1.smooth_sideDart]; exact hsmooth _)
    (Diagram.PD.cutClass_eq_of_liesOn (P := fun _ => False) (fun _ h => h.elim) hp hq)

end Export

/-
Colours and components of surfaces between states, read from points.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ColouredSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses
import Canon.Lemmas.ClarkMorrisonWalker.SaddleClass

/-!
# Colours and components of surfaces between states

Colours of the points of the two diagrams that the steps between points keep and that differ at the
two sides of each mark colour a surface between states, and it is connected if these steps, and the
change of side at marks, lead from one point to all others.  A saddle between two states has Euler
characteristic minus the number of crossings at which they differ.

## Main results

* `Diagram.PD.isColouredBy_stateSurface`: a colouring from colours of points.
* `Diagram.PD.subsingleton_component_stateSurface`: connectedness from finitely many steps.
* `Diagram.PD.surjective_lowerComp_stateSurface`, `surjective_upperComp_stateSurface`.
* `Diagram.PD.degree_saddleSurface`.
-/

noncomputable section

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum Relation

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {join : TwoPoint D D' → TwoPoint D D' → Prop}

variable (D o s) in
/-- Colours of points read at the circles and the sides of the marks of a state. -/
def endColour (β : D.Dart ⊕ Fin D.loops → Bool) :
    (D.disorientedSmoothing o s).Circle ⊕ (D.disorientedSmoothing o s).Mark × Bool → Bool
  | inl C => β (D.pieceRep o s (inl C))
  | inr (m, b) => β (inl (D.markDart o s ((D.markEquiv o s).symm m, b)).1)

/-- The point on the other side of the mark at a point. -/
def pointFlip (o : D.Orientation) (o' : D'.Orientation) (s : D.State) (s' : D'.State) :
    TwoPoint D D' → TwoPoint D D'
  | inl (inl d) => if h : D.IsDisorientedAt o s d.1 then
      markPoint (o := o) (o' := o') (s := s) (s' := s') (inl (D.markSide o s ⟨d, h⟩).1)
        (!(D.markSide o s ⟨d, h⟩).2)
    else inl (inl d)
  | inr (inl d) => if h : D'.IsDisorientedAt o' s' d.1 then
      markPoint (o := o) (o' := o') (s := s) (s' := s') (inr (D'.markSide o' s' ⟨d, h⟩).1)
        (!(D'.markSide o' s' ⟨d, h⟩).2)
    else inr (inl d)
  | p => p

variable (h : IsSeamPairing (stateMate mate))

/-- **A colouring from colours of points**: the steps keep them and the two sides of a mark get
opposite ones. -/
theorem isColouredBy_stateSurface (β : D.Dart ⊕ Fin D.loops → Bool)
    (β' : D'.Dart ⊕ Fin D'.loops → Bool)
    (hstep : ∀ p, Sum.elim β β' (D.pointEdge D' p) = Sum.elim β β' p ∧
      Sum.elim β β' (D.pointStop D' o o' s s' p) = Sum.elim β β' p ∧
      Sum.elim β β' (pointSeam mate p) = Sum.elim β β' p)
    (hjoin : ∀ p q, join p q → Sum.elim β β' p = Sum.elim β β' q)
    (hflip : ∀ m : D.StateMark o s ⊕ D'.StateMark o' s',
      Sum.elim β β' (markPoint m false) = !Sum.elim β β' (markPoint m true)) :
    (stateSurface h join).IsColouredBy (endColour D o s β) (endColour D' o' s' β') := by
  let c : Quot (PointStep mate join) → Bool := Quot.lift (Sum.elim β β') (by
    rintro p q (rfl | rfl | rfl | hj)
    exacts [(hstep p).1.symm, (hstep p).2.1.symm, (hstep p).2.2.symm, hjoin p q hj])
  have hside : ∀ m b, c (Quot.mk _ (piecePoint (sidePiece h.seamOf m b))) =
      Sum.elim β β' (markPoint (endKey m) b) := fun m b =>
    congrArg c (mk_piecePoint_sidePiece h join m b)
  refine ⟨⟨fun r => c (pieceClassEquiv h join _ (fun _ _ => Iff.rfl) r),
    fun z => hflip (endKey z.1)⟩, ⟨fun C => rfl, fun m i => ?_⟩, fun C => rfl, fun m i => ?_⟩
  · exact hside (inl m) i
  · exact hside (inr m) i

/-- The component through a point. -/
def pointComponent (p : TwoPoint D D') : (stateSurface h join).Component :=
  (stateSurface h join).compOf ((stateSurface h join).regionOf (pointPiece h p))

/-- Points one step apart are in one component. -/
theorem pointComponent_step {p q : TwoPoint D D'} (hpq : PointStep mate join p q) :
    pointComponent (join := join) h p = pointComponent h q :=
  congrArg (stateSurface h join).compOf (mk_pointPiece_step h join _
    (fun p q _ _ hj ha hb => ⟨p, q, hj, ha, hb⟩) hpq)

/-- The component at a side of a mark is that of the seam there. -/
theorem pointComponent_markPoint (m : D.StateMark o s ⊕ D'.StateMark o' s') (b : Bool) :
    pointComponent (join := join) h (markPoint m b) = (stateSurface h join).seamComp
      (h.seamOf (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') m)) := by
  let n := Sum.map (D.markEquiv o s) (D'.markEquiv o' s') m
  have hn : endKey n = m := by simp [n, endKey, Sum.map_map]
  refine Eq.trans (congrArg (stateSurface h join).compOf (Quot.eqvGen_sound ?_))
    ((stateSurface h join).compOf_side (h.seamOf n) b)
  conv_lhs => rw [← hn]
  exact (eqvGen_pointPiece_markPoint h n b).mono fun _ _ => Or.inl

/-- The two sides of a mark are in one component. -/
theorem pointComponent_flip (p : TwoPoint D D') :
    pointComponent (join := join) h (pointFlip o o' s s' p) = pointComponent h p := by
  rcases p with (d | l) | (d | l)
  · by_cases hd : D.IsDisorientedAt o s d.1
    · simp only [pointFlip]
      rw [dif_pos hd, pointComponent_markPoint,
        ← pointComponent_markPoint h _ (D.markSide o s ⟨d, hd⟩).2]
      simp [markPoint, markDart_markSide]
    · simp only [pointFlip]
      rw [dif_neg hd]
  · rfl
  · by_cases hd : D'.IsDisorientedAt o' s' d.1
    · simp only [pointFlip]
      rw [dif_pos hd, pointComponent_markPoint,
        ← pointComponent_markPoint h _ (D'.markSide o' s' ⟨d, hd⟩).2]
      simp [markPoint, markDart_markSide]
    · simp only [pointFlip]
      rw [dif_neg hd]
  · rfl

/-- Every component is that of a point. -/
theorem surjective_pointComponent :
    Surjective (pointComponent (join := join) h) := by
  refine Quot.ind fun r => ?_
  obtain ⟨p, hp⟩ := Quot.exists_rep (pieceClassEquiv h join _ (fun _ _ => Iff.rfl) r)
  refine ⟨p, congrArg (stateSurface h join).compOf ?_⟩
  exact (pieceClassEquiv h join _ fun _ _ => Iff.rfl).injective
    (((pieceClassEquiv h join _ fun _ _ => Iff.rfl).apply_symm_apply (Quot.mk _ p)).trans hp)

/-- **A surface between states is connected** if a route along steps, joins and changes of side
leads from every point to one. -/
theorem subsingleton_component_stateSurface (step : TwoPoint D D' → TwoPoint D D')
    (base : TwoPoint D D') (n : ℕ)
    (hstep : ∀ p, step p = pointFlip o o' s s' p ∨ step p = p ∨
      EqvGen (PointStep mate join) p (step p))
    (hroute : ∀ p, step^[n] p = base) : Subsingleton (stateSurface h join).Component := by
  have walk : ∀ {p q}, EqvGen (PointStep mate join) p q →
      pointComponent (join := join) h p = pointComponent h q := fun hpq => by
    induction hpq with
    | rel u v huv => exact pointComponent_step h huv
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  have inv : ∀ p, pointComponent (join := join) h (step p) = pointComponent h p := fun p => by
    rcases hstep p with e | e | e
    exacts [(congrArg _ e).trans (pointComponent_flip h p), congrArg _ e, (walk e).symm]
  have key : ∀ k p, pointComponent (join := join) h (step^[k] p) = pointComponent h p := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun p => by rw [Function.iterate_succ_apply', inv, ih]
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := surjective_pointComponent h a
  obtain ⟨q, rfl⟩ := surjective_pointComponent h b
  rw [← key n p, ← key n q, hroute, hroute]

/-- The component of a point of the lower end meets that end. -/
theorem exists_lowerComp_eq (x : D.Dart ⊕ Fin D.loops) :
    ∃ e, (stateSurface h join).lowerComp e = pointComponent h (inl x) := by
  obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := s) x
  rw [pointComponent, pointPiece_eq h (a := inl a) (.inl ha)]
  rcases a with C | y
  · exact ⟨Quot.mk _ (inl C), rfl⟩
  · exact ⟨Quot.mk _ (inr (inl y.1)), ((stateSurface h join).compOf_side _ y.2).symm⟩

/-- The component of a point of the upper end meets that end. -/
theorem exists_upperComp_eq (x : D'.Dart ⊕ Fin D'.loops) :
    ∃ e, (stateSurface h join).upperComp e = pointComponent h (inr x) := by
  obtain ⟨a, ha⟩ := exists_liesOn (o := o') (s := s') x
  rw [pointComponent, pointPiece_eq h (a := inr a) (.inr ha)]
  rcases a with C | y
  · exact ⟨Quot.mk _ (inl C), rfl⟩
  · exact ⟨Quot.mk _ (inr (inl y.1)), ((stateSurface h join).compOf_side _ y.2).symm⟩

/-- Every component meets the lower end if every upper point is joined to a lower one. -/
theorem surjective_lowerComp_stateSurface (hup : ∀ y, ∃ x, join (inl x) (inr y)) :
    Surjective (stateSurface h join).lowerComp := by
  intro c
  obtain ⟨x | y, rfl⟩ := surjective_pointComponent h c
  · exact exists_lowerComp_eq h x
  · obtain ⟨x, hx⟩ := hup y
    rw [← pointComponent_step h (.inr (.inr (.inr hx)))]
    exact exists_lowerComp_eq h x

/-- Every component meets the upper end if every lower point is joined to an upper one. -/
theorem surjective_upperComp_stateSurface (hdown : ∀ x, ∃ y, join (inl x) (inr y)) :
    Surjective (stateSurface h join).upperComp := by
  intro c
  obtain ⟨x | y, rfl⟩ := surjective_pointComponent h c
  · obtain ⟨y, hy⟩ := hdown x
    rw [pointComponent_step h (.inr (.inr (.inr hy)))]
    exact exists_upperComp_eq h y
  · exact exists_upperComp_eq h y

/-- The saddle between two states takes one from the Euler characteristic, and so from the degree,
for each crossing at which they differ. -/
theorem degree_saddleSurface (s u : D.State) :
    (D.saddleSurface o s u).degree = -(Nat.card {c : D.Crossing // s c ≠ u c} : ℤ) := by
  classical
  let Y := D.saddleSurface o s u
  have := Fintype.ofFinite Y.Region
  have h2 : 2 * ∑ r, Y.euler r =
      Nat.card {d : D.Dart // D.IsDisorientedAt o s d.1 ∧ D.IsDisorientedAt o u d.1} := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => two_mul_euler_saddleSurface r,
      ← Nat.cast_sum]
    refine congrArg Nat.cast ?_
    rw [← Nat.card_sigma]
    exact Nat.card_congr ((Equiv.sigmaCongrRight fun r =>
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm).trans
        ((Equiv.sigmaCongrLeft (β := fun C => {d : {d : D.Dart //
          D.IsDisorientedAt o s d.1 ∧ D.IsDisorientedAt o u d.1} //
            D.cutClass o _ (inl d.1) = C}) (D.saddleRegionEquiv o s u)).trans
          (Equiv.sigmaFiberEquiv _)))
  have hcard : Nat.card {d : D.Dart // D.IsDisorientedAt o s d.1 ∧ D.IsDisorientedAt o u d.1} =
      4 * Nat.card {c : D.Crossing // D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c} := by
    rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun c : D.Crossing => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c)),
      Nat.card_prod, show Nat.card (ZMod 4) = 4 from Nat.card_zmod 4, mul_comm]
  have key : ∀ a b x : Bool, ((if a ≠ x then 1 else 0) + if b ≠ x then 1 else 0 : ℤ) =
      2 * (if a ≠ x ∧ b ≠ x then 1 else 0) + if a ≠ b then 1 else 0 := by decide
  have hc := Finset.sum_congr rfl
    (fun c (_ : c ∈ Finset.univ) => key (s c) (u c) (D.orientedState o c))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hc
  have hdots : ∑ᶠ r : Y.Region, (Y.dots r : ℤ) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun _ => rfl
  rw [DisorientedSurface.degree, hdots, mul_zero, sub_zero, DisorientedSurface.eulerChar,
    finsum_eq_sum_of_fintype, DisorientedSurface.natCard_entry]
  show ∑ r, Y.euler r - ((Nat.card {c // D.IsDisorientedAt o s c} +
    Nat.card {c // D.IsDisorientedAt o u c} : ℕ) : ℤ) = _
  rw [hcard] at h2
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, IsDisorientedAt] at h2 ⊢
  push_cast at h2 ⊢
  linarith

end Diagram.PD

end

/-
Diagrams without crossings: their smoothing and their disoriented smoothing are the same circles.
-/
import Canon.BarNatan.Bracket
import Canon.BarNatan.Movie
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.ClarkMorrisonWalker.SaddleClass
import Canon.Lemmas.ClarkMorrisonWalker.SmoothingRenaming
import Canon.Lemmas.ClarkMorrisonWalker.HomologyParts
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# Circles without crossings

The disoriented smoothing of circles without crossings is their smoothing, renamed.

## Main results

* `Export.Circles.sameCircles`, `Export.Circles.cylinder`.
-/

noncomputable section

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export.Circles

variable (n : ℕ)

/-- Circles without crossings, all counterclockwise. -/
abbrev circles : OrientedTangleDiagram [] := OrientedTangleDiagram.circles n fun _ => true

instance (s : (circles n).State) :
    IsEmpty ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s).Source :=
  ⟨fun c => Fin.elim0 c.1⟩

instance (s : (circles n).State) :
    IsEmpty ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s).Sink :=
  ⟨fun c => Fin.elim0 c.1⟩

/-- Every loop of the smoothing is one of the circles. -/
theorem exists_eq_inl (s : (circles n).State) (l : ((circles n).smoothing s).Loop) :
    ∃ i, l = inl i := by
  rcases l with i | ⟨c, -⟩ | ⟨γ, -⟩
  · exact ⟨i, rfl⟩
  · exact Fin.elim0 c
  · induction γ using Quotient.ind with
    | _ z =>
      rcases z with (q | ⟨c, -⟩) | ⟨c, -⟩
      exacts [q.elim0, Fin.elim0 c, Fin.elim0 c]

/-- The circle of the state at a loop of the smoothing. -/
def circleOf (s : (circles n).State) :
    ((circles n).smoothing s).Loop →
      ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s).Circle
  | inl i => ⟨inr i, fun d => Fin.elim0 d.1⟩
  | inr (inl x) => Fin.elim0 x.1
  | inr (inr γ) => ⟨inr (exists_eq_inl n s (inr (inr γ))).choose, fun d => Fin.elim0 d.1⟩

theorem circleOf_bijective (s : (circles n).State) : Function.Bijective (circleOf n s) := by
  refine ⟨fun l l' h => ?_, fun C => ?_⟩
  · obtain ⟨i, rfl⟩ := exists_eq_inl n s l
    obtain ⟨j, rfl⟩ := exists_eq_inl n s l'
    exact congrArg inl (Sum.inr_injective (congrArg Subtype.val h))
  · rcases C with ⟨⟨d, -⟩ | i, hC⟩
    · exact Fin.elim0 d.1
    · exact ⟨inl i, rfl⟩

/-- The renaming of the circles. -/
def sameCircles (s : (circles n).State) :
    SmoothingIso (DisorientedSmoothing.ofCircles ((circles n).smoothing s).Loop)
      ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s) where
  circle := Equiv.ofBijective _ (circleOf_bijective n s)
  source := Equiv.equivOfIsEmpty PEmpty _
  sink := Equiv.equivOfIsEmpty PEmpty _
  interval_source x := x.elim

/-- The annuli over the circles, without seams. -/
def cylinder (s : (circles n).State) :
    DisorientedSurface (DisorientedSmoothing.ofCircles ((circles n).smoothing s).Loop)
      ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s) :=
  (DisorientedSurface.product _).carry (.refl _) (sameCircles n s)

/-- The annuli back. -/
def cylinderBack (s : (circles n).State) :
    DisorientedSurface ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s)
      (DisorientedSmoothing.ofCircles ((circles n).smoothing s).Loop) :=
  (DisorientedSurface.product _).carry (sameCircles n s) (.refl _)

/-- The annuli have degree zero. -/
theorem degree_cylinder (s : (circles n).State) :
    (cylinder n s).degree = 0 ∧ (cylinderBack n s).degree = 0 :=
  ⟨(DisorientedSurface.degree_carry _ _ _).trans (DisorientedSurface.degree_product _),
    (DisorientedSurface.degree_carry _ _ _).trans (DisorientedSurface.degree_product _)⟩

/-- The annuli as an isomorphism. -/
def iso {R : Type} [CommRing R] {ω : Rˣ} (s : (circles n).State) :
    (DisCob.of (DisorientedSmoothing.ofCircles ((circles n).smoothing s).Loop) : DisCob R ω) ≅
      DisCob.of ((circles n).toCode.1.disorientedSmoothing (circles n).toCode.2 s) :=
  DisCob.smoothingIso (sameCircles n s)

/-- Without crossings the cube has no edges. -/
theorem not_isCubeEdge (s t : (circles n).State) : ¬ IsCubeEdge s t := fun h => by
  have e : Subsingleton (circles n).State := ⟨fun a b => funext fun c => Fin.elim0 c⟩
  have := h.2
  rw [Subsingleton.elim t s] at this
  omega

/-- The disoriented cube has none either. -/
theorem edgeMap_eq_zero {R : Type} [CommRing R] {ω : Rˣ} (s t : (circles n).State) :
    (circles n).toCode.1.edgeMap (circles n).toCode.2 R ω s t = 0 :=
  Finset.sum_eq_zero fun c _ => Fin.elim0 c

/-- The point chosen on a circle is that circle. -/
theorem pieceRep_circleOf (s : (circles n).State) (i : Fin n) :
    (circles n).toCode.1.pieceRep (circles n).toCode.2 s (inl (circleOf n s (inl i))) = inr i := by
  have h := (circles n).toCode.1.liesOn_pieceRep (o := (circles n).toCode.2) (s := s)
    (inl (circleOf n s (inl i)))
  revert h
  generalize (circles n).toCode.1.pieceRep (circles n).toCode.2 s (inl (circleOf n s (inl i))) = p
  rcases p with d | j
  · exact Fin.elim0 d.1
  · intro h
    exact congrArg inr (Sum.inr_injective h)

end Export.Circles

end

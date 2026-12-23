/-
Tests for movies of tangle diagrams.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.TangleMovie
import Canon.Lemmas.BarNatan.MovieMapDegree

/-!
# Tests for movies of tangle diagrams

Between diagrams without ends these are the movies of link diagrams, with the same steps.  With
ends, a saddle between two arcs and two arcs is an example, and changing a crossing is no step.
-/

namespace BarNatan.TangleMovieSanity

open MovieSanity (alone noPieces solo localStep_numNegative numNegative_eq_of_isRelabelling
  isRelabelling_refl exists_isRelabelling_iff_iso)
open OrientedTangleDiagram (kink flat turnback)

/-! ### Movies of link diagrams -/

/-- **Between diagrams without ends the steps are those of movies of link diagrams.** -/
theorem bijective_toTangle_step (X Y : OrientedTangleDiagram []) :
    Function.Bijective (MovieStep.toTangle : MovieStep X Y → TangleStep X Y) := by
  refine ⟨fun σ τ h => ?_, fun σ => ?_⟩
  · let inv : ∀ {X Y : OrientedTangleDiagram []}, TangleStep X Y → MovieStep X Y := fun
      | .act D σ T J ν hJ J' ν' hJ' => .act D σ T J ν hJ J' ν' hJ'
      | .relabel e r π h => .relabel e r π h
    have hinv : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y), inv σ.toTangle = σ := by
      intro X Y σ
      cases σ <;> rfl
    rw [← hinv σ, h, hinv]
  · cases σ with
    | act D σ T J ν hJ J' ν' hJ' => exact ⟨.act D σ T J ν hJ J' ν' hJ', rfl⟩
    | relabel e r π h => exact ⟨.relabel e r π h, rfl⟩

/-- **Between diagrams without ends the movies are those of link diagrams.** -/
theorem bijective_toTangle (X Y : OrientedTangleDiagram []) :
    Function.Bijective (Movie.toTangle : Movie X Y → TangleMovie X Y) := by
  let := movieQuiver
  constructor
  · intro m m' h
    induction m with
    | nil =>
      cases m' with
      | nil => rfl
      | cons m' σ' => cases h
    | cons m σ ih =>
      cases m' with
      | nil => cases h
      | cons m' σ' =>
        change @Quiver.Path.cons _ (tangleMovieQuiver []) _ _ _ (Movie.toTangle m) σ.toTangle =
          @Quiver.Path.cons _ (tangleMovieQuiver []) _ _ _ (Movie.toTangle m') σ'.toTangle at h
        injection h with h0 _ h1 h2
        subst h0
        obtain rfl := ih (eq_of_heq h1)
        obtain rfl := (bijective_toTangle_step _ _).1 (eq_of_heq h2)
        rfl
  · intro m
    let := tangleMovieQuiver []
    induction m with
    | nil => exact ⟨Movie.nil X, rfl⟩
    | cons m σ ih =>
      obtain ⟨m, rfl⟩ := ih
      obtain ⟨σ, rfl⟩ := (bijective_toTangle_step _ _).2 σ
      exact ⟨m.snoc σ, rfl⟩

attribute [local instance] tangleMovieQuiver

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

/-! ### What a step changes -/

/-- The records of one diagram are joined by a step, and so is a record to itself: an idle frame. -/
theorem nonempty_step_of_iso : (X.Iso Y → Nonempty (TangleStep X Y)) ∧
    Nonempty (TangleStep X X) := by
  refine ⟨fun h => ?_, ⟨.relabel _ _ _ (isRelabelling_refl X)⟩⟩
  obtain ⟨e, r, π, h⟩ := (exists_isRelabelling_iff_iso X Y).2 h
  exact ⟨.relabel e r π h⟩

/-- The negative crossings of a composite diagram are those of its pieces. -/
theorem numNegative_composite {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
    (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) :
    (D.composite T J ν hJ).numNegative = ∑ i, (T i).numNegative := by
  unfold OrientedTangleDiagram.numNegative
  simp only [Finset.card_filter]
  rw [← Fintype.sum_sigma' (fun i (j : Fin (T i).numCrossings) =>
    if (T i).sign j = -1 then 1 else 0)]
  exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun c => rfl

/-- **No step changes a crossing**: a step that keeps the number of crossings keeps the number of
negative crossings. -/
theorem numNegative_eq_of_step (σ : TangleStep X Y) (h : X.numCrossings = Y.numCrossings) :
    X.numNegative = Y.numNegative := by
  cases σ with
  | act D σ T J ν hJ J' ν' hJ' =>
    have h1 := h.symm.trans (Fin.sum_univ_succ fun j => (withActive _ T j).numCrossings)
    have h2 := (Fin.sum_univ_succ fun j => (withActive _ T j).numCrossings).symm.trans h1
    rw [numNegative_composite, numNegative_composite, Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact congrArg (· + _) (localStep_numNegative σ (Nat.add_right_cancel h2.symm))
  | relabel e r π h' => exact numNegative_eq_of_isRelabelling h'

/-- No step leads from a strand with a curl to the strand with the other passage on top. -/
theorem isEmpty_step_kink (a : Bool) : IsEmpty (TangleStep (kink true a) (kink false a)) :=
  ⟨fun σ => absurd (numNegative_eq_of_step σ rfl) (by cases a <;> decide)⟩

/-! ### The degree -/

/-- Movies are played one after the other, and their degrees add up. -/
theorem degree_comp (m : TangleMovie X Y) (m' : TangleMovie Y Z) :
    TangleMovie.degree (m.comp m') = m.degree + m'.degree := by
  induction m' with
  | nil => exact (add_zero m.degree).symm
  | cons m' σ ih =>
    cases σ with
    | act D σ T J ν hJ J' ν' hJ' =>
      change TangleMovie.degree (m.comp m') + _ = m.degree + (TangleMovie.degree m' + _)
      rw [ih, add_assoc]
    | relabel e r π h => exact ih

/-- For a movie of link diagrams the degree is the sum of the Euler characteristics of its
interactions. -/
theorem degree_toTangle {X Y : OrientedTangleDiagram []} (M : Movie X Y) :
    M.toTangle.degree = M.eulerDegree := by
  let := movieQuiver
  induction M with
  | nil => rfl
  | cons M σ ih =>
    cases σ with
    | act D σ T J ν hJ J' ν' hJ' =>
      change TangleMovie.degree (Movie.toTangle M) + _ = Movie.eulerDegree M + _
      rw [ih]
      cases σ <;> rfl
    | relabel e r π h => exact ih.trans (add_zero _).symm

/-! ### A saddle between diagrams with four ends -/

/-- The radial arcs of a disk with one hole: the end `q` of the disk is joined to the marked point
`q` of the hole. -/
def spokes (s : List Bool) : ArcEnd (Fin (0 + 1)) (fun j => (alone s j).length) s.length →
    ArcEnd (Fin (0 + 1)) (fun j => (alone s j).length) s.length
  | Sum.inl q => Sum.inr ⟨0, q⟩
  | Sum.inr ⟨⟨0, _⟩, p⟩ => Sum.inl p
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions between the radial arcs: that at the end `q` of the disk is `f q`, and that at the
marked point `p` of the hole is `g p`. -/
def sectors (s : List Bool) {n : ℕ} (f g : Fin s.length → Fin n) :
    ArcEnd (Fin (0 + 1)) (fun j => (alone s j).length) s.length → Fin n
  | Sum.inl q => f q
  | Sum.inr ⟨⟨0, _⟩, p⟩ => g p
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The disk with four ends and one hole in which the end `q` is joined to the marked point `q` of
the hole. -/
def wheel (a : Bool) : OrientedPlanarArcCode (Fin (0 + 1)) (alone [a, !a, a, !a]) [a, !a, a, !a] :=
  .mk (.mk { pair := spokes [a, !a, a, !a]
             pair_pair := by cases a <;> decide
             pair_ne := by cases a <;> decide
             loops := 0 } 4 (sectors [a, !a, a, !a] ![0, 1, 2, 3] ![3, 0, 1, 2]) (fun _ => 3)
    Fin.elim0) Fin.elim0 fun l => l.elim0

/-- The regions of the wheel with the diagram `L` in its hole: those of `L`, the sector `q` being
part of the region at the end `q`. -/
def wheelRegion (a : Bool) (L : OrientedTangleDiagram [a, !a, a, !a]) :
    (wheel a).PieceRegion (solo L) → Fin L.regions
  | Sum.inl r => L.region (Sum.inl (r : Fin 4))
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024

/-- This is how the regions are glued, for both pictures of a saddle. -/
theorem isRegionGluing_wheelRegion (a : Bool) :
    (wheel a).IsRegionGluing (solo (flat a)) (wheelRegion a (flat a)) ∧
    (wheel a).IsRegionGluing (solo (turnback a)) (wheelRegion a (turnback a)) := by
  unfold OrientedPlanarArcCode.IsRegionGluing
  cases a <;> decide +kernel

/-- The diagram `L` in the wheel. -/
noncomputable abbrev onWheel (a : Bool) (L : OrientedTangleDiagram [a, !a, a, !a])
    (h : (wheel a).IsRegionGluing (solo L) (wheelRegion a L)) :
    OrientedTangleDiagram [a, !a, a, !a] :=
  (wheel a).composite (solo L) (wheelRegion a L) (Fintype.equivFin _).symm h

/-- Both pictures of a saddle, in the wheel, have no closed curve. -/
theorem loops_onWheel (a : Bool) :
    (onWheel a (flat a) (isRegionGluing_wheelRegion a).1).arcs.loops = 0 ∧
    (onWheel a (turnback a) (isRegionGluing_wheelRegion a).2).arcs.loops = 0 := by
  constructor <;>
  · change 0 + _ + Fintype.card _ = 0
    cases a <;> decide +kernel

/-- Both pictures of a saddle, in the wheel, are these pictures again. -/
theorem isRelabelling_onWheel (a : Bool) :
    (flat a).IsRelabelling (onWheel a (flat a) (isRegionGluing_wheelRegion a).1)
      (finCongr rfl) (fun _ => 0) (finCongr (loops_onWheel a).1.symm) ∧
    (onWheel a (turnback a) (isRegionGluing_wheelRegion a).2).IsRelabelling (turnback a)
      (finCongr rfl) (fun _ => 0) (finCongr (loops_onWheel a).2) := by
  refine ⟨⟨?_, fun c => c.elim0, ?_, Equiv.refl _, ?_, ?_, fun l => l.elim0, fun l => l.elim0⟩,
    ⟨?_, fun c => c.elim0, ?_, Equiv.refl _, ?_, ?_, fun l => ((loops_onWheel a).2 ▸ l).elim0,
      fun l => ((loops_onWheel a).2 ▸ l).elim0⟩⟩ <;>
  · cases a <;> decide +kernel

/-- **A saddle between tangle diagrams with four ends**, as a movie from the two parallel arcs to the
two arcs that turn back: the interaction takes place in the hole of the wheel. -/
noncomputable def saddleMovie (a : Bool) : TangleMovie (flat a) (turnback a) :=
  (((TangleMovie.nil (flat a)).snoc (.relabel _ _ _ (isRelabelling_onWheel a).1)).snoc
    (.act (wheel a) (.saddle a) noPieces _ _ (isRegionGluing_wheelRegion a).1 _ _
      (isRegionGluing_wheelRegion a).2)).snoc (.relabel _ _ _ (isRelabelling_onWheel a).2)

/-- Its surface is a disk with four vertical edges, of Euler characteristic `1`, from which half the
number of the ends is subtracted. -/
theorem degree_saddleMovie (a : Bool) : (saddleMovie a).degree = 1 - 4 / 2 := rfl

end BarNatan.TangleMovieSanity

/-
A ring that has passed through another ring is not where it was.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.Lemmas.BarNatan.RingThroughRing.Circles
import Canon.Lemmas.BarNatan.RingThroughRing.Marks
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# A ring passes through a ring

The movie in which a small ring passes through a large one does not present the same cobordism as
the movie in which nothing happens.  An angle about the large ring is followed along the surface,
from the upward rays of the small ring, when it leaves the large one over it, to its downward rays,
when it comes back under it.  At the end these rays have the integer that the upward rays had at the
beginning, and not their own.

## Main results

* `AdditionalLemmas.toTangle_injective`: movies of link diagrams among movies of tangle diagrams.
* `AdditionalLemmas.Rings.not_areIsotopic`.
-/

open BarNatan Knot Set
open scoped Manifold

set_option synthInstance.maxSize 1024

noncomputable section

namespace AdditionalLemmas

/-- A step of a movie of tangle diagrams without ends as a step of a movie of link diagrams. -/
def ofTangleStep {X Y : OrientedTangleDiagram []} : TangleStep X Y → BarNatan.MovieStep X Y
  | .act D σ T J ν hJ J' ν' hJ' => .act D σ T J ν hJ J' ν' hJ'
  | .relabel e r π h => .relabel e r π h

theorem ofTangleStep_toTangle {X Y : OrientedTangleDiagram []} (σ : BarNatan.MovieStep X Y) :
    ofTangleStep σ.toTangle = σ := by
  cases σ <;> rfl

/-- A movie of tangle diagrams without ends as a movie of link diagrams. -/
def ofTangle {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []},
    TangleMovie X Y → BarNatan.Movie X Y
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _ => .nil _
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ _ _ m σ => (ofTangle m).snoc (ofTangleStep σ)

theorem ofTangle_toTangle {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []}
    (m : BarNatan.Movie X Y), ofTangle m.toTangle = m
  | _, @Quiver.Path.nil _ BarNatan.movieQuiver _ => rfl
  | _, @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _ m σ => by
    rw [BarNatan.Movie.toTangle, ofTangle, ofTangle_toTangle m, ofTangleStep_toTangle]

/-- **Movies of link diagrams** are known from the movies of tangle diagrams that they give. -/
theorem toTangle_injective {X Y : OrientedTangleDiagram []} :
    Function.Injective (BarNatan.Movie.toTangle : BarNatan.Movie X Y → TangleMovie X Y) :=
  Function.LeftInverse.injective ofTangle_toTangle

namespace Rings

theorem isHighest_apart {a c : Bool} {o : Fin 3} (G : Frame (apart a c o).toCode) (ε : ℝ)
    (i : Fin G.n) : IsHighest ε G.link i :=
  isHighest_of_isEmpty G (numCrossings_apart a c o) ε i

variable {F : Frame (apart false false 0).toCode} {S : LinkCobordism F.link F.link}

/-- A surface that shows how a ring passes through a ring is not isotopic to the product of the two
rings with an interval. -/
theorem not_isotopicB (hF : (apart false false 0).IsPlaneRecord F)
    (h : IsShownIn through F F S.carrier 0 1) : ¬ S.IsotopicB (LinkCobordism.cylinder F.link) := by
  intro hS
  obtain ⟨D', hD'⟩ := exists_angle_of_isPlaneRecord hF (numCrossings_apart _ _ _)
    (ring_ne zero_ne_one) (eq_ring_or zero_ne_one) inner
  obtain ⟨D, hD⟩ := Angle.exists_of_isotopicB hS D'
  obtain ⟨G₇, t₇, -, h, h₈⟩ := h.exists_last
  obtain ⟨G₆, t₆, -, h, h₇⟩ := h.exists_last
  obtain ⟨G₅, t₅, -, h, h₆⟩ := h.exists_last
  obtain ⟨G₄, t₄, -, h, h₅⟩ := h.exists_last
  obtain ⟨G₃, t₃, hG₃, h, h₄⟩ := h.exists_last
  obtain ⟨G₂, t₂, -, h, h₃⟩ := h.exists_last
  obtain ⟨G₁, t₁, -, h₁, h₂⟩ := h.exists_last
  -- the small ring leaves the large one
  have k₀ : D.Holds 1 1 0 F (.inr (ring _ _ _ 0)) :=
    ⟨⟨fun θ => ((hD 0 (.inl le_rfl)).1 _).2.2 ((hD' 0).1.1 θ),
      fun j hj θ => ((hD 0 (.inl le_rfl)).1 _).1.2 ((hD' 0).1.2 j hj θ)⟩,
      isHighest_apart F _ _,
      fun θ => ((hD 0 (.inl le_rfl)).2 _ _ _).2 ((hD' 0).2 θ).1⟩
  have k₁ := k₀.move (by simp) h₁ rfl follows_cross.1 (.inl (numCrossings_apart _ _ _))
    isHighest_crossed.1
  have k₂ := k₁.relabel (by simp) h₂ rfl follows_turn.1
  have k₃ := k₂.move (by simp) h₃ rfl follows_separate.1 (.inr (numCrossings_apart _ _ _)) fun G =>
    isHighest_apart G _ _
  -- it comes back
  have k₄ := (k₃.neg h₄.isLevel hG₃ (numCrossings_apart _ _ _) (ring_ne zero_ne_one)
    (eq_ring_or zero_ne_one) outer).relabel (by simp) h₄ rfl follows_exchange.1
  have k₅ := k₄.move (by simp) h₅ rfl follows_cross.2 (.inl (numCrossings_apart _ _ _)) fun G =>
    (isHighest_crossed.2.1 G).2
  have k₆ := k₅.relabel (by simp) h₆ rfl follows_turn.2
  have k₇ := k₆.move (by simp) h₇ rfl follows_separate.2 (.inr (numCrossings_apart _ _ _)) fun G =>
    isHighest_apart G _ _
  have k₈ := k₇.relabel (by simp) h₈ rfl follows_exchange.2
  exact one_ne_zero ((k₈.endsAt 0).unique (((hD 1 (.inr le_rfl)).2 _ _ _).2 ((hD' 1).2 0).2))

/-- **A ring that passes through a ring** is not the same cobordism as two rings that stay where
they are. -/
theorem not_areIsotopic : ¬ through.toTangle.AreIsotopic (TangleMovie.nil _) := by
  intro h
  generalize hm : through.toTangle = M at h
  generalize hn : TangleMovie.nil (apart false false 0) = N at h
  cases h with
  | @mk _ _ M M' F₀ F₁ S S' J J' h h' hS hX hY hJ hJ' =>
    obtain rfl := toTangle_injective hm
    obtain rfl : BarNatan.Movie.nil _ = M' := toTangle_injective hn
    obtain ⟨-, rfl, hcyl⟩ := (Knot.Movie.represents_nil _ _ _ _).1 h'
    obtain ⟨T, hT, hcut⟩ := h
    exact not_isotopicB hX (S := T) ⟨J, T, hcut, hJ, fun t _ x => by simp⟩
      (FurtherTheory.isotopicB_compose hT.symm (FurtherTheory.isotopicB_compose hS hcyl))

end Rings

end AdditionalLemmas

end

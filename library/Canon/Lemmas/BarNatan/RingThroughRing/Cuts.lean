/-
A surface that is cut into the pieces of a movie, one step after the other.
-/
import Canon.Lemmas.BarNatan.PlaneFrames
import Canon.Lemmas.BarNatan.RingThroughRing.Steps

/-!
# The steps of a movie as parts of a surface

A surface that is cut into the pieces of a movie of plane diagrams contains the pieces of the steps
between consecutive heights.  So a component that is followed through the movie can be followed from
step to step.

## Main definitions and results

* `AdditionalLemmas.IsShownIn`: a movie is shown by the part of a surface between two heights.
* `AdditionalLemmas.IsShownIn.exists_last`: its last step.
* `AdditionalLemmas.Angle.Holds.relabel`, `AdditionalLemmas.Angle.Holds.move`: one step.
-/

open BarNatan Knot

noncomputable section

namespace AdditionalLemmas

variable {W X Y Z : OrientedTangleDiagram []} {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {s₀ s₁ : ℝ}

/-- The part of the surface `C` between the heights `s₀` and `s₁` is cut into the pieces of the
movie `m`, at frames that show the plane diagrams of `m`. -/
def IsShownIn (m : BarNatan.Movie X Y) (F : Frame X.toCode) (G : Frame Y.toCode)
    (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (s₀ s₁ : ℝ) : Prop :=
  ∃ J S, m.toKnot.IsCutExactly F J G S ∧ m.HasPlaneFrames J ∧ IsPart S C s₀ s₁

/-- A movie whose last step is taken off. -/
theorem IsShownIn.exists_last {F : Frame W.toCode} {H : Frame Z.toCode} {m : BarNatan.Movie W X}
    {σ' : BarNatan.MovieStep X Y} {σ : BarNatan.MovieStep Y Z}
    (h : IsShownIn ((m.snoc σ').snoc σ) F H C s₀ s₁) :
    ∃ (G : Frame Y.toCode) (t : ℝ), Y.IsPlaneRecord G ∧ IsShownIn (m.snoc σ') F G C s₀ t ∧
      IsShownIn ((BarNatan.Movie.nil Y).snoc σ) G H C t s₁ := by
  obtain ⟨J, _, h, hJ, hC⟩ := h
  simp only [BarNatan.Movie.toKnot, Knot.Movie.IsCutExactly] at h
  obtain ⟨J', G, S, E, rfl, hcut, hE, rfl⟩ := h
  obtain ⟨J'', G', hJJ, hG, hJ'⟩ := (BarNatan.Movie.hasPlaneFrames_snoc_snoc _ _ _).1 hJ
  obtain ⟨rfl, hGG⟩ := List.append_inj' hJJ rfl
  obtain rfl : G = G' := by simpa using hGG
  refine ⟨G, _, hG, ⟨J', S, hcut, hJ', hC.left⟩, [], E, ?_,
    (BarNatan.Movie.hasPlaneFrames_single σ).2 rfl, hC.right⟩
  simp only [BarNatan.Movie.toKnot, Knot.Movie.IsCutExactly]
  exact ⟨trivial, hE⟩

/-- A movie of one step. -/
theorem IsShownIn.exists_isPiece {F : Frame X.toCode} {G : Frame Y.toCode}
    {σ : BarNatan.MovieStep X Y} (h : IsShownIn ((BarNatan.Movie.nil X).snoc σ) F G C s₀ s₁) :
    ∃ E, σ.toKnot.IsPiece F G E ∧ IsPart E C s₀ s₁ := by
  obtain ⟨J, E, h, -, hC⟩ := h
  simp only [BarNatan.Movie.toKnot, Knot.Movie.IsCutExactly] at h
  exact ⟨E, h.2, hC⟩

namespace Angle.Holds

variable {D : Angle C} {ε k : ℝ} {F : Frame X.toCode} {G : Frame Y.toCode}
  {σ : BarNatan.MovieStep X Y} {m : Mark X.toCode} {m' : Mark Y.toCode}

/-- A relabelling does not change the integer. -/
theorem relabel (h : D.Holds ε k s₀ F m) (hε : |ε| = 1)
    (hs : IsShownIn ((BarNatan.Movie.nil X).snoc σ) F G C s₀ s₁) (hk : σ.toKnot.kind = .isotopy)
    (hm : Follows σ.toKnot m m') : D.Holds ε k s₁ G m' := by
  obtain ⟨E, hE, hC⟩ := hs.exists_isPiece
  exact h.isotopyPiece hε hC hE hk hm

/-- A Reidemeister move to or from a diagram without crossings does not change the integer. -/
theorem move (h : D.Holds ε k s₀ F m) (hε : |ε| = 1)
    (hs : IsShownIn ((BarNatan.Movie.nil X).snoc σ) F G C s₀ s₁)
    (hk : σ.toKnot.kind = .reidemeister) (hm : Follows σ.toKnot m m')
    (h0 : X.numCrossings = 0 ∨ Y.numCrossings = 0)
    (h1 : ∀ G : Frame Y.toCode, IsHighest ε G.link (component G m')) : D.Holds ε k s₁ G m' := by
  obtain ⟨E, hE, hC⟩ := hs.exists_isPiece
  exact h.reidemeisterPiece hε hC hE hk hm h0 h1

end Angle.Holds

end AdditionalLemmas

end

/-
A chart along the arc on which a pair of basepoints is to be split off.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.BP.WithLower

/-!
# Frames for splitting off a pair of basepoints

To split a basepoint and two further points off a diagram as a free stabilisation, the diagram is
first put into a position described by a chart along a segment: the basepoint is at the origin,
its partner in the lower piece at `-1`, and one upper circle crosses the segment at `-1 / 2`.
The moves used for this are isotopies, handleslides and diffeomorphisms.

## Main definitions

* `FloerAnalysis.BP.HasPointEach γ Z`: each piece off the circles `γ` holds one point of `Z`.
* `FloerAnalysis.BP.PlainStep`: a move that is no stabilisation and no destabilisation.
* `FloerAnalysis.BP.IsPairFrame D Z i u w Φ O`: the position.
-/

open Set Filter Topology Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- Each component off the circles `γ` holds exactly one point of `Z`. -/
def HasPointEach {X : Type*} [TopologicalSpace X] {n : ℕ} (γ : Fin n → Circle → X) (Z : Set X) :
    Prop :=
  ∀ q ∉ ⋃ i, range (γ i), ∃! x, x ∈ Z ∧ x ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ q

/-- A move between diagrams with further points that keeps the surface and the number of
circles: a diffeomorphism, an isotopy or a handleslide. -/
def PlainStep (P Q : Σ E : PointedDiagram, Set E.Surface) : Prop :=
  PointedDiagram.AreDiffeomorphic P.1 P.2 Q.1 Q.2 ∨ PointedDiagram.IsIsotopic P.1 P.2 Q.1 Q.2 ∨
    PointedDiagram.IsHandleslide P.1 P.2 Q.1 Q.2

variable {P Q : Σ E : PointedDiagram, Set E.Surface}

/-- A plain step is a move. -/
theorem PlainStep.moveStep (h : PlainStep P Q) : MoveStep P Q :=
  h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)

/-- Handleslides are plain steps. -/
theorem plainSteps_of_slideSteps (h : ReflTransGen SlideStep P Q) : ReflTransGen PlainStep P Q :=
  ReflTransGen.mono (fun _ _ h => Or.inr (Or.inr h)) _ _ h

/-- Exchanging the two families keeps plain steps. -/
theorem PlainStep.swap (h : PlainStep P Q) : PlainStep ⟨swap P.1, P.2⟩ ⟨swap Q.1, Q.2⟩ := by
  rcases h with ⟨e, ⟨ho, hl, hu, hw⟩, hz⟩ | ⟨e, hw, hz, hl, hu⟩ | h
  · exact Or.inl ⟨e, ⟨ho, hu, hl, hw⟩, hz⟩
  · exact Or.inr (Or.inl ⟨e, hw, hz, hu, hl⟩)
  · exact Or.inr (Or.inr (isHandleslide_swap h))

/-- Exchanging the two families keeps chains of plain steps. -/
theorem plainSteps_swap (h : ReflTransGen PlainStep P Q) :
    ReflTransGen PlainStep ⟨swap P.1, P.2⟩ ⟨swap Q.1, Q.2⟩ :=
  h.lift (fun P => (⟨swap P.1, P.2⟩ : Σ E : PointedDiagram, Set E.Surface)) fun _ _ => .swap

/-- The chart `Φ` on `O` shows the further point `u` at `-1` and the basepoint `w` at the
origin, on a segment from `-1` to `1` that holds no further marked point, misses the lower circles,
meets the upper circles transversely and, to the right of `-1 / 2`, not at all; near `-1 / 2`
the upper circle `i` is the vertical line. -/
structure IsPairFrame (D : PointedDiagram) (Z : Set D.Surface) (i : Fin D.d)
    (u w : D.Surface) (Φ : ℂ → D.Surface) (O : Set ℂ) : Prop where
  isDisc : IsDisc Φ O
  mem : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ O
  left : Φ (-1) = u
  centre : Φ 0 = w
  lower_notMem : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∉ ⋃ l, range (D.lower l)
  upper_notMem : ∀ x ∈ Ioc (-(1 / 2) : ℝ) 1, Φ x ∉ ⋃ l, range (D.upper l)
  marked : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ range D.w ∪ Z → x = -1 ∨ x = 0
  cross : ∀ᶠ z in 𝓝 (-(1 / 2) : ℂ), Φ z ∈ range (D.upper i) ↔ z.re = -(1 / 2)
  only_cross : ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ range (D.upper i) → x = -(1 / 2)
  transverse : ∀ l s, ∀ x ∈ Icc (-1 : ℝ) 1, D.upper l s = Φ x →
    signedArea (HeegaardFloer.velocity (D.upper l) s)
      (curveVelocity (fun t : ℝ => Φ t) x) ≠ 0

end FloerAnalysis.BP

end

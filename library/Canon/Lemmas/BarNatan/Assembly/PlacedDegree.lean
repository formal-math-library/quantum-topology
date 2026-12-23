/-
The degree of a movie of tangle diagrams placed into a larger diagram.
-/
import Canon.Lemmas.BarNatan.Assembly.RelabellingMovie
import Canon.Lemmas.BarNatan.Ends.Movie

/-!
# The degree of a movie inside larger diagrams

The degrees of cobordisms are additive when they are placed side by side, and so a movie does not
change its degree when it is placed into a larger diagram.

## Main results

* `BarNatan.TangleContext.IsPlaced.degree_eq`: the degree of a placed movie.
-/

namespace BarNatan

/-- The Euler characteristic of a step depends only on the elementary string interaction. -/
theorem TangleStep.eulerDegree_eq {s s' : List Bool} {X Y : OrientedTangleDiagram s}
    {X' Y' : OrientedTangleDiagram s'} {t : TangleStep X Y} {t' : TangleStep X' Y'}
    (h : t.interaction = t'.interaction) : t.eulerDegree = t'.eulerDegree := by
  cases t <;> cases t' <;> cases h <;> rfl

/-- **The degree of a movie** does not change when it is placed into a larger diagram. -/
theorem TangleContext.IsPlaced.degree_eq {s s' : List Bool} {E : TangleContext s s'}
    {X Y : OrientedTangleDiagram s} {m : TangleMovie X Y} {M : TangleMovie (E.fill X) (E.fill Y)}
    (h : E.IsPlaced m M) : M.degree = m.degree := by
  induction h with
  | nil => rfl
  | snoc _ t ρ τ ρ' h₁ h₂ h₃ _ ih =>
    have h0 : ∀ {A B : OrientedTangleDiagram s'} {t : TangleStep A B}, t.interaction = none →
        t.eulerDegree = 0 := fun {A B} t ht => by
      cases t with
      | act => cases ht
      | relabel => rfl
    simp only [TangleMovie.degree_snoc, h0 h₁, h0 h₃, TangleStep.eulerDegree_eq h₂.1, ih, add_zero]

end BarNatan

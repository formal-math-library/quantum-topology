import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Lemmas.DiscEmbedding.Grope.StoreyTrim

/-!
# Storeys with null caps

The state of the tower construction on framed circles over a closed set `X`: a high storey in
the rest of the interior whose caps have double point loops which die there off the body of the
storey. Everything above is built from it.

## Main definitions

* `DiscEmbedding.HasNullCaps`: the state.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The framed circles `C` carry over `X` a storey of height at least `6` whose caps have double
point loops null-homotopic in the interior off `X` and the body of the storey. -/
def HasNullCaps (J : ModelWithCorners ℝ EM HM) (X : Set M) {κ : Type u} (C : κ → ℂ × ℂ → M) :
    Prop :=
  ∃ (n : ℕ) (P : Set (Σ ι : Type u, PlumbedDiscs J M ι)) (S : Set M), 6 ≤ n ∧
    IsStorey J X C n P S ∧
      ∀ d ∈ P, d.2.HasNullDoubleLoops ((J.interior M \ X) \ storeyBody P S)

end DiscEmbedding

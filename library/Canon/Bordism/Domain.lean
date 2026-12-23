/-
Bordisms realised as closed domains of oriented manifolds.
-/
import Canon.Bordism.Ends
import Canon.Manifold.Orientation

/-!
# Domains

## Main definitions

* `BordismB.IsDomain o W ι`: `ι` realises the bordism `W` as a closed domain of an oriented
  manifold.
-/

open scoped Manifold ContDiff

namespace BordismB

/-- The map `ι` realises the bordism `W` as a closed domain of the manifold `X` oriented by `o`:
it is injective and smooth, a map into `W` is smooth at a point as soon as its composite with `ι`
is, and `ι` preserves orientation. -/
def IsDomain {m : ℕ} {M N : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] (o : Manifold.Orientation I X) (W : BordismB M N)
    (ι : W.carrier → X) : Prop :=
  Function.Injective ι ∧ ContMDiff (𝓡∂ (m + 1)) I ∞ ι ∧
    (∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
      (J : ModelWithCorners ℝ E' H') {S : Type} [TopologicalSpace S] [ChartedSpace H' S]
      (f : S → W.carrier) (s : S),
      ContMDiffAt J I ∞ (ι ∘ f) s → ContMDiffAt J (𝓡∂ (m + 1)) ∞ f s) ∧
    W.orientation.Preserves o ι

end BordismB

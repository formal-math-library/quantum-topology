import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The smooth structure of the extended simplex

The extended `l`-simplex `∆̄^l` is the affine hyperplane `{t ∈ ℝ^{l+1} | ∑ tᵢ = 1}`, a smooth
manifold for the smooth structure that it has as a subset of `ℝ^{l+1}`. This file gives that
structure without choosing coordinates, as the set of all charts of the hyperplane that are
diffeomorphisms in the sense of smooth maps between subsets of Euclidean spaces.

## Main definitions

* `ExtendedSimplex.smoothAtlas l`: the charts of `∆̄^l`.
-/

open scoped ContDiff

/-- The smooth structure of the extended `l`-simplex `∆̄^l = {t ∈ ℝ^{l+1} | ∑ tᵢ = 1}` that it
inherits from `ℝ^{l+1}`, as the set of its charts. A chart is a homeomorphism `e` from an open
subset of the hyperplane onto an open subset of `ℝ^l` that is a diffeomorphism of subsets of
Euclidean spaces: its inverse, followed by the inclusion into `ℝ^{l+1}`, is smooth on the target
of `e`, and `e` is on its source the restriction of a smooth map `g` defined on an open subset `U`
of `ℝ^{l+1}`.

Convention: a smooth manifold is a space with its maximal smooth atlas; `∆̄^l` is the subspace `{t | ∑ tᵢ = 1}` of `ℝ^{l+1}`, with this set of charts, modelled on Euclidean `ℝ^l`.

See more: grady-pavlov-extended-field-theories-local p.14 -/
def ExtendedSimplex.smoothAtlas (l : ℕ) :
    Set (OpenPartialHomeomorph {t : Fin (l + 1) → ℝ // ∑ i, t i = 1} (EuclideanSpace ℝ (Fin l))) :=
  {e | ContDiffOn ℝ ∞ (fun s => (e.symm s).1) e.target ∧
    ∃ (U : Set (Fin (l + 1) → ℝ)) (g : (Fin (l + 1) → ℝ) → EuclideanSpace ℝ (Fin l)),
      IsOpen U ∧ Subtype.val '' e.source ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧ ∀ t ∈ e.source, g t.1 = e t}

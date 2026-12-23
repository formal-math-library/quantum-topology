/-
The equation for the complex surfaces near a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEquation.Basic

/-!
# The equation for the complex surfaces near a holomorphic curve

A surface near an immersed holomorphic curve `v` is the curve moved along a normal field, a function
`f` in a frame of the normal planes.  For an almost complex structure `X` on `ℝ × M` it is a complex
surface exactly when `f` satisfies the equation `df(Y) + i df(i Y) = R (z, f, df)`.  The function
`R` depends on `X` at the points of the normal discs.  It is a polynomial in the derivative of `f`,
and it vanishes where the coordinates given by the curve and its normal discs are complex.

## Main definitions

* `EmbeddedContact.planeTerm S P`: the term of the equation for a linear structure.
* `EmbeddedContact.constantMove α J E v e w`: the curve moved by a constant in the frame.
* `EmbeddedContact.normalStructure`: the structure at a point of a normal disc, in the coordinates
  given by the curve and these discs.
* `EmbeddedContact.graphTerm`: the term `R`.

## Main results

* `EmbeddedContact.eq_planeTerm_iff`: the equation for planes.
-/

universe u

open Complex FarFloer.Taubes Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Planes

end Planes

section Surfaces

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space) (E : TangentBundle (𝓡 3) M → M) (v : Parametrisation M)
  (e : v.Domain → ℝ × Space) (Y : v.Domain → ℂ) (z : v.Domain)

/-- The curve `v` moved along the normal field that is `w` in the frame `e`. -/
def constantMove (w : ℂ) : Parametrisation M := moved E v (frameSection α J v e (fun _ => w) ())

/-- The derivative of the map to `ℝ × M` given by the points of the curve and their normal discs, in
the directions of the vector field `Y` and of the discs. -/
def normalDeriv (w : ℂ) : ℂ × ℂ →L[ℝ] ℝ × Space :=
  ((curveDeriv (constantMove α J E v e w) z).comp (Y z • ContinuousLinearMap.id ℝ ℂ)).coprod
    (curveDeriv (planeMap ∅ fun w' => (constantMove α J E v e w').map z) w)

/-- The structure `X` in the coordinates given by the curve and its normal discs. -/
def normalStructure (w : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (normalDeriv α J E v e Y z w).inverse.comp
    ((X ((constantMove α J E v e w).map z).2).comp (normalDeriv α J E v e Y z w))

/-- The term of the equation for the normal fields that move `v` to a complex surface. -/
def graphTerm (q : ℂ × ℂ × ℂ) : ℂ :=
  planeTerm (normalStructure α J X E v e Y z q.1) q.2

end Surfaces

end EmbeddedContact

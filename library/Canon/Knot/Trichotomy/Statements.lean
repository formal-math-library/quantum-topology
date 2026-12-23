/-
Statements of the hyperbolization theorem for complements of knots in the 3-sphere.
-/
import Canon.Knot.Tame
import Canon.Knot.TorusKnot
import Canon.Knot.Satellite
import Canon.Hyperbolic.Manifold

/-!
# Hyperbolization of knot complements: statements

Thurston's theorem sorts the knots of the 3-sphere into three classes: torus knots, satellite
knots, and the knots whose complement is a complete hyperbolic 3-manifold of finite volume.

Here the 3-sphere is the unit sphere of `ℝ⁴`, a knot is a subset `K` of it that is tame
(`Knot.IsTame`), and its complement is the subspace `↥Kᶜ`. The torus knots are the class
`Knot.IsTorusKnot`, which contains the unknot, and the satellite knots are the class
`Knot.IsSatellite`. A complete hyperbolic metric on the complement is a
`Hyperbolic.CompleteStructure`, a homeomorphism onto the quotient of hyperbolic 3-space by a
group of isometries acting freely and properly discontinuously, and its total volume is
`Hyperbolic.CompleteStructure.volume`.

The source states the theorem in two places:

* `Knot.exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite`, for a knot that is
  neither a torus knot nor a satellite knot;
* `Knot.exists_completeStructure_compl_of_not_isTorusKnot_of_not_isSatellite`, the same with the
  two exclusions as separate hypotheses.
-/

namespace Knot

/-- **Thurston's hyperbolization theorem for knot complements.** Let `K` be a tame knot in the
3-sphere, the unit sphere of `ℝ⁴`, that is neither a torus knot (a class that contains the
unknot) nor a satellite knot. Then the complement of `K` in the sphere has a complete hyperbolic
structure of finite volume.

Catalogue: qt-thm-thurston-s-hyperbolization-theorem-knot-complements
Convention: the 3-sphere is the unit sphere of ℝ⁴; a knot is a subset of it, tame when it has a tube; a complete hyperbolic metric of finite volume on the complement is taken in quotient form, a homeomorphism onto H³/Γ for a group Γ of isometries acting freely and properly discontinuously, of finite volume.
First proved or stated (we believe): Thurston (1982), Three-dimensional manifolds, Kleinian groups and hyperbolic geometry. -/
theorem exists_completeStructure_compl_of_not_isTorusKnot_or_isSatellite
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : IsTame K)
    (h : ¬ (IsTorusKnot K ∨ IsSatellite K)) :
    ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ := sorry

/-- **Thurston's hyperbolization theorem for knot complements**, as the source states it a second
time, where it names the knots in question hyperbolic. Let `K` be a tame knot in the 3-sphere,
the unit sphere of `ℝ⁴`. If `K` is not a torus knot (a class that contains the unknot) and is
not a satellite knot, then the open 3-manifold obtained by removing `K` from the sphere has a
complete hyperbolic structure of finite volume.

Catalogue: qt-thm-thurston-s-hyperbolization-theorem-knot-complements-2
Convention: the 3-sphere is the unit sphere of ℝ⁴; a knot is a subset of it, tame when it has a tube; a complete hyperbolic metric of finite volume on the complement is taken in quotient form, a homeomorphism onto H³/Γ for a group Γ of isometries acting freely and properly discontinuously, of finite volume.
First proved or stated (we believe): Thurston (1982), Three-dimensional manifolds, Kleinian groups and hyperbolic geometry. -/
theorem exists_completeStructure_compl_of_not_isTorusKnot_of_not_isSatellite
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : IsTame K)
    (hT : ¬ IsTorusKnot K) (hS : ¬ IsSatellite K) :
    ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ := sorry

end Knot

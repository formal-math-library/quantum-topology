import Canon.Bridge.Proofs.Export.Knot.TwistWordSkein
import Canon.Export.Knot.TwoBridgeSkeinFinite.Statements
import Canon.Lemmas.Skein.MeridianOperator.Existence

/-!
# Skein modules of two-bridge knots over the meridian: proof

The diagram of the continued fraction is the closure that draws the plat of its twist word, so the
older finiteness over the meridian applies.
-/

open scoped Manifold
open Metric

noncomputable section

namespace Export

/- The imports of this file bring in equal instances which would be found before those of the
statements file; the local priorities restore its choice, so that the type agrees term for term. -/
attribute [local instance 0] instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat_1
  instIsManifoldOfNatWithTopENatOfMinSmoothness CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot CommCStarAlgebra.toNormedCommRing in
/-- Let `K` be the knot drawn by the plat of an integer twist sequence `a` whose continued
fraction has a non-zero denominator.  In the skein module of the complement of `K` over any
commutative ring, at any unit, some endomorphism adjoins a meridian of `K` to every framed link,
and for each such endomorphism the module is finitely generated over the polynomials in it.

Route: finiteness is `Canon.PlatModel.finite_aeval_meridian_twistWord` of the older part of the library,
carried by `Export.Knot.finite_aeval_meridian_twoBridge`; the existence of the endomorphism is
`Skein.meridianOperator` with `Skein.isMeridianOperator_meridianOperator`.  Departure: a crossingless
diagram draws a trivial knot, which is treated through the twist word of one crossing, and either
orientation of the complement is covered by `Skein.finite_aeval_meridian_of_orientation`. -/
theorem finite_aeval_meridian_twoBridge_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (a : List ℤ)
    (ha : ((0 :: a).foldr (fun (b : ℤ) (v : ℤ × ℤ) => (b * v.1 + v.2, v.1)) (1, 0)).2 ≠ 0) (d : (Diagram.twoBridge a).Orientation)
    (hK : (Diagram.twoBridge a).IsDiagramOfSphere d K)
    (o : Manifold.Orientation (𝓡 3) K.complement)
    (ho : o.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (R : Type) [CommRing R] (A : Rˣ) :
    (∃ X : Module.End R (Skein.SkeinModule o R A), Skein.IsMeridianOperator K o A X) ∧
      ∀ X : Module.End R (Skein.SkeinModule o R A), Skein.IsMeridianOperator K o A X →
        Module.Finite (Polynomial R) (Module.AEval' X) := by
  refine ⟨⟨_, _root_.Skein.isMeridianOperator_meridianOperator o R A⟩, fun X hX => ?_⟩
  have hfold : ∀ l : List ℤ,
      l.foldr (fun (b : ℤ) (v : ℤ × ℤ) => (b * v.1 + v.2, v.1)) (1, 0) =
        Canon.continuedFractionPair l := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  rw [hfold] at ha
  exact Export.Knot.finite_aeval_meridian_twoBridge ha hK fun T δ L U hδ hδπ hL hU =>
    hX T δ L U hδ hδπ hL hU

end Export

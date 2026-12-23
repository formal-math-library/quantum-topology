import Canon.Lemmas.ComplementaryLemmas.SmoothSchemeDimension
import Canon.Lemmas.FurtherNotions.EllipticCurve.Group
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.AlgebraicGeometry.Group.Abelian

/-!
# Elliptic curves over a field as group schemes

A projective Weierstrass curve with non-zero discriminant over a field `k` is a commutative group
scheme, proper and smooth of relative dimension one over `k`, whose fibres are geometrically
connected, and its underlying space has dimension one.  There is such a curve over every field.

## Main results

* `ComplementaryLemmas.EllipticGroupScheme.isCommMonObj_curve`: the group law is commutative.
* `ComplementaryLemmas.EllipticGroupScheme.topologicalKrullDim_curve`: the dimension is one.
* `ComplementaryLemmas.EllipticGroupScheme.exists_ellipticCurve`: over every field there is an elliptic
  curve.
-/

universe u

open CategoryTheory hiding Projective
open AlgebraicGeometry FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)

namespace ComplementaryLemmas.EllipticGroupScheme

section Curve

variable {k : Type u} [Field k] (W : Projective k) [W.IsElliptic]

/-- The group law of an elliptic curve over a field is commutative. -/
theorem isCommMonObj_curve : letI := grpObj W; IsCommMonObj (curve W) :=
  letI := grpObj W
  have : IsProper (curve W).hom := isProper_structureMap W
  have : GeometricallyIntegral (curve W).hom := geometricallyIntegral_structureMap W
  isCommMonObj_of_isProper_of_geometricallyIntegral (curve W)

/-- The dimension of an elliptic curve over a field is one. -/
theorem topologicalKrullDim_curve : topologicalKrullDim (curve W).left = 1 :=
  SmoothSchemeDimension.topologicalKrullDim_eq (X := scheme W) (structureMap W) 1

end Curve

/-- **Over every field there is an elliptic curve**: a commutative group scheme that is proper and
smooth of relative dimension one, with geometrically connected fibres. -/
theorem exists_ellipticCurve (k : Type u) [Field k] :
    ∃ (G : Over (Spec (.of k))) (_ : GrpObj G), IsCommMonObj G ∧ IsProper G.hom ∧
      SmoothOfRelativeDimension 1 G.hom ∧ GeometricallyConnected G.hom ∧
      topologicalKrullDim G.left = 1 := by
  classical
  let W : Projective k := WeierstrassCurve.ofJ 0
  have : W.IsElliptic := inferInstanceAs (WeierstrassCurve.ofJ (0 : k)).IsElliptic
  exact ⟨curve W, grpObj W, isCommMonObj_curve W, isProper_structureMap W,
    smoothOfRelativeDimension_structureMap W, geometricallyConnected_structureMap W,
    topologicalKrullDim_curve W⟩

end ComplementaryLemmas.EllipticGroupScheme

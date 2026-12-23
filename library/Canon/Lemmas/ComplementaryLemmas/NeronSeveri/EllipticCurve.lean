/-
Elliptic curves with an ample line bundle in the category of abelian varieties up to isogeny.
-/
import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Curve
import Canon.Lemmas.ClassicalLanglands.Mukai.TranslationKernel
import Canon.Lemmas.FurtherNotions.EllipticCurve.Group
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# Elliptic curves have ample line bundles

Over an algebraically closed field every projective Weierstrass curve with non-zero discriminant is
an abelian variety with more than one point and with an ample line bundle.

## Main results

* `ComplementaryLemmas.NeronSeveri.ellipticCurve`: the curve in the isogeny category.
* `ComplementaryLemmas.NeronSeveri.nontrivial_ellipticCurve`: it is not a point.
* `ComplementaryLemmas.NeronSeveri.exists_isAmple_ellipticCurve`: it has an ample line bundle.
-/

universe u v

open CategoryTheory MonoidalCategory AlgebraicGeometry FurtherNotions.WeierstrassScheme
open Polynomial
open scoped WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {K : Type u} [Field K] (R : Type v) [CommRing R] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic]

/-- The elliptic curve `W` as an abelian variety up to isogeny. -/
def ellipticCurve : IsogenyCategory K R :=
  let := grpObj W
  { toOver := curve W
    isProper := isProper_structureMap W
    geometricallyIntegral := geometricallyIntegral_structureMap W }

variable [IsAlgClosed K]

/-- An elliptic curve has more than one point: the origin and a point with `X = 0`, `Z = 1`. -/
theorem nontrivial_ellipticCurve : Nontrivial (ellipticCurve R W).toOver.left := by
  by_contra hs
  have : Subsingleton (curve W).left := not_nontrivial_iff_subsingleton.1 hs
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + C W.a₃ * X - C W.a₆ : K[X]) (by
    rw [show degree (X ^ 2 + C W.a₃ * X - C W.a₆ : K[X]) = 2 by compute_degree!]
    exact two_ne_zero)
  simp only [IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hy
  obtain ⟨p, hp⟩ := exists_hasCoord (W := W) (B := K) (P := ![0, y, 1]) (i := 1) (by
    rw [equation_algebra_iff]
    simp only [Matrix.cons_val, Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination hy) isUnit_one
  let a : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ curve W :=
    Over.homMk p (hp.comp_structureMap.trans (Spec.map_id (.of K)))
  have : LocallyOfFiniteType (curve W).hom := inferInstanceAs (LocallyOfFiniteType (structureMap W))
  have h : a = zeroSection W := rationalPoint_injective (Subsingleton.elim _ _)
  have hq := hasCoord_zeroSection W
  rw [← h] at hq
  obtain ⟨b, -, hb⟩ := hq.exists_smul hp
  exact one_ne_zero (α := K) (by simpa using congrFun hb 2)

theorem exists_isAmple_ellipticCurve :
    ∃ L : (ellipticCurve R W).toOver.left.Modules, StatementNotions.IsAmple L := by
  have : IsSmoothProjectiveCurve (curve W).hom :=
    { toSmoothOfRelativeDimension := smoothOfRelativeDimension_structureMap W
      toIsProper := isProper_structureMap W
      connectedSpace := inferInstanceAs (ConnectedSpace (scheme W)) }
  obtain ⟨D⟩ := IsSmoothProjectiveCurve.nonempty_projectiveChartData (curve W).hom
  exact ⟨D.twist 1, StatementNotions.isAmple_twist D one_pos⟩

end ComplementaryLemmas.NeronSeveri

end

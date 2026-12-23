import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.FreeBoundaryComparison
import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.NaturalHomotopy
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The cobordism hypothesis with singularities, framed

The field theories on framed bordisms with conical singularities with values in a symmetric
monoidal higher category with duals are the pairs of a theory on the bordisms without the deepest
stratum and values on the cones.  It is stated for framed data of every length, for one kind of
singularity, and for cone points; and the bordisms whose singularity has a point as link are
compared with the bordisms with free boundary.
-/

namespace CobordismSingularities

open CategoryTheory Simplicial HigherCat HigherBord CobordismProgram

/-- **The cobordism hypothesis with framed singularities of any length.**  Let `X` be a framed
singularity datum of length `k + 1 ≤ n` and `C` a symmetric monoidal `(∞, n)`-category with
duals.  The symmetric monoidal functors from the bordisms of `X`-manifolds to `C` form an
`∞`-groupoid, and sending a functor to its restriction to the manifolds with empty deepest
stratum together with its values on the cones is a weak homotopy equivalence onto the space of
pairs: a functor on the shorter datum and, for every label of the deepest stratum, an arrow of
the `k`-fold looping of `C` from the unit to the value of this functor at the link.

Catalogue: qt-thm-w-cobordism-hypothesis-with-framed-singularities

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: framed: discrete small label spaces, trivial bundles, no equivariance; the source's k is k + 1; C is a small symmetric monoidal complete n-fold Segal space; bordisms as in Calaque–Scheimbauer, not completed; the functor spaces are the spaces of objects. -/
theorem cobordism_hypothesis_framed_singularities {n k : ℕ} (X : SingularityDatum n (k + 1))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun X.bord C) ∧
      IsWeakEquivalence (X.evalPairs C) :=
  sorry

/-- **The cobordism hypothesis with one kind of singularity.**  Let `Y` be a closed framed
manifold of dimension `i < n`, possibly empty, framed in rank `n`, and `C` a symmetric monoidal
`(∞, n)`-category with duals.  The symmetric monoidal functors from the bordisms of `Y`-manifolds,
with a singular stratum of codimension `i + 1`, to `C` form an `∞`-groupoid, and sending a
functor to its restriction to the framed bordisms together with its value on the cone on `Y` is
a weak homotopy equivalence onto the space of pairs of a framed theory and an arrow of the
`i`-fold looping of `C` from the unit to its value at `Y`.

Catalogue: qt-thm-w-cobordism-hypothesis-with-one-singularity

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.97
Convention: framed, one label, no equivariance; the source's k is i + 1; Y is embedded and thickened by a box; C is a small symmetric monoidal complete n-fold Segal space; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem cobordism_hypothesis_one_singularity {n : ℕ} {i : Fin n} (Y : Link n i)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun Y.datum.bord C) ∧
      IsWeakEquivalence (Y.evalPairs C) :=
  sorry

/-- **The cobordism hypothesis with cone points**, the case of codimension equal to the dimension
`n + 1`.  Let `Y` be a closed framed manifold of dimension `n`, possibly empty, and `C` a
symmetric monoidal `(∞, n + 1)`-category with duals.  The symmetric monoidal functors from the
bordisms of `Y`-manifolds, whose singular points in top dimension are isolated, to `C` form an
`∞`-groupoid, and sending a functor to its restriction to the framed bordisms together with its
value on the cone on `Y` is a weak homotopy equivalence onto the space of pairs.

Catalogue: qt-thm-w-step-point-singularities

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the case k = n of the statement for one kind of singularity, the source's n ≥ 1 being n + 1; C is a small symmetric monoidal complete (n + 1)-fold Segal space; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem cobordism_hypothesis_point_singularities {n : ℕ} (Y : Link (n + 1) (Fin.last n))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun Y.datum.bord C) ∧
      IsWeakEquivalence (Y.evalPairs C) :=
  sorry

/-- **Singular bordisms with a point as link are bordisms with free boundary.**  Let `Y` be the
framed point that is the end of the standard half-interval of dimension `n + 1`.  There is a span
of maps of `Γ`-objects from one diagram to the bordisms of `Y`-manifolds and to the framed
bordisms with free boundary, both weak homotopy equivalences at every value and every multi-index,
with a map from the framed bordisms into the apex that gives, up to natural homotopy, the two
inclusions, such that some 1-morphism of the apex goes into the component of the cone on `Y` and
into that of the standard half-interval.

Catalogue: qt-thm-w-test-singularities-recover-boundaries

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: a zigzag of levelwise weak equivalences of diagrams is given as one span, to which every zigzag shortens; compatibility is by a map into the apex; the source's n ≥ 1 is n + 1; framed variation; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem exists_levelwise_weakEquivalence_freeBoundaryBord (n : ℕ) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
      (f : W ⟶ (halfIntervalEnd n).datum.bord) (g : W ⟶ freeBoundaryBord n),
      (∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((f.app m).app K) ∧ IsWeakEquivalence ((g.app m).app K)) ∧
      (∃ h : PBordFrGamma (n + 1) (n + 1) ⟶ W,
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ f))
          (Functor.uncurry.map (halfIntervalEnd n).frInclusion) ∧
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ g))
          (Functor.uncurry.map (freeBoundaryInclusion n))) ∧
      SendsConeToHalfInterval (halfIntervalEnd n) f g :=
  sorry

end CobordismSingularities

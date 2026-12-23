import Canon.CobordismSingularities.NaturalHomotopy
import Canon.CobordismSingularities.Structured.ConeComparison
import Canon.CobordismSingularities.Structured.Evaluation
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis with singularities

The symmetric monoidal functors out of the bordisms of manifolds with singularities over spaces
of labels are the pairs of a functor out of the bordisms of the shorter datum and an equivariant
family, over the frames of the deepest bundle, of theories with free boundary.  It is stated for
every length and, as a step, for one singular stratum with structure; and the bordisms over
discrete trivial data are compared with those of framed data.
-/

namespace CobordismSingularities

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord

/-- **The cobordism hypothesis with singularities.**  Let `X` be a singularity datum of length
`k + 1 ≤ n` whose spaces of labels are CW complexes and `C` a symmetric monoidal
`(∞, n)`-category with duals.  Evaluation at the point and at the half-interval are weak homotopy
equivalences from the theories of dimension `n - k` with values in the `k`-fold looping, without
and with free boundary, onto its objects and its arrows out of the unit; the symmetric monoidal
functors from the bordisms of `X`-manifolds to `C` form an `∞`-groupoid; and the zigzag that
sends such a functor to its restriction and its equivariant family of theories with free boundary,
over the frames of the deepest bundle, is one of weak homotopy equivalences: forgetting the
smoothings of frames, restriction along it on both spaces of equivariant maps, the induced map of
pairs, and evaluation into the pairs over smoothed frames.

Catalogue: qt-thm-w-cobordism-hypothesis-with-singularities

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: k is k + 1; D = Ω^k C (loopingAtUnit): F, F∂ are its theories written adjointly, evaluated to its objects and arrows; maps to equivariant families are zigzags through smoothed frames, backward maps weak equivalences; C small, symmetric monoidal complete; bordisms not completed. -/
theorem cobordism_hypothesis_singularities {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    (IsWeakEquivalence (evalLoopPoint k (n - (k + 1)) X.length_eq C) ∧
      IsWeakEquivalence (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C)) ∧
    IsEssentiallyConstant (symmMonoidalFun X.bord C) ∧
    IsWeakEquivalence X.forgetSmoothing ∧
    IsWeakEquivalence (X.forgetFramed C) ∧
    IsWeakEquivalence (X.forgetBoundary C) ∧
    IsWeakEquivalence (X.forgetPairs C) ∧
    IsWeakEquivalence (X.evalPairs C) :=
  sorry

/-- **The cobordism hypothesis with one singular stratum and tangential structures.**  Let `X` be
a singularity datum of length `k + 1 ≤ n` with CW complexes of labels, those of the codimensions
strictly between `0` and `k + 1` empty, so that its links are closed manifolds with a structure
in the bundle of the stratum of codimension `0`, and `C` a symmetric monoidal `(∞, n)`-category
with duals.  Evaluation at the point and at the half-interval, and the zigzag that sends a
functor out of the bordisms of `X`-manifolds to the pair of its restriction and its equivariant
family of theories with free boundary, are weak homotopy equivalences, and these functors form
an `∞`-groupoid.

Catalogue: qt-thm-w-step-singularities-one-stratum-with-structure

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.97
Convention: no strata in between; k is k + 1; D = Ω^k C (loopingAtUnit), F, F∂ its theories written adjointly, as in general; maps to equivariant families are zigzags through smoothed frames, backward maps weak equivalences; C small, symmetric monoidal complete; bordisms not completed. -/
theorem cobordism_hypothesis_singularities_one_stratum {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1)) [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
    (hk : ∀ j : Fin (k + 2), j ≠ 0 → j ≠ Fin.last (k + 1) → IsEmpty (X.bundle j).Base)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    (IsWeakEquivalence (evalLoopPoint k (n - (k + 1)) X.length_eq C) ∧
      IsWeakEquivalence (evalLoopHalfInterval k (n - (k + 1)) X.length_eq C)) ∧
    IsEssentiallyConstant (symmMonoidalFun X.bord C) ∧
    IsWeakEquivalence X.forgetSmoothing ∧
    IsWeakEquivalence (X.forgetFramed C) ∧
    IsWeakEquivalence (X.forgetBoundary C) ∧
    IsWeakEquivalence (X.forgetPairs C) ∧
    IsWeakEquivalence (X.evalPairs C) :=
  sorry

/-- **Singular bordisms over discrete trivial data are the framed ones.**  The datum of a framed
singularity datum, with discrete labels and trivial bundles, restricts to that of the shorter
framed datum; and there is, for every length at once, a span of maps of `Γ`-objects from one
diagram to the framed bordisms and to those of the datum, both weak homotopy equivalences at every
value and every multi-index, with maps between the apexes that commute up to natural homotopy
with the inclusions of the bordisms of shorter data on both sides, such that for every link some
cell of the apex goes into the component of the cone on it and, at every smoothing of its standard
frame, into that of the product of the half-interval with the link.

Catalogue: qt-thm-w-test-structured-singularities-extend-framed

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: a zigzag of levelwise weak equivalences is given as one span, to which every zigzag shortens; compatibility is by maps of apexes; k is k + 1 in the clauses on shorter data; the new cone lies in the component of the half-interval times the link at any smoothing of the standard frame. -/
theorem exists_levelwise_weakEquivalence_toStructured (n : ℕ) :
    ∃ (W : ∀ k : ℕ, SingularityDatum n k → (SegalGamma ⥤ NUpleSimplicialSpace.{0} n))
      (f : ∀ (k : ℕ) (X : SingularityDatum n k), W k X ⟶ X.bord)
      (g : ∀ (k : ℕ) (X : SingularityDatum n k), W k X ⟶ X.toStructured.bord),
      (∀ (k : ℕ) (X : SingularityDatum n k) (m : SegalGamma)
        (K : (Fin n → SimplexCategory)ᵒᵖ), IsWeakEquivalence (((f k X).app m).app K) ∧
          IsWeakEquivalence (((g k X).app m).app K)) ∧
      ∀ (k : ℕ) (X : SingularityDatum n (k + 1)),
        X.below.toStructured = X.toStructured.below ∧
        (∃ h : W k X.below ⟶ W (k + 1) X,
          AreNaturallyHomotopic (Functor.uncurry.map (h ≫ f (k + 1) X))
            (Functor.uncurry.map (f k X.below ≫ X.inclusion)) ∧
          AreNaturallyHomotopic (Functor.uncurry.map (h ≫ g (k + 1) X))
            (Functor.uncurry.map (g k X.below ≫ X.toStructured.inclusion))) ∧
        SendsConesToCones X (f (k + 1) X) (g (k + 1) X) :=
  sorry

end CobordismSingularities

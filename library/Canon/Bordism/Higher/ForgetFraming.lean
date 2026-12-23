/-
The forgetful functor from the framed bordisms to the bordisms with a tangential structure.
-/
import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.FrameRestriction
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup

/-!
# The forgetful functor from framed bordisms

An `n`-framing of a bordism determines an orientation.  In the model of Calaque and Scheimbauer
the bordisms with a tangential structure are the bordisms with an `(X, E)`-structure for a space
`X` with a vector bundle `E` of rank `n`, and a framing is turned into an `(X, E)`-structure by an
orthonormal frame of a fibre of `E`: the bordism is sent to the base point of the frame and its
framing is followed by the isometry of the frame from `ℝ^n` onto that fibre.  The oriented
bordisms are the case of a classifying pair of the inclusion of `SO(n)` in `O(n)`
(`Bundle.IsClassifyingReduction`), and the forgetful functor to them uses the frame of a point of
the principal `SO(n)`-bundle: the structure that a framing gets is then the orientation that it
induces.

## Main definitions

* `HigherBord.frameMap x b`: the map of vector bundles, from the trivial bundle with fibre
  `ℝ^n` over a point to `E`, given by an orthonormal basis `b` of the fibre of `E` over `x`.
* `HigherBord.PBordFrGamma.forgetFramingAlong x b d`: the map of `Γ`-objects from the `n`-framed
  bordisms to the bordisms with an `(X, E)`-structure given by such a basis.
* `HigherBord.PBordFrGamma.forgetFraming hφ q d`: the forgetful functor from the `n`-framed to
  the oriented bordisms.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- The map of vector bundles given by an orthonormal basis `b` of the fibre of `E` over a
point `x`: a vector `v` of the trivial bundle with fibre `ℝ^n` over a point goes to the vector
`∑ i, v i • b i` of the fibre of `E` over `x`. -/
noncomputable def frameMap (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (v : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (b.repr.symm v.snd)

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The map of vector bundles of an orthonormal basis, constant in the parameter, is a family
of maps of bundles that are linear isomorphisms on the fibres. -/
theorem isFibrewiseIso_frameMap (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (l : ℕ) :
    IsFibrewiseIso (fun p : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) => frameMap x b p.2) :=
  isFibrewiseIso_frameTotal (ContinuousMap.const _ (OrthonormalFrameB.mk x b))

/-- The map of `Γ`-objects from the `n`-framed bordisms to the bordisms with an
`(X, E)`-structure, both embedded in `ℝ^∞ × ℝ^d`, along an orthonormal basis `b` of the fibre of
`E` over a point `x`: it takes every tuple of framed bordisms, and every family of such tuples, to
the same bordisms with the same intervals, and replaces the framing by the structure that it
determines: the bordism is sent to the point `x`, and the framing, a family of linear
isomorphisms from the tangent spaces onto `ℝ^n`, is followed by the isometry `v ↦ ∑ i, v i • b i`
from `ℝ^n` onto the fibre of `E` over `x`. -/
noncomputable def PBordFrGamma.forgetFramingAlong (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (d : ℕ) : PBordFrGamma n d ⟶ PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            StableStrTuple.postcomp (fun q => frameMap x b q.2)
              (isFibrewiseIso_frameMap x b L.unop.len) p
          naturality := fun L L' f => by
            ext p : 3
            exact (StableStrTuple.postcomp_spatial (isFibrewiseIso_frameMap x b _)
              f.unop.toOrderHom p).symm }
      naturality := fun K K' g => by
        ext L p : 4
        exact (StableStrTuple.postcomp_reindex (isFibrewiseIso_frameMap x b _)
          (fun i => (g.unop i).toOrderHom) p).symm }
  naturality m m' f := by
    ext K L p : 6
    exact (StableStrTuple.postcomp_gamma (isFibrewiseIso_frameMap x b _) f.hom.toFun p).symm

/-- **The forgetful functor from the framed to the oriented bordisms.**  The pair `(X, E)` is a
classifying pair of the inclusion of `SO(n)` in `O(n)` through `pr` and `φ`, so that an
`(X, E)`-structure is an orientation, and `q` is a point of the total space of its principal
`SO(n)`-bundle.  The functor keeps every framed bordism and every family of them with the same
intervals, erases the framing and gives the bordism the orientation that the framing induces:
its structure sends a tangent vector with coordinates `v` in the framing to the vector with
coordinates `v` in the positive frame `φ q`.  Two points `q` give homotopic functors, the total
space being weakly contractible.

See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: bordisms as in Calaque–Scheimbauer, d directions (the source: d = n), not completed; oriented bordisms are those with an (X, E)-structure for a classifying pair of SO(n) in O(n); the orientation induced by a framing is that structure through the positive frame of any point q of the principal bundle. -/
noncomputable def PBordFrGamma.forgetFraming
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {Q : Type} [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
    {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
    (_hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) (q : Q) (d : ℕ) :
    PBordFrGamma n d ⟶ PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d :=
  forgetFramingAlong (OrthonormalFrameB.proj (φ q)) (OrthonormalFrameB.basis (φ q)) d

end HigherBord

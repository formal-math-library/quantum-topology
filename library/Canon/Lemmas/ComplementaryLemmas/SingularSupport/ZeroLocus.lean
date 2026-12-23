import Canon.Lemmas.ComplementaryLemmas.MicroSupport.ClosedSubscheme
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.MicroSupport

/-!
# The singular support of a sheaf on a closed subscheme of an affine space

The complex points of a closed subscheme `V(I)` of an affine space over `ℂ` are the common zeros of
the polynomials in `I`. For a constructible complex on this set, the singular support that is read
off from the embeddings in affine spaces is the singular support of a sheaf on the complex points of
the scheme.

## Main results

* `ComplementaryLemmas.isClosedEmbedding_zeroLocusPointMap`, `ComplementaryLemmas.surjective_zeroLocusPointMap`:
  the complex points of `V(I)`.
* `ComplementaryLemmas.mem_singSupp_iff_mkQ_mem`: the two singular supports.
-/

universe w

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open ComplementaryLemmas.AffineScheme ComplementaryLemmas.CotangentVector.AffineSpace

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] sectionAlgebra

variable {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))

/-- The closed subscheme `V(I)` of the affine space `𝔸ⁿ` over `ℂ`. -/
abbrev zeroLocusScheme : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I))))

instance : IsAffine (zeroLocusScheme I).left :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin n) ℂ ⧸ I))))

/-- A polynomial as a function on `V(I)`. -/
def zeroLocusFunction : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ((zeroLocusScheme I).left, ⊤) :=
  (sectionsEquiv (MvPolynomial (Fin n) ℂ ⧸ I)).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)

/-- The coordinates generate the algebra of functions on `V(I)`. -/
theorem adjoin_zeroLocusFunction :
    Algebra.adjoin ℂ (Set.range fun i => zeroLocusFunction I (X i)) = ⊤ := by
  have h : aeval (fun i => zeroLocusFunction I (X i)) = zeroLocusFunction I :=
    algHom_ext fun i => aeval_X _ i
  rw [Algebra.adjoin_range_eq_range_aeval, h, AlgHom.range_eq_top]
  exact (sectionsEquiv _).surjective.comp Ideal.Quotient.mk_surjective

variable {I}

/-- The rational point of `V(I)` given by a common zero of the polynomials in `I`. -/
def zeroLocusPoint (y : zeroLocus ℂ I) : RationalPoint (zeroLocusScheme I) :=
  .ofAlgHom ((Ideal.Quotient.liftₐ I (aeval y.1) y.2).comp (sectionsEquiv _).symm.toAlgHom)

/-- The coordinates of the rational point given by a common zero. -/
theorem globalTuple_zeroLocusPoint (y : zeroLocus ℂ I) :
    globalTuple (fun i => zeroLocusFunction I (X i)) (zeroLocusPoint y).toComplexPoint =
      pointMap I X y := by
  rw [globalTuple_toComplexPoint]
  refine funext fun i => (DFunLike.congr_fun (RationalPoint.valueHom_ofAlgHom _) _).trans ?_
  exact congrArg (Ideal.Quotient.liftₐ I (aeval y.1) y.2)
    ((sectionsEquiv (k := ℂ) (MvPolynomial (Fin n) ℂ ⧸ I)).symm_apply_apply _)

variable (I) in
/-- The common zeros of the polynomials in `I`, as complex points of `V(I)`. -/
def zeroLocusPointMap : complexPoints I ⟶
    TopCat.of (Scheme.ComplexPoints (R := ℂ) (zeroLocusScheme I).left (zeroLocusScheme I).hom) :=
  TopCat.ofHom ⟨fun y => (zeroLocusPoint y).toComplexPoint,
    (isClosedEmbedding_affineMap (adjoin_zeroLocusFunction I)).isInducing.continuous_iff.2
      ((pointMap I X).hom.continuous.congr fun y => (globalTuple_zeroLocusPoint y).symm)⟩

/-- The coordinates of the complex point given by a common zero. -/
theorem zeroLocusPointMap_comp :
    zeroLocusPointMap I ≫ affineMap (fun i => zeroLocusFunction I (X i)) = pointMap I X :=
  TopCat.hom_ext (ContinuousMap.ext globalTuple_zeroLocusPoint)

/-- The common zeros form a closed subspace of the complex points. -/
theorem isClosedEmbedding_zeroLocusPointMap : IsClosedEmbedding (zeroLocusPointMap I) := by
  refine (isClosedEmbedding_affineMap (adjoin_zeroLocusFunction I)).of_comp_iff.1 ?_
  have := (isAffineEmbedding_X (I := I)).isClosedEmbedding
  rwa [← zeroLocusPointMap_comp] at this

/-- Every complex point of `V(I)` is given by a common zero. -/
theorem surjective_zeroLocusPointMap : Function.Surjective (zeroLocusPointMap I) := by
  intro x
  let z : RationalPoint (zeroLocusScheme I) := Over.homMk x.1 (x.2.trans (Spec.map_id _))
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := (RationalPoint.equivAlgHom z).comp (zeroLocusFunction I)
  have hφ : (fun i => φ (X i)) ∈ zeroLocus ℂ I := fun p hp => by
    have h : zeroLocusFunction I p = 0 :=
      (congrArg (sectionsEquiv (k := ℂ) (MvPolynomial (Fin n) ℂ ⧸ I))
        (Ideal.Quotient.eq_zero_iff_mem.2 hp)).trans (map_zero _)
    exact (DFunLike.congr_fun (aeval_unique φ) p).symm.trans
      ((congrArg (RationalPoint.equivAlgHom z) h).trans (map_zero _))
  refine ⟨⟨_, hφ⟩, (isClosedEmbedding_affineMap (adjoin_zeroLocusFunction I)).injective ?_⟩
  change globalTuple _ (zeroLocusPoint _).toComplexPoint = globalTuple _ z.toComplexPoint
  rw [globalTuple_zeroLocusPoint, globalTuple_toComplexPoint]
  exact funext fun i => eval_X (f := fun i => φ (X i)) i

variable {e : Type} [Field e]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e) X)]
  {F : ConstructibleComplex.{w} I e}

/-- A covector of `𝔸ⁿ` at a common zero restricts to an element of the singular support of a sheaf
on `V(I)` exactly if it represents an element of the singular support that is read off from the
embeddings of `V(I)` in affine spaces. -/
theorem mem_singSupp_iff_mkQ_mem (S : EmbeddedSingularSupport F) (y : zeroLocus ℂ I)
    (ξ : Fin n → ℂ) :
    (⟨zeroLocusPoint y, ∑ i, ξ i • differentialAt (zeroLocusFunction I (X i)) _ trivial⟩ :
      CotangentVector (zeroLocusScheme I)) ∈ AllSheaves.singSupp
        ((MicrolocalSheaf.derivedClosedPushforward e
          (isClosedEmbedding_zeroLocusPointMap (I := I))).obj F.obj) ↔
      (conormal I y.1).mkQ ξ ∈ S.singSupp y := by
  rw [AllSheaves.mem_singSupp_iff_mem_microSupport (adjoin_zeroLocusFunction I),
    mkQ_mem_singSupp_iff, microSupport_pushforward_pushforward isClosedEmbedding_zeroLocusPointMap _
      isAffineEmbedding_X.isClosedEmbedding zeroLocusPointMap_comp, globalTuple_zeroLocusPoint]

end ComplementaryLemmas

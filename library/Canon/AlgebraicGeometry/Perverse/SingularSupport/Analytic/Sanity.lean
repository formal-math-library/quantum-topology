import Canon.AlgebraicGeometry.Perverse.SingularSupport.Analytic
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.ConstantSheaf
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.ZeroLocus

/-!
# The singular support of a sheaf on complex points: tests

The coordinates that the test functions of the singular support depend on are the values of regular
functions at rational points. The singular support of a constant sheaf on an affine space is the
zero section. For constructible complexes on a closed subscheme of an affine space the singular
support is the one that is read off from embeddings in affine spaces.
-/

namespace ComplementaryLemmas.SingularSupportAnalytic

universe w

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open AffineScheme (ConstructibleComplex complexPoints)

/-- The tuple of values of functions at a rational point. -/
theorem evalTuple_toComplexPoint {X : Over (Spec (.of ℂ))} {n : ℕ} (a : Fin n → Γ(X.left, ⊤))
    (y : RationalPoint X) :
    evalTuple a y.toComplexPoint (fun _ _ => trivial) = fun i => y.value (a i) :=
  globalTuple_toComplexPoint y a

/-- A complex of sheaves is zero exactly if its singular support is empty. -/
theorem singSupp_eq_empty_iff {e : Type} [Field e] {X : Over (Spec (.of ℂ))}
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e)
      (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]
    (F : Scheme.AllSheaves.{w} e X.left X.hom) : AllSheaves.singSupp F = ∅ ↔ Limits.IsZero F :=
  AllSheaves.singSupp_eq_empty_iff

attribute [local instance] sectionAlgebra in
/-- Let `X` be an affine space: its functions are the polynomials in `n` coordinates. The singular
support of a constant sheaf on `X`, not zero, is the zero section. -/
theorem singSupp_constantSheaf {e : Type} [Field e]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e) X)]
    {X : Over (Spec (.of ℂ))} [IsAffine X.left] {n : ℕ}
    (ε : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] Γ(X.left, ⊤)) (M : ModuleCat.{0} e) [Nontrivial M] :
    AllSheaves.singSupp ((DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf _ (ModuleCat.{0} e)).obj M) : Scheme.AllSheaves.{w} e X.left X.hom) =
        CotangentVector.zeroSection X :=
  AllSheaves.singSupp_constantSheaf ε M

variable {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)}

/-- The complex points of a closed subscheme `V(I)` of affine space are the common zeros in `ℂⁿ` of
the polynomials in `I`. -/
theorem isHomeomorph_zeroLocusPointMap : IsHomeomorph (zeroLocusPointMap I) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨isClosedEmbedding_zeroLocusPointMap.isEmbedding, surjective_zeroLocusPointMap⟩

/-- Agreement of two singular supports. Let `F` be a constructible complex on `V(I)(ℂ)`, and `S` its
singular support in the sense of `EmbeddedSingularSupport`, read off from the embeddings of `V(I)`
in affine spaces. The covector `∑ ξᵢ dxᵢ` of `V(I)` at `y` belongs to `AllSheaves.singSupp` of `F`
exactly if the class of `ξ` belongs to `S`. -/
theorem mem_singSupp_iff_embeddedSingularSupport {e : Type} [Field e]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e) X)]
    {F : ConstructibleComplex.{w} I e} (S : EmbeddedSingularSupport F) (y : zeroLocus ℂ I)
    (ξ : Fin n → ℂ) :
    (⟨zeroLocusPoint y, ∑ i, ξ i • differentialAt (zeroLocusFunction I (X i)) _ trivial⟩ :
      CotangentVector (zeroLocusScheme I)) ∈ AllSheaves.singSupp
        ((MicrolocalSheaf.derivedClosedPushforward e
          (isClosedEmbedding_zeroLocusPointMap (I := I))).obj F.obj) ↔
      (conormal I y.1).mkQ ξ ∈ S.singSupp y :=
  mem_singSupp_iff_mkQ_mem S y ξ

end ComplementaryLemmas.SingularSupportAnalytic

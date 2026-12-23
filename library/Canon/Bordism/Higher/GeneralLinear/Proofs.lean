import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.GeneralLinear.Proofs.OfFramed
import Canon.Bordism.Higher.GeneralLinear.Statements
import Canon.Lemmas.HigherCat.LeftDerivedShape

/-!
# The cobordism hypothesis for the general linear group: proof

The framed theorem in every dimension gives the form for the general linear group and its
agreement with the form for `(X, ζ)`-manifolds.

## Main results

* `HigherBord.exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_leftDerivedShape_proved`:
  the theorem.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherBord

open HigherCat

-- The instances that the statements elaborate to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for the general linear group.**

Route: the source derives the statement from its Proposition 4.1.28 (the geometric cobordism
hypothesis with the adjunction of shape and constant presheaves) and three facts: `GL(n)` and
`O(n)` are weakly equivalent (`CobordismGeneral.isWeakEquivalence_orthogonalToGL`), the actions of
`O(n)` agree (`PBordFrGamma.scalarRestriction_orthogonalToGL`), and the shape of the structures
is weakly equivalent to the frames (`CobordismGeneral.isWeakEquivalence_frameShape`, on orbits
`CobordismGeneral.exists_frameShape_orbit`). The framed theorem is
`cobordism_hypothesis_framed_proved`, its passage to `(X, ζ)`-manifolds
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`. The left derived shape
is computed by the Borel homotopy colimit (`CartesianSpace.nonempty_Q_comp_leftDerivedShape_iso`).
Departures: Proposition 4.1.28 is not used. Lurie's form is proved first, and the comparison
map is shown to restrict to it strictly on the span between the frames and the shape
(`CobordismGeneral.evalShape_comp_frameShapeSpan`); a semilinear map from the frames to the
universal space is a section of that span, and restriction of equivariant maps along the
section followed by the second leg is a weak equivalence, as that map is a monomorphism and a
weak equivalence on orbits and the orbits of the universal space form a Kan complex, so the
comparison map is one (`CobordismGeneral.isWeakEquivalence_evalShape`). -/
theorem exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_leftDerivedShape_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Nonempty ((CartesianSpace.leftDerivedShape n).obj ((CartesianSpace.cechWeakEquivalences
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).Q.obj
            (structurePresheaf n E)) ≅
        (MorphismProperty.inverseImage (fun _ _ f => IsWeakEquivalence f) (Mod.forget
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))).Q.obj
            ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf extSimplexTop
              (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E))) ∧
      IsWeakEquivalence (orthogonalToGL n) ∧
      Mod.scalarRestriction (orthogonalToGL n) (symmMonoidalFun (PBordFrGamma n n) C).core =
        PBordFrGamma.symmMonoidalFunModObj n C ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint n C) ∧
      IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) ∧
      (∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
          (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k),
          (PBordFrGamma.evalPoint n C).app k
              (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
                (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                  (Bundle.orthonormalFrameBundle n E).TotalSpace))) =
            (PBordStrGamma.evalPoint x b C).app k T) ∧
      IsWeakEquivalence (PBordStrGamma.evalShape n E C) ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.1 ∧
      IsEquivariantWeakEquivalence (frameShapeSpan n E).2.2 ∧
      PBordStrGamma.evalShape n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (frameShapeSpan n E).2.2.hom).app
            (symmMonoidalFun (PBordFrGamma n n) C).core =
        PBordStrGamma.evalFrames n E C ≫ SSet.Subcomplex.ι _ ≫
          (MonoidalClosed.pre (frameShapeSpan n E).2.1.hom).app
            (symmMonoidalFun (PBordFrGamma n n) C).core :=
  ⟨(CartesianSpace.nonempty_Q_comp_leftDerivedShape_iso n).map fun e =>
      e.app (structurePresheaf n E),
    CobordismGeneral.generalLinearForm_of_framed (E := E)
      (fun D hD hDd => (cobordism_hypothesis_framed_proved n D hD).2 hDd) C hC hd⟩

end HigherBord

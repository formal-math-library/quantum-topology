import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.DerivedGeometry.ClassifyingStack
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.FamilyColimit
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.LanglandsStatement.SpectralLocalisation
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Spectral localisation

For a connected reductive group `G` and a curve `X` the functors `V ↦ (pr_LS)_! (ev_I^* V)` on the
categories `Rep(G)_I` assemble to a localisation of their colimit onto `QCoh` of the stack of
local systems.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

/-- Let `k` be an algebraically closed field of characteristic zero, `X` a smooth projective
connected curve over it with a chosen square root `θ` of its canonical bundle and `G = Spec H` a
connected reductive group (in the application, the Langlands dual of a pinned group).  A classifying
stack `pt/G` exists.  For any, let `LS = Maps(X_dR, pt/G)` and let `Rep_I = QCoh ((pt/G)_{X^I})`,
one for each non-empty finite set `I`.  These form a family over the opposite of surjections with
cartesian transition the restriction to diagonals.  The pullbacks `pr^*` from `QCoh(LS)` to the
`QCoh(LS × X^I_dR)` have left adjoints compatible with these transitions: a left adjoint `P`
relative to the base.  The family has a colimit in presentable infinity-categories along the left
adjoints of the restrictions, and the functors `V ↦ pr_! (ev_I^* V)` are the restrictions to its
terms of a colimit-preserving functor `L` to `QCoh(LS)`.  This functor has a fully faithful right
adjoint that preserves colimits.

Catalogue: qt-thm-w-gl-spectral-localisation
First proved or stated (we believe): Gaitsgory (2015), Outline of the proof of the geometric Langlands conjecture for GL_2 [first statement; result due to unpublished joint work of Gaitsgory and Lurie].
See more: glc-i-construction-functor p.10
Convention: infinity-categories are quasicategories, small means small in the universe of k, the colimit is any with the universal property; G is the dual group itself, any connected reductive group being one, so pinning and D_½, unused, are dropped; the square root θ of ω is kept and does not enter the claim. -/
theorem spectralLocalisation (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS : SSet.{u + 1} := Prestack.QCoh (localSystems X BG)
      let pRep := restrictionFamily.proj (spreadSheaves X BG)
      let pLS := restrictionFamily.proj (sheavesWithTuples X BG)
      ∃ (_ : LS.Quasicategory) (_ : (LS ⊗ surjectionBase.{u}).Quasicategory)
        (_ : (restrictionFamily (sheavesWithTuples X BG)).Quasicategory)
        (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨LS ⊗ surjectionBase.{u}, inferInstance⟩),
        IsRelativeLeftAdjoint pLS (snd LS surjectionBase.{u})
          (ObjectProperty.homMk (forgetPullback X BG)) P ∧
        ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X BG) ⟶ C.obj),
          IsFamilyColimit.{u} pRep j ∧
          ∃ L : C ⟶ (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}),
            SSet.PreservesSmallColimits.{u} L.hom ∧
            AreNaturallyEquivalentOver (snd LS surjectionBase.{u})
              (lift (j ≫ L.hom) pRep) (evaluationPullback X BG ≫ P.hom) ∧
            ∃ R : (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ C,
              Nonempty (Adjunction L R) ∧ IsFullyFaithful R.hom ∧
                SSet.PreservesSmallColimits.{u} R.hom := sorry

end LanglandsStatement

end

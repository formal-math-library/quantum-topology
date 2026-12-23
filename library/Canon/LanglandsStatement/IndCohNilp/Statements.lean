import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.ClassicalLanglands.Curve
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.PerfectStack
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.InfinityCat.TStructure
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Ind-coherent sheaves with nilpotent singular support

The category of the spectral side of geometric Langlands: coherent sheaves on the stack of local
systems with nilpotent singular support, their Ind-completion, and its description by smooth
descent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace LanglandsStatement

/-- Let `k` be an algebraically closed field of characteristic zero, `X` a smooth projective
connected curve over it and `G = Spec H` a connected reductive group (in the application, the
Langlands dual of a pinned group).  For any classifying stack `pt/G`, which exists, let
`LS = Maps(X_dR, pt/G)`, let `Nilp` be the global nilpotent cone and `Coh_Nilp` the full
subcategory of `QCoh(LS)` of the coherent sheaves with singular support in `Nilp`.

It contains the perfect sheaves and it is a stable idempotent complete subcategory: it is stable
and idempotent complete and its inclusion is exact.  An Ind-completion
`j : Coh_Nilp ⟶ IndCoh_Nilp` exists, and for any: there is a colimit-preserving extension `Ψ` of
the inclusion to `IndCoh_Nilp`, and for any such the objects with connective image are the
connective part of a t-structure and `Ψ` is an equivalence on the objects of cohomological
degrees at least `n`, for every `n`, the target having the t-structure of connective sheaves.

The coherent modules with singular support in `Nilp` on the affines smooth over `LS`, with
pullback along smooth maps as transitions, have a fibrewise Ind-completion, and for any, the
restriction of `Coh_Nilp` to these affines gives coCartesian sections of it, an infinity-category
equivalent to `IndCoh_Nilp` compatibly with that restriction.

Catalogue: qt-thm-w-gl-ind-coherent-sheaves-with-nilpotent-support
First proved or stated (we believe): Arinkin, Gaitsgory (2015), Singular support of coherent sheaves and the geometric Langlands conjecture.
See more: arinkin-gaitsgory-singular-support p.104
Convention: G is the dual group itself, any connected reductive group; IndCoh of an affine with support in N is Ind of coherent modules supported in N; a limit is the coCartesian sections; bounded below is read degree by degree; coconnective is the right orthogonal of connective. -/
theorem indCoh_nilpotentSupport (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let N := nilpotentSupport X H η
      let C := Prestack.supportedCoherent LS N
      let Q' := rightOrthogonal (Prestack.QCoh LS : SSet.{u + 1}) (Prestack.connectiveSheaves LS)
      (∀ x, Prestack.IsPerfectObject LS x → x ∈ C.obj (op ⦋0⦌)) ∧
      (SSet.IsStableCategory (C : SSet.{u + 1}) ∧ SSet.IsRightExact C.ι ∧
        SSet.IsLeftExact C.ι ∧ SSet.IsIdempotentComplete (C : SSet.{u + 1})) ∧
      IsTStructure (Prestack.QCoh LS : SSet.{u + 1}) (Prestack.connectiveSheaves LS) Q' ∧
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j) ∧
      (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints LS : SSet.{u + 1}))
          (i : (Prestack.supportedModules LS N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj LS N) q i) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j →
        (∃ Ψ : I ⟶ (Prestack.QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ ∧ AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
        (∀ Ψ : I ⟶ (Prestack.QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ → AreEquivalentFunctors (j ≫ Ψ) C.ι →
          let P := {x | Ψ.app (op ⦋0⦌) x ∈ Prestack.connectiveSheaves LS}
          let Q := rightOrthogonal I P
          IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
            (coconnectiveUpTo (Prestack.QCoh LS : SSet.{u + 1}) Q' (-n))) ∧
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints LS : SSet.{u + 1}))
          (i : (Prestack.supportedModules LS N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj LS N) q i →
          let L := coCartesianSections q (fst (Prestack.smoothPoints LS : SSet.{u + 1}) Δ[0])
          ∃ Θ : (C : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}),
            Θ ≫ L.ι ≫ fst _ _ =
                MonoidalClosed.curry (Prestack.supportedRestriction LS N ≫ i) ∧
              ∃ E : I ⟶ (L : SSet.{u + 1}),
                InfinityCat.IsEquivalence E ∧ AreEquivalentFunctors (j ≫ E) Θ := sorry

end LanglandsStatement

end

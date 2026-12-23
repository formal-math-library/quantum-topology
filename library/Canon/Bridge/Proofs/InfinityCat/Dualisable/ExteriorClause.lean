import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.InfinityFoundations.AdjointFunctor.Proofs
import Canon.Lemmas.InfinityCat.InterchangeExistence
import Canon.Lemmas.InfinityCat.PresentableMappingObjects
import Canon.Lemmas.InfinityCat.Proofs.CompactPoint
import Canon.Lemmas.InfinityCat.Proofs.ExteriorCompact
import Canon.Lemmas.InfinityCat.Proofs.ExternalEvaluationUniversal
import Canon.Lemmas.InfinityCat.Proofs.TensorCompactlyGenerated
import Canon.Lemmas.InfinityCat.UnitConstraintExistence

/-!
# Exterior products in a tensor product of Ind-completions

Let `U` be presentable stable with evaluation at `S` an equivalence out of the colimit-preserving
functors, as for spectra and the sphere, and let `P : A × B ⟶ T` be a tensor product of
Ind-completions of small infinity-categories that are presentable and stable.  Then the exterior
products of generators are compact generators of `T`, and for them the exterior product of two
evaluations of mapping objects exists and is again one.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2.

## Main results

* `InfinityCat.isCompactlyGeneratedBy_exteriorProducts`: the generation.
* `InfinityCat.exteriorEvaluations_isMappingObject`: the mapping objects.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {U C₀ D₀ A B T : SSet.{w + 1}} [Quasicategory U] [Quasicategory A] [Quasicategory B]
  {S : U _⦋0⦌}

/-- A colimit-preserving functor out of `U` that sends `S` to a generator of an Ind-completion has
a right adjoint that preserves small colimits. -/
theorem exists_adjunction_of_edge_generator (hUp : IsPresentable.{w} U)
    (hUs : SSet.IsStableCategory U)
    (hfilt : ∀ (D : SSet.QCat.{w + 1}) (F : (⟨U, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ D)
      (G : D ⟶ ⟨U, inferInstance⟩), IsPresentable.{w} D.obj → SSet.IsStableCategory D.obj →
        InfinityCat.Adjunction F G → SSet.PreservesSmallColimits.{w} F.hom →
          SSet.IsCardinalCompact.{w} ℵ₀ (F.hom.app _ S) → PreservesFilteredColimits.{w} G.hom)
    [∀ n, Small.{w} (C₀.obj n)] {j : C₀ ⟶ A} (hj : IsIndCompletion.{w} j)
    (hAp : IsPresentable.{w} A) (hAs : SSet.IsStableCategory A)
    {F : (⟨U, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ ⟨A, inferInstance⟩}
    (hF : SSet.PreservesSmallColimits.{w} F.hom) {c : C₀ _⦋0⦌}
    (e : Edge (F.hom.app _ S) (j.app _ c)) (he : IsInvertibleEdge e) :
    ∃ (G : (⟨A, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ ⟨U, inferInstance⟩)
      (_ : InfinityCat.Adjunction F G), SSet.PreservesSmallColimits.{w} G.hom := by
  obtain ⟨G, hG⟩ := ((InfinityFoundations.adjointFunctorTheorem_proved.1 U A hUp hAp F.hom).1).2 hF
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := ObjectProperty.homMk G) hG
  obtain ⟨_, _, -, -, hjc, -⟩ := id hj
  exact ⟨ObjectProperty.homMk G, adj, adj.preservesSmallColimits_of_isIndCompletion hUs hAs
    (hasSmallFillers_of_locallySmall hUp.2.1) hAp.1 hAp.2.1 (fun _ => inferInstance) hj
    (hfilt _ F _ hAp hAs adj hF (isCardinalCompact_of_vertexIso (nonempty_hoIso_of_edge e he)
      (hjc c)))⟩

variable [∀ n, Small.{w} (C₀.obj n)] [∀ n, Small.{w} (D₀.obj n)]
  (hev : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E →
    SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S))
  (hUp : IsPresentable.{w} U) (hUs : SSet.IsStableCategory U)
  (hfilt : ∀ (D : SSet.QCat.{w + 1}) (F : (⟨U, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ D)
    (G : D ⟶ ⟨U, inferInstance⟩), IsPresentable.{w} D.obj → SSet.IsStableCategory D.obj →
      InfinityCat.Adjunction F G → SSet.PreservesSmallColimits.{w} F.hom →
        SSet.IsCardinalCompact.{w} ℵ₀ (F.hom.app _ S) → PreservesFilteredColimits.{w} G.hom)
  {j : C₀ ⟶ A} {k : D₀ ⟶ B} (hj : IsIndCompletion.{w} j) (hk : IsIndCompletion.{w} k)
  (hAp : IsPresentable.{w} A) (hAs : SSet.IsStableCategory A) (hBp : IsPresentable.{w} B)
  (hBs : SSet.IsStableCategory B) {P : A ⊗ B ⟶ T} (hP : IsStableTensorProduct.{w} P)

include hev hUp hUs hfilt hj hk hAp hAs hBp hBs hP

/-- **Exterior products of generators are compact generators.** -/
theorem isCompactlyGeneratedBy_exteriorProducts :
    IsCompactlyGeneratedBy.{w} T
      (P.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))) := by
  obtain ⟨⟨_, hTp⟩, -⟩ := id hP
  let U' : SSet.QCat.{w + 1} := ⟨U, inferInstance⟩
  let A' : SSet.QCat.{w + 1} := ⟨A, inferInstance⟩
  let B' : SSet.QCat.{w + 1} := ⟨B, inferInstance⟩
  let T' : SSet.QCat.{w + 1} := ⟨T, inferInstance⟩
  let P' : TwoCells.timesQCat A' B' ⟶ T' := ObjectProperty.homMk P
  obtain ⟨a, η, ha, hη⟩ := exists_isUnitConstraint (S := S) hBp (hev B inferInstance hBp hBs)
  refine IsStableTensorProduct.isCompactlyGeneratedBy (P := P') hP hAs hj hk fun c d => ?_
  obtain ⟨f, hf, e, he⟩ := exists_cocontinuous_of_isEquivalence_evalAt S
    (hev A inferInstance hAp hAs) (j.app _ c)
  let F : U' ⟶ A' := ObjectProperty.homMk f
  obtain ⟨G, adj, hG⟩ := exists_adjunction_of_edge_generator hUp hUs hfilt hj hAp hAs (F := F) hf
    e he
  obtain ⟨_, _, -, -, hkc, -⟩ := id hk
  exact IsStableTensorProduct.isCardinalCompact_app_of_point (U := U') (C := A') (D := B')
    (T := T') (a := ObjectProperty.homMk a) (P := P')
    (isStableTensorProduct_of_unit ha ⟨η, hη⟩ hBp hBs hev) hP ⟨η, hη⟩ adj hf hG e he (hkc d)

/-- **Mapping objects of exterior products.**  For exterior products of generators mapping objects
exist and the exterior products of their evaluations are evaluations. -/
theorem exteriorEvaluations_isMappingObject
    {aU : U ⊗ U ⟶ U} {ηU : U ⊗ Δ[1] ⟶ U} {aA : U ⊗ A ⟶ A} {ηA : A ⊗ Δ[1] ⟶ A}
    {aB : U ⊗ B ⟶ B} {ηB : B ⊗ Δ[1] ⟶ B} {aT : U ⊗ T ⟶ T} {ηT : T ⊗ Δ[1] ⟶ T}
    (hu : PreservesColimitsInEachVariable.{w} aU) (ha : PreservesColimitsInEachVariable.{w} aA)
    (hb : PreservesColimitsInEachVariable.{w} aB) (ht : PreservesColimitsInEachVariable.{w} aT)
    (hηU : IsUnitConstraint S aU ηU) (hηA : IsUnitConstraint S aA ηA)
    (hηB : IsUnitConstraint S aB ηB) (hηT : IsUnitConstraint S aT ηT)
    (x x' : A _⦋0⦌) (y y' : B _⦋0⦌)
    (hx : x ∈ Set.range (j.app (op ⦋0⦌))) (hy : y ∈ Set.range (k.app (op ⦋0⦌))) :
    (∃ M ev, IsMappingObject aA x (M := M) (y := x') ev) ∧
      (∃ N ev, IsMappingObject aB y (M := N) (y := y') ev) ∧
      ∀ (M N : U _⦋0⦌) (evA : SSet.Edge (aA.app (op ⦋0⦌) (M, x)) x')
        (evB : SSet.Edge (aB.app (op ⦋0⦌) (N, y)) y'),
        IsMappingObject aA x evA → IsMappingObject aB y evB →
          (∃ ε, IsExternalEvaluation.IsComposite S aU ηU aA ηA aB ηB aT ηT P evA evB ε) ∧
          ∀ ε, IsExternalEvaluation.IsComposite S aU ηU aA ηA aB ηB aT ηT P evA evB ε →
            IsMappingObject aT (P.app (op ⦋0⦌) (x, y)) ε := by
  obtain ⟨⟨_, hTp⟩, hTs, hPc, -⟩ := id hP
  refine ⟨IsPresentable.exists_isMappingObject hUp hAp ha x x',
    IsPresentable.exists_isMappingObject hUp hBp hb y y', fun M N evA evB hA hB => ?_⟩
  let U' : SSet.QCat.{w + 1} := ⟨U, inferInstance⟩
  let A' : SSet.QCat.{w + 1} := ⟨A, inferInstance⟩
  let B' : SSet.QCat.{w + 1} := ⟨B, inferInstance⟩
  let T' : SSet.QCat.{w + 1} := ⟨T, inferInstance⟩
  refine ⟨exists_isComposite (U := U') (C := A') (D := B') (T := T')
    (exists_isInterchange (hev T inferInstance hTp hTs) hu ha hb ht hPc hηU hηA hηB hηT) evA evB,
    fun ε hε => ?_⟩
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  obtain ⟨eA, heA⟩ := hηA.exists_edge_tensorWith (j.app _ c)
  obtain ⟨eB, heB⟩ := hηB.exists_edge_tensorWith (k.app _ d)
  let FA : U' ⟶ A' := ObjectProperty.homMk (tensorWith aA (j.app _ c))
  let FB : U' ⟶ B' := ObjectProperty.homMk (tensorWith aB (k.app _ d))
  obtain ⟨GA, adjA, hGA⟩ :=
    exists_adjunction_of_edge_generator hUp hUs hfilt hj hAp hAs (F := FA) (ha.1 _) eA heA
  obtain ⟨GB, adjB, hGB⟩ :=
    exists_adjunction_of_edge_generator hUp hUs hfilt hk hBp hBs (F := FB) (hb.1 _) eB heB
  exact IsExternalEvaluation.IsComposite.isMappingObject (U := U') (A := A') (B := B') (T := T')
    (isStableTensorProduct_of_unit hu ⟨ηU, hηU⟩ hUp hUs hev) hP (ht.1 _) adjA hGA adjB hGB hA hB hε

end InfinityCat

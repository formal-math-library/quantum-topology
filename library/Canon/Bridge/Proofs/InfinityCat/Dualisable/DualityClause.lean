import Canon.Bridge.Proofs.InfinityCat.Dualisable.PairingEquivalence
import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.InfinityFoundations.AdjointFunctor.Proofs
import Canon.Lemmas.InfinityCat.Proofs.CompactPoint
import Canon.Lemmas.InfinityCat.Proofs.DualityPairing
import Canon.Lemmas.InfinityCat.Proofs.PointsConservative
import Canon.Lemmas.InfinityCat.Proofs.TensorCompactlyGenerated

/-!
# The pairing of Ind-completions exhibits a duality

Let `U` be presentable stable with evaluation at `S` an equivalence out of the colimit-preserving
functors, as for spectra and the sphere.  Let `j : X ⟶ A` and `j' : X' ⟶ A'` be Ind-completions
with `A` presentable stable and `j` right exact, and let the transpose of `m` exhibit the right
exact functors `X ⟶ U` as the Ind-completion of `X'`.  Then a bicocontinuous extension of `m`
satisfies the triangle identities of a duality: the points of `U` at the generators have jointly
conservative cocontinuous right adjoints and exterior products generate, so composition of
colimit-preserving functors is a tensor product, and the pairing is perfect.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.3.2.

## Main result

* `InfinityCat.exists_hasTriangleIdentities_of_isBicocontinuousExtension`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry pre)
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

variable {U X X' A A' : SSet.{w + 1}} [Quasicategory U] [Quasicategory X] [Quasicategory A]
  [Quasicategory A'] {S : U _⦋0⦌}

/-- **The pairing of Ind-completions satisfies the triangle identities**, for any unital actions
of `U`. -/
theorem exists_hasTriangleIdentities_of_isBicocontinuousExtension
    (hev : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E →
      SSet.IsStableCategory E →
        IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S))
    (hUp : IsPresentable.{w} U) (hUs : SSet.IsStableCategory U)
    (htens : ∀ (B D : SSet.{w + 1}) (_ : B.Quasicategory) (_ : D.Quasicategory),
      IsPresentable.{w} B → SSet.IsStableCategory B → IsPresentable.{w} D →
        SSet.IsStableCategory D →
          ∃ (T : SSet.{w + 1}) (P : B ⊗ D ⟶ T), IsStableTensorProduct.{w} P)
    (hfun : ∀ (B D : SSet.{w + 1}) (_ : B.Quasicategory) (_ : D.Quasicategory),
      IsPresentable.{w} B → SSet.IsStableCategory B → IsPresentable.{w} D →
        SSet.IsStableCategory D →
          IsPresentable.{w} (fullSubcomplex _ (cocontinuousMaps.{w} B D) : SSet.{w + 1}) ∧
            SSet.IsStableCategory (fullSubcomplex _ (cocontinuousMaps.{w} B D) : SSet.{w + 1}))
    (hfilt : ∀ (D : SSet.QCat.{w + 1}) (F : (⟨U, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ D)
      (G : D ⟶ ⟨U, inferInstance⟩), IsPresentable.{w} D.obj → SSet.IsStableCategory D.obj →
        InfinityCat.Adjunction F G → SSet.PreservesSmallColimits.{w} F.hom →
          SSet.IsCardinalCompact.{w} ℵ₀ (F.hom.app _ S) → PreservesFilteredColimits.{w} G.hom)
    (hX : SSet.HasFiniteColimits X) [∀ n, Small.{w} (X.obj n)] [Small.{w} (X' _⦋0⦌)]
    {j : X ⟶ A} {j' : X' ⟶ A'} (hj : IsIndCompletion.{w} j) (hj' : IsIndCompletion.{w} j')
    (hjr : SSet.IsRightExact j) (hAp : IsPresentable.{w} A) (hAs : SSet.IsStableCategory A)
    {m : X' ⊗ X ⟶ U} {e : A' ⊗ A ⟶ U} (he : IsBicocontinuousExtension.{w} j' j m e)
    (hm : ∃ f : X' ⟶ rightExactFunctors X U,
      f ≫ (rightExactFunctors X U).ι = curry ((β_ X X').hom ≫ m) ∧ IsIndCompletion.{w} f)
    {aA : U ⊗ A ⟶ A} {aA' : U ⊗ A' ⟶ A'} (haA : PreservesColimitsInEachVariable.{w} aA)
    (hηA : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 A) ≫ aA) (𝟙 A))
    (haA' : PreservesColimitsInEachVariable.{w} aA')
    (hηA' : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 A') ≫ aA') (𝟙 A')) :
    ∃ (T : SSet.{w + 1}) (P : A ⊗ A' ⟶ T) (u : T _⦋0⦌),
      IsStableTensorProduct.{w} P ∧ HasTriangleIdentities.{w} P aA aA' e u := by
  have hR := hj.exists_isEquivalence_rightExact (E := U) hX hjr
    (hasSmallFillers_of_locallySmall hAp.2.1) hUp
  obtain ⟨k, hk, hke⟩ := exists_isEquivalence_pairing hj' hUp.1 hR he hm
  refine exists_hasTriangleIdentities_of_isEquivalence hev hUp hUs hAp hAs e he.1 k hk hke ?_
    haA hηA haA' hηA'
  let U' : SSet.QCat.{w + 1} := ⟨U, inferInstance⟩
  let A₀ : SSet.QCat.{w + 1} := ⟨A, inferInstance⟩
  let W : SSet.{w + 1} := (fullSubcomplex _ (cocontinuousMaps.{w} A U) : SSet.{w + 1})
  have : Quasicategory W := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{w + 1}))
  obtain ⟨hWp, hWs⟩ := hfun A U inferInstance inferInstance hAp hAs hUp hUs
  obtain ⟨hMp, hMs⟩ := hfun A A inferInstance inferInstance hAp hAs hAp hAs
  have haft : ∀ (Y Z : SSet.QCat.{w + 1}) (F : Y ⟶ Z), IsPresentable.{w} Y.obj →
      IsPresentable.{w} Z.obj → SSet.PreservesSmallColimits.{w} F.hom →
        ∃ G, Nonempty (InfinityCat.Adjunction F G) := fun Y Z F hY hZ hF => by
    obtain ⟨G, hG⟩ :=
      ((InfinityFoundations.adjointFunctorTheorem_proved.1 Y.obj Z.obj hY hZ F.hom).1).2 hF
    exact ⟨ObjectProperty.homMk G,
      IsLeftAdjoint.nonempty_adjunction (F := F) (G := ObjectProperty.homMk G) hG⟩
  -- the points at the generators
  have hpt : ∀ a : X _⦋0⦌, ∃ (F : U' ⟶ A₀) (G : A₀ ⟶ U'),
      Nonempty (InfinityCat.Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
        SSet.PreservesSmallColimits.{w} G.hom ∧
          ∃ ε : Edge (F.hom.app _ S) (j.app _ a), IsInvertibleEdge ε := fun a => by
    obtain ⟨f, hf, ε, hε⟩ := exists_cocontinuous_of_isEquivalence_evalAt S
      (hev A inferInstance hAp hAs) (j.app _ a)
    let F : U' ⟶ A₀ := ObjectProperty.homMk f
    obtain ⟨G, ⟨adj⟩⟩ := haft U' A₀ F hUp hAp hf
    obtain ⟨_, _, -, -, hjc, -⟩ := id hj
    have hFc : SSet.IsCardinalCompact.{w} ℵ₀ (F.hom.app _ S) :=
      isCardinalCompact_of_vertexIso (nonempty_hoIso_of_edge ε hε) (hjc a)
    exact ⟨F, G, ⟨adj⟩, hf, adj.preservesSmallColimits_of_isIndCompletion hUs hAs
      (hasSmallFillers_of_locallySmall hUp.2.1) hAp.1 hAp.2.1 (fun _ => inferInstance) hj
      (hfilt A₀ F G hAp hAs adj hf hFc), ε, hε⟩
  choose F G hadj hF hG hε using hpt
  refine isStableTensorProduct_compositionHom (U := U') (A := A₀) (C := A₀) hev hUp hUs hAp hAs
    hWp hWs hMp hMs (htens A W inferInstance inferInstance hAp hAs hWp hWs) haft F G
    (fun a => (hadj a).some) hF hG
    (fun {x y} s hs => hj.isInvertibleEdge_of_map S (fun a => (hadj a).some) hε s hs)
    (fun Q hQ hcQ x => ?_) (fun T P hP Q hQ hcQ x => ?_)
  · obtain ⟨_, _, -, -, -, hgen⟩ := id hj
    refine hgen (· ∈ Q) (fun a => ?_) (fun K hK p c _ hc hk' => ?_) x
    · obtain ⟨ε, hε⟩ := hε a
      exact StableGeneration.prop_of_iso (P := fun t => t ∈ Q) hcQ
        (nonempty_hoIso_of_edge ε hε).some (hQ a S)
    · refine hcQ K hK _ _ (isColimitCocone_of_sset hc) fun i => ?_
      rw [ι₀_coconeCylinder]
      exact hk' i
  · obtain ⟨⟨hTq, -⟩, -⟩ := id hP
    let T₀ : SSet.QCat.{w + 1} := ⟨T, hTq⟩
    let B₀ : SSet.QCat.{w + 1} := ⟨A', inferInstance⟩
    let P' : TwoCells.timesQCat A₀ B₀ ⟶ T₀ := ObjectProperty.homMk ((A ◁ k) ≫ P)
    have hP' : IsStableTensorProduct.{w} (C := A₀.obj) (D := B₀.obj) P'.hom :=
      IsStableTensorProduct.precomp_equivalence_right (X := A) (Y := W) (P := P) hP hke
    exact IsStableTensorProduct.forall_of_generators (P := P') hP' hAs hj hj'
      (Q := fun t => t ∈ Q) (fun c d => hQ _) (fun K hK p c hc hk' =>
        hcQ K hK _ _ (isColimitCocone_of_sset hc) fun i => by
          rw [ι₀_coconeCylinder]
          exact hk' i) x

end InfinityCat

/-
Freed and Teleman's Theorem A′.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedBijection
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.FibrantRegularFactor
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RegularImageFactor
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.Assembly
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.ExactFactors
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.MonadAgreement
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.MonadsAgree
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory

/-!
# Theorem A′

In a fusion tensor cocomplete target idempotents split over `Fus`, and the value at the point of a
nonzero boundary theory over a modular circle value has an exact factor of regular value. So this
value is a regular module category and the theory is that of its endomorphisms.

## Main results

* `HigherFusion.FusEmbedding.splitsOverFus`: idempotents split over `Fus`.
* `HigherFusion.turaevViro_of_nonzero_boundary_proved`: Theorem A′.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

set_option maxHeartbeats 1600000 in
-- the fibrant model is compared at the dimensions `0 + 3` and `3`
/-- **Idempotents split over `Fus`** in a fusion tensor cocomplete 3-category. -/
theorem FusEmbedding.splitsOverFus {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) (hN : IsNCategory (C.obj (1 : ℕ)))
    (hco : E.IsFusionTensorCocomplete) : E.SplitsOverFus :=
  E.splitsOverFus_of_homotopic_monads hco fun _ _ _ _ hd hzz he f hf =>
    E.exists_monad_agreement hN
      (fun G aL av hG hy ν' h => hasWhiskerBijection_pairedModule
        (isInjectivelyFibrant_fibrantModel (E.part_complete.2 (1 : ℕ)))
        (isCompleteNFoldSegal_fibrantModel (E.part_complete.2 (1 : ℕ)))
        (E.isNCategory_fibrantModel_part hN) G aL av hG hy ν' h)
      (fun {_ _ _} hu {_} hm {_} hf W H hH hmul hadj =>
        E.exists_regularFactor_fibrantPart hu hm hf W H hH hmul hadj)
      hd hzz he f hf

set_option maxHeartbeats 1600000 in
-- the implicit arguments at `n := 0` are compared with those at `3`
/-- **Theorem A′ of Freed and Teleman.**

Route: Freed–Teleman's §3.3, rearranged. Their fusion category `Φ` of boundary line operators and
its properties are those of Theorem A: it is a fusion category, their Proposition 3.3, by
`HigherFusion.FusEmbedding.exists_boundaryInput`, and `F(S¹_b)` is its centre by
`HigherFusion.FusEmbedding.isCentreOf_endCategory`. That a boundary theory with value zero at the
point is zero, for which they cite the cobordism hypothesis with singularities, is
`HigherFusion.FusEmbedding.not_subsingleton_end_of_isNonzeroBoundaryTheory`. Where they form
`g = β(+) ∘_Φ Φ` and `h = Φ ∘_Φ β(+)ᴿ` and show them inverse, here `β(+)` is compared with an arrow
of regular value that is an exact factor of it
(`HigherFusion.FusEmbedding.exists_exactFactor_of_regularFactors`, with the regular factors of
`HigherFusion.FusEmbedding.exists_regularFactor_of_image`); the idempotent of this factor splits in
the target (`HigherFusion.FusEmbedding.splitsOverFus`). The relative tensor products over a fusion
category enter only there, as colimits of bar resolutions, after the monad of the adjunction is
identified with that of a regular arrow (`HigherFusion.FusEmbedding.exists_monad_agreement`,
`HigherFusion.hasWhiskerBijection_pairedModule`). So neither (3.41), (3.42) nor the Morita
equivalence of Lemma 3.23 is used; nor is Lemma 3.14, that `F(S⁰)` is indecomposable, in whose place
the centre of `Φ` has a simple unit (`HigherFusion.simple_unit_drinfeldCenter_of_isCentreOf`). By
the cobordism hypothesis (`HigherBord.cobordism_hypothesis_framed_proved`) every theory with value
`Φ` at the point is equivalent to `F`, so the given boundary theory is one over each of them
(`HigherFusion.turaevViro_of_reconstruction`). -/
theorem turaevViro_of_nonzero_boundary_proved :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      (∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        E.IsAlgebraObjectAtUnit Φ) ∧
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
        (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsFusionTensorCocomplete →
        IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
          ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
        IsFusionCat Ξ → E.IsObjValue Ξ s →
        (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
          (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B) ∧
        ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
          [BraidedCategory B],
          E.IsCircleValue F B →
            (∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ) →
          ∀ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
            IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
            ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
              (Φ : FinTensorCat.{0, 0, 1} ℂ),
              E.IsPartBoundaryValue Zb f ∧ IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f ∧
                (∃ T, E.IsTuraevViroTheory Φ T) ∧
                ∀ T, E.IsTuraevViroTheory Φ T →
                  IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) F T ∧
                    ∃ Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
                      IsEquivalentObj (symmMonoidalFun (freeBoundaryBord 2) C) Zb Zb' ∧
                        IsFramedBoundaryTheory Zb' T ∧ E.IsRegularBoundaryValue Zb' Φ :=
  turaevViro_of_exactFactor
    (fun _ _ _ E _ _ _ hs _ hv _ _ _ _ _ _ hB hmod _ _ _ _ _ _ _ _ ha hb hΦ hEnd =>
      E.exists_exactFactor_of_regularFactors hs hv hB hmod ha hb hΦ hEnd
        fun {_ _} hu m {_ _} hΦ' hf' {_} G _ _ hmul hone =>
          E.exists_regularFactor_of_image hu m hΦ' hf' G hmul hone)
    fun _ _ hN E hco => E.splitsOverFus hN hco

end HigherFusion

end

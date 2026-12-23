import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse
import Canon.CobordismLurie.FibrewiseBounded.Proofs
import Canon.CobordismLurie.LiftedFramed.Proofs.Bordisms
import Canon.CobordismLurie.LiftedFramed.Statements
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive
import Canon.Lemmas.CobordismLurie.LiftedStructureGroup.Values

/-!
# The framed cobordism hypothesis in the terms of the source, for targets of any size: proof

## Main results

* `CobordismLurie.framed_cobordism_hypothesis_any_universe_proved`: the theorem.
-/

universe w

open CategoryTheory Opposite HigherCat HigherBord

namespace CobordismLurie

-- The instances that the statement elaborates to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The framed cobordism hypothesis in the terms of the source, for targets of any size.

Route: Lurie's Theorem 2.4.6 with Remark 2.4.8, in the library's form for uncompleted bordisms, is
`HigherBord.cobordism_hypothesis_framed_proved`, and completion does not change the functors into
complete targets (`Completion.isWeakEquivalence_funPrecomp_app`). Example 2.3.23, that the bordism
category has duals, and its existence are
`LiftedFramed.isSymmetricMonoidalComplete_and_hasDuals_of_framed` and
`LiftedFramed.exists_isCompletion_liftGamma_of_framed`: a completion of the lifted bordisms is the
lift of a small one. The part with duals of Claim 2.3.19 is
`DualizablePart.exists_universalPart_any_universe`. Departures: the source says nothing of the
size of the target, and a target of any universe is reduced to small subdiagrams by
`AnyUniverse.isEssentiallyConstant_liftedFramedTheories` and
`AnyUniverse.isWeakEquivalence_liftedEvalPoint`; fibrewise bounded bordisms are compared with
uniformly bounded ones by `isWeakEquivalence_toFib_proved`, and recursive duals with the library's
by `hasDuals_iff_hasDualsRec`; Remark 2.4.8 is obtained at every level from the universal property
on objects by `Completion.isWeakEquivalence_funPostcomp_app_of_core`, as both functor categories
are essentially constant. -/
theorem framed_cobordism_hypothesis_any_universe_proved (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
      ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (i : Cfd ⟶ C), IsDualPartRec i) ∧
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B) (hk : IsCompletionOfGamma k),
        (∃ hB : IsSymmetricMonoidalComplete B, HasDualsRec B hB) ∧
        (∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C),
          HasDualsRec C hC →
            IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            IsWeakEquivalence (liftedEvalFramedPointAlong k hk C)) ∧
        ∀ (C Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (i : Cfd ⟶ C),
          IsSymmetricMonoidalComplete C → IsDualPartRec i →
            ∀ K, IsWeakEquivalence ((funPostcomp B i).app K) := by
  have ht := (isWeakEquivalence_toFib_proved n).2
  refine ⟨?_, fun C hC => ?_, fun B k hk => ?_⟩
  · obtain ⟨B₀, k, hk, hB₀, -⟩ :=
      LiftedFramed.exists_isCompletion_liftGamma_of_framed.{w} _ ht hn
    exact ⟨_, k, hk, AnyUniverse.isSymmetricMonoidalComplete_liftGamma_iff.2 hB₀⟩
  · obtain ⟨Cfd, p, hfd, hdfd, huniv, -⟩ :=
      DualizablePart.exists_universalPart_any_universe n hn C hC
    exact ⟨Cfd, p, ⟨hfd, (hasDuals_iff_hasDualsRec hn hfd).1 hdfd⟩,
      fun D hD hd => huniv D hD ((hasDuals_iff_hasDualsRec hn hD).2 hd)⟩
  obtain ⟨hB, hBd⟩ :=
    LiftedFramed.isSymmetricMonoidalComplete_and_hasDuals_of_framed _ ht hn hk
  have hBd' := (hasDuals_iff_hasDualsRec hn hB).1 hBd
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  -- the lift of the comparison with uniformly bounded bordisms, followed by the completion
  let t := Functor.whiskerRight (PBordFrGamma.toFib n n)
    ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})
  have hk : IsCompletionOfGamma (t ≫ j ≫ i) := ⟨P, t ≫ j, i, Category.assoc _ j i,
    fun m K => (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (ht m K)).comp
      (hj m K), hi⟩
  have hec := fun {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (hD : IsSymmetricMonoidalComplete D) =>
      AnyUniverse.isEssentiallyConstant_liftedFramedTheories hn hD
  refine ⟨⟨hB, hBd'⟩, fun C hC hd => ?_, fun C Cfd p hC hp K => ?_⟩
  · have h := Completion.isCompleteNFoldSegal_and_isEssentiallyConstant hk hC (hec hC)
    refine ⟨h.1, h.2, ?_⟩
    refine Eq.mpr (congrArg (fun f => IsWeakEquivalence f)
      (evalObj_comp_funPrecomp (j ≫ i) C _)) ?_
    exact (Completion.isWeakEquivalence_evalObj_iff hk hC
      (ULift.up (HigherBord.PBordFrGamma.point n))).2
      (AnyUniverse.isWeakEquivalence_liftedEvalPoint hC ((hasDuals_iff_hasDualsRec hn hC).2 hd))
  · obtain ⟨⟨hfd, -⟩, huniv⟩ := hp
    exact Completion.isWeakEquivalence_funPostcomp_app_of_core hk hfd hC p (hec hfd) (hec hC)
      (huniv B hB hBd') K

end CobordismLurie

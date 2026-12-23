/-
Theorem A′ of Freed and Teleman for an invertible value at the bounding circle: proof.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.DoubleLoops
import Canon.HigherFusion.GappedBoundary.Proofs.InvertibleNondegenerate
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.Main
import Canon.FurtherTheorems.GappedBoundary.Statements
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Theories with an invertible circle value and a nonzero boundary: proof

An invertible value at the bounding circle is a fusion category with trivial Müger centre. No
pivotal structure on it is needed to find an exact factor of regular value of the boundary value at
the point, and in a fusion tensor cocomplete target the boundary value then has this regular value
itself. So the theory is the Turaev–Viro theory of the endomorphisms.

## Main results

* `FurtherTheorems.GappedBoundary.exists_exactFactor_of_hasTrivialMugerCenter`: the exact factor.
* `FurtherTheorems.GappedBoundary.turaevViro_of_invertible_circleValue_proved`: Theorem A′ for an
  invertible circle value.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram TensorCat HigherFusion
open BraidedDualizability.Reading FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherTheorems.GappedBoundary

-- The implicit arguments of the general lemmas at `n := 0` are slow to unify with `3`.
set_option maxHeartbeats 1600000 in
/-- **Exact factors over a non-degenerate circle value.** When the value at the bounding circle is a
fusion category with trivial Müger centre, a 1-morphism of the fully dualizable part from a unit to
an object over `F(+)`, with fusion endomorphisms, has an exact factor whose value is the regular
module of a fusion category. -/
theorem exists_exactFactor_of_hasTrivialMugerCenter {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {s : (C.obj (1 : ℕ)).Obj} {Ξ : FinTensorCat.{0, 0, 1} ℂ}
    (hs : IsTensorObj C
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s)
    (hv : E.IsObjValue Ξ s) {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] (hcv : E.IsCircleValue F B)
    (hB : HasTrivialMugerCenter B) {a b : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (ha : IsUnitObj E.part a) (hb : E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hΦ : IsFusionCat Φ) (hEnd : E.IsEndCategory Φ.carrier f) :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (r : ((E.part.obj (1 : ℕ)).homSpace a p).Obj), IsFusionCat Ψ ∧
        E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)) ∧
        IsExactFactor (n := 0) (E.part_complete.2 (1 : ℕ)) f r := by
  have := simple_unit_drinfeldCenter_of_isCentreOf (E.isCentreOf_endCategory hcv hB ha hb hΦ hEnd)
  have hnz := E.not_subsingleton_end_of_isEndCategory hΦ hEnd
  obtain ⟨g, adjf, -, -, hsec⟩ :=
    E.exists_hasSection hΦ hEnd (hcv.isLoopCategory hb)
  have hd : HasDuals E.part :=
    ((isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1 E.isPart.2.1.2).2
  obtain ⟨b', ⟨hbb⟩⟩ := exists_exactPairing_left E.part_complete hd b
  obtain ⟨m, hm⟩ := E.exists_obj_iso_tensor_of_isObjLift hs hv hb hbb
  obtain ⟨k, hk⟩ := E.exists_hasUnitCorner ha hbb m hm f hnz
  obtain ⟨p, r, ⟨Ψ, hΨ, hr⟩, h⟩ := exists_exactFactor_of_factors (n := 0)
    (E.part_complete.2 (1 : ℕ)) adjf hsec
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2)
    (admitsAdjointCells_homSpace E.isPart.2.1.2)
    (fun K => E.isIdempotentComplete_hoCat_end hbb m hm K)
    (fun _ _ _ h => E.comp_eq_id_symm_hom ha h)
    (fun h => E.eq_of_forall_unit_whiskerRight ha h) hk
    (fun h => E.exists_split_idRetractClass ha m h)
    (fun p r => ∃ Ψ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Ψ ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p) r)))
    (fun W G hG hG' hmul hone => by
      dsimp only [Nat.reduceAdd] at W G hG hG' hmul hone ⊢
      obtain ⟨Ψ, p, r, π, φ, H, hΨ, hr, hF, hF', hH, hi, hi'⟩ :=
        E.exists_regularFactor_of_image ha m hΦ hEnd G hmul hone
      exact ⟨p, r, π, φ, H, ⟨Ψ, hΨ, hr⟩, hF, hF', hH, hi, hi'⟩)
    (fun p r hP K hK hKm hK₁ => by
      dsimp only [Nat.reduceAdd] at p r K hK hKm hK₁ ⊢
      obtain ⟨Ψ, hΨ, hr⟩ := hP
      exact E.exists_hasSection_of_classes hΦ hEnd hΨ hr K hKm hK₁)
    fun p r π π' adjπ hu W φ H hF hF' hH => E.exists_exact_unit ha adjπ hu φ H hH
  exact ⟨Ψ, p, r, hΨ, hr, h⟩

set_option maxHeartbeats 1600000 in
-- The implicit arguments at `n := 0` are compared with those at `3`.
/-- **Theorem A′ of Freed and Teleman for an invertible circle value.**

Route: Freed–Teleman's §3.3, rearranged as in the proof for a modular circle value,
`HigherFusion.turaevViro_of_nonzero_boundary_proved`. Proposition 3.3 and Remark 3.7, fusion
endomorphisms of `β(+)`, are `HigherFusion.FusEmbedding.exists_boundaryInput`. The cited equivalence
of invertibility with non-degeneracy is
`HigherFusion.IsInvertibleBraidedCategory.hasTrivialMugerCenter`; that the circle value is then a
fusion category is `HigherFusion.IsInvertibleBraidedCategory.isFusion`, from
`HigherFusion.FusEmbedding.IsCircleValue.isMultifusion`. Theorem A enters as
`HigherFusion.FusEmbedding.isCentreOf_endCategory`.
Departures: the maps `g` and `h` of (3.36) and (3.37), the identities (3.38) to (3.42) and Lemma
3.23 are not used. Instead `β(+)` has an exact factor of regular value
(`exists_exactFactor_of_hasTrivialMugerCenter`), whose idempotent splits in a fusion tensor
cocomplete target (`HigherFusion.FusEmbedding.splitsOverFus`), so that `β(+)` itself is the regular
module of its endomorphisms (`HigherFusion.FusEmbedding.regularValue_of_isExactFactor`). The
equivalence of theories with the same value at the point is the cobordism hypothesis, as in the
source (`HigherFusion.FusEmbedding.isEquivalentObj_of_isObjValue_evalPoint`). -/
theorem turaevViro_of_invertible_circleValue_proved :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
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
          E.IsCircleValue F B → IsInvertibleBraidedCategory ℂ B →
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
                        IsFramedBoundaryTheory Zb' T ∧ E.IsRegularBoundaryValue Zb' Φ := by
  intro C hC hN E F s Ξ hco hs _ hv
  refine ⟨E.exists_isCircleValue F, fun B _ _ _ _ _ hB hinv Zb hZ hnz => ?_⟩
  have := hB.isMultifusion
  have := hinv.isFusion
  obtain ⟨a, b, f, Φ, hf, ha, hb, hΦ, hEnd⟩ := E.exists_boundaryInput hZ hnz
  obtain ⟨Ψ, p, r, hΨ, hr, h⟩ := exists_exactFactor_of_hasTrivialMugerCenter E hs hv hB
    hinv.hasTrivialMugerCenter ha hb hΦ hEnd
  obtain ⟨hE, hval⟩ := E.regularValue_of_isExactFactor (E.splitsOverFus hN hco) hs hv hΨ hb hr h
  obtain ⟨y, hy, hyb⟩ := E.isObjValue_of_isArrowValue (regularFromVect Ψ) _ hval
  have hF : E.IsTuraevViroTheory Ψ F :=
    ⟨y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) hyb hb⟩
  refine ⟨a, b, f, Ψ, hf, hΨ, hE, ⟨F, hF⟩, fun T hT => ?_⟩
  have hFT := E.isEquivalentObj_of_isObjValue_evalPoint hF hT
  exact ⟨hFT, Zb, IsEquivalentObj.refl _ _, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_framedTheories hC) hZ hFT,
    _, _, _, regularFromVect Ψ, hf, isRegularModule_regularFromVect Ψ, hval⟩

end FurtherTheorems.GappedBoundary

end

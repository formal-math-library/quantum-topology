import Canon.HigherFusion.Condensation.Envelope
import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.Existence.Monad
import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.HigherFusion.Condensation.Proofs.Locality.MonadStep
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Points
import Canon.Lemmas.HigherFusion.Condensation.CompletenessModels

/-!
# Condensation completeness from two splitting steps

Let `C ⟶ B₁ ⟶ B₂` be fully faithful functors, such that every object of `B₁` is a condensate of
one of `C`, monads of `C` split in `B₁` and monads of `B₁` split in `B₂`, and such that functors
from a walking condensation into `B₂` are determined by their restrictions to the walking monad.
A monad of `B₁` then already splits in `B₁`: its splitting object in `B₂` is a condensate of an
object of `C`, and the monad of `C` this gives splits in `B₁` by the same condensation.

## Main results

* `HigherFusion.Condensation.isCondensationComplete_of_two_steps`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {C B₁ B₂ : NUpleSimplicialSpace.{u} (n + 1)}

/-- **Two splitting steps suffice.** -/
theorem isCondensationComplete_of_two_steps (g₀ : C ⟶ B₁) (g₁ : B₁ ⟶ B₂)
    (hC : IsCompleteNFoldSegal C) (hB₁ : IsCompleteNFoldSegal B₁)
    (hB₂ : IsCompleteNFoldSegal B₂) (hloc : IsLocallyCondensationComplete B₁)
    (hg₀ : IsFullyFaithful g₀) (hg₁ : IsFullyFaithful g₁) (hex : CondensatesExhaust g₀)
    (hsplit₀ : ∀ {R : NUpleSimplicialSpace.{u} (n + 1)}
      (i : condensationPresentation.{u} (n + 1) ⟶ R), IsFreeOn i →
      ∀ φ : (coherentNat (modelMonad i) C) _⦋0⦌,
        SplitsIn i ((coherentNat.postcomp _ g₀).app (op ⦋0⦌) φ))
    (hsplit₁ : ∀ {R : NUpleSimplicialSpace.{u} (n + 1)}
      (i : condensationPresentation.{u} (n + 1) ⟶ R), IsFreeOn i →
      ∀ φ : (coherentNat (modelMonad i) B₁) _⦋0⦌,
        SplitsIn i ((coherentNat.postcomp _ g₁).app (op ⦋0⦌) φ))
    (huniq : ∀ {R : NUpleSimplicialSpace.{u} (n + 1)}
      (i : condensationPresentation.{u} (n + 1) ⟶ R), IsFreeOn i →
      Function.Injective (SSet.mapπ₀ (coherentNat.precomp (modelMonadι i) B₂))) :
    IsCondensationComplete B₁ := by
  refine isCondensationComplete_succ_of_models hloc fun R i hi φ => ?_
  have k₂ : ∀ K, SSet.KanComplex (B₂.obj K) := fun K => hB₂.2.1 K.unop
  let m₀ : (modelMonad i).Obj :=
    ⟨objMap i (condensationPresentationX (n + 1)), fun v => by
      rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
      exact mem_componentsSubcomplex_zero.2 rfl⟩
  let x₁ : B₁.Obj := (coherentNat.evalAt (op (zeroIndex (n + 1))) m₀).app (op ⦋0⦌) φ
  obtain ⟨ψ, hψ⟩ := hsplit₁ i hi φ
  let W : B₂.Obj := (coherentNat.evalAt (op (zeroIndex (n + 1)))
    (objMap i (condensationPresentationY (n + 1)))).app (op ⦋0⦌) ψ
  -- values of restrictions and composites
  have hι : ∀ {A A' : NUpleSimplicialSpace.{u} (n + 1)} (β : A' ⟶ A)
      (ψ' : (coherentNat A B₂) _⦋0⦌) (p : A'.Obj),
      (coherentNat.evalAt (op (zeroIndex (n + 1))) p).app (op ⦋0⦌)
          ((coherentNat.precomp β B₂).app (op ⦋0⦌) ψ') =
        (coherentNat.evalAt (op (zeroIndex (n + 1))) (objMap β p)).app (op ⦋0⦌) ψ' :=
    fun β ψ' p => congrArg (fun t => t.app (op ⦋0⦌) ψ') (coherentNat.precomp_evalAt β _ p)
  have hX : SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1)))
      (objMap i (condensationPresentationX (n + 1)))).app (op ⦋0⦌) ψ) = SSet.π₀.mk (objMap g₁ x₁) :=
    ((congrArg SSet.π₀.mk (hι (modelMonadι i) ψ m₀)).symm.trans
      (π₀_mk_evalAt_congr m₀ hψ)).trans
      (congrArg SSet.π₀.mk (evalAt_postcomp g₁ m₀ φ))
  -- the splitting object is a condensate of an object of `C`
  obtain ⟨c, hc⟩ := hex x₁
  have hcW : Condenses B₂ (objMap g₁ (objMap g₀ c)) W := by
    refine condenses_trans hB₂.1 k₂ (condenses_map g₁ hc) ?_
    refine (exists_shapePoint_iff_condenses hB₂.1 k₂ _ _).1
      ⟨(coherentNat.precomp i B₂).app (op ⦋0⦌) ψ, ?_, ?_⟩
    · exact (congrArg SSet.π₀.mk (hι i ψ _)).trans hX
    · exact congrArg SSet.π₀.mk (hι i ψ _)
  obtain ⟨σ, hσX, hσY⟩ := (exists_shapePoint_iff_condenses hB₂.1 k₂ _ _).2 hcW
  obtain ⟨q, hq⟩ := (hi.2 B₂ hB₂).bijective_mapπ₀.2 (SSet.π₀.mk σ)
  obtain ⟨ψ', rfl⟩ := SSet.π₀.mk_surjective q
  rw [SSet.mapπ₀_mk] at hq
  have hψ' : ∀ p : (condensationPresentation.{u} (n + 1)).Obj,
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1))) (objMap i p)).app (op ⦋0⦌) ψ') =
        SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1))) p).app (op ⦋0⦌) σ) := fun p =>
    (congrArg SSet.π₀.mk (hι i ψ' p)).symm.trans (π₀_mk_evalAt_congr p hq)
  -- the monad of `C` that it gives
  let φ' := (coherentNat.precomp (modelMonadι i) B₂).app (op ⦋0⦌) ψ'
  have hφ' : ∀ m : (modelMonad i).Obj,
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1))) m).app (op ⦋0⦌) φ') =
        SSet.π₀.mk (objMap g₁ (objMap g₀ c)) := fun m =>
    (π₀_mk_evalAt_eq_of_π₀_mk_eq (π₀_mk_obj_eq hi m m₀) φ').trans
      (((congrArg SSet.π₀.mk (hι (modelMonadι i) ψ' m₀)).trans (hψ' _)).trans hσX)
  obtain ⟨φ₁, hφ₁⟩ := exists_lift_of_isFullyFaithful g₁ hB₁ hB₂ hg₁ φ' fun m =>
    ⟨objMap g₀ c, (hφ' m).symm⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_lift_of_isFullyFaithful g₀ hC hB₁ hg₀ φ₁ fun m => by
    refine ⟨c, π₀_mk_eq_of_isFullyFaithful g₁ hB₁ hB₂ hg₁ ?_⟩
    rw [← evalAt_postcomp]
    exact ((π₀_mk_evalAt_congr m hφ₁).trans (hφ' m)).symm
  obtain ⟨χ, hχ⟩ := hsplit₀ i hi φ₀
  have hres : ∀ χ' : (coherentNat R B₁) _⦋0⦌,
      (coherentNat.precomp (modelMonadι i) B₂).app (op ⦋0⦌)
          ((coherentNat.postcomp R g₁).app (op ⦋0⦌) χ') =
        (coherentNat.postcomp _ g₁).app (op ⦋0⦌)
          ((coherentNat.precomp (modelMonadι i) B₁).app (op ⦋0⦌) χ') := fun χ' =>
    congrArg (fun t => t.app (op ⦋0⦌) χ')
      (coherentNat.precomp_postcomp (modelMonadι i) g₁)
  have hG : SSet.π₀.mk ((coherentNat.postcomp R g₁).app (op ⦋0⦌) χ) = SSet.π₀.mk ψ' := by
    refine huniq i hi ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hres, ← SSet.mapπ₀_mk, hχ.trans hφ₀, SSet.mapπ₀_mk]
    exact hφ₁
  -- lift the splitting
  obtain ⟨ψ₁, hψ₁⟩ := exists_lift_of_isFullyFaithful g₁ hB₁ hB₂ hg₁ ψ fun r => by
    obtain ⟨p, hp⟩ := exists_objMap_of_isFreeOn hi r
    rcases eq_X_or_eq_Y_condensationShape n p with rfl | rfl
    · exact ⟨x₁, hX.symm.trans (π₀_mk_evalAt_eq_of_π₀_mk_eq hp ψ)⟩
    · refine ⟨(coherentNat.evalAt (op (zeroIndex (n + 1)))
        (objMap i (condensationPresentationY (n + 1)))).app (op ⦋0⦌) χ, ?_⟩
      rw [← evalAt_postcomp]
      exact (π₀_mk_evalAt_congr _ hG).trans
        (((hψ' _).trans hσY).trans (π₀_mk_evalAt_eq_of_π₀_mk_eq hp ψ))
  refine ⟨ψ₁, injective_mapπ₀_postcomp_of_isFullyFaithful g₁ hB₁ hB₂ hg₁ _ ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hres, ← SSet.mapπ₀_mk, hψ₁, SSet.mapπ₀_mk]
  exact hψ

end HigherFusion.Condensation

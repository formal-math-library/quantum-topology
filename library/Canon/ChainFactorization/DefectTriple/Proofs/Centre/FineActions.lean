/-
Final pointed actions on all arrows from final ones on the fine arrows.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.FinalSlices
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.FineSlices
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.MemberActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.LineExtensions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.StarColimits

/-!
# Final pointed actions and the fine arrows

In positive dimension the fine factorisations of an arrow are cofinal among all, so the lines of
actions on lines and stars are extended from the fine arrows.  Hence restriction of pointed
actions on the slices to the fine arrows is a trivial fibration: it keeps and detects final
members (compare Lurie, *Higher algebra*, Lemma 3.1.3.4 and Theorem 5.5.2.13).

## Main results

* `FieldTheoryResults.DefectTriple.SliceActions.isStronglyFinal_iff_fineUsing`.
* `FieldTheoryResults.DefectTriple.SliceActions.exists_isStronglyFinal_of_fineUsing`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple.SliceActions

open Squares (cells)

variable {d : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}} {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V}

/-- The identity arrow is fine and strongly initial among the arrows out of an object. -/
theorem exists_isStronglyInitial_fine [Quasicategory (Targets d)]
    (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) :
    ∃ z : (cells (𝟙 (Targets d)) σ) _⦋0⦌, IsStronglyInitial z ∧
      ArrowLabels.IsFine (singleCubesProj d) z ∧
        ArrowLabels.UsesOnly (singleCubesProj d) Set.univ z := by
  obtain ⟨a, rfl⟩ : ∃ a, σ = (SSet.const a : (Δ[0] : SSet.{1}) ⟶ Targets d) :=
    ⟨SSet.yonedaEquiv σ, (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm :)⟩
  let z : (cells (𝟙 (Targets d)) (SSet.const a : (Δ[0] : SSet.{1}) ⟶ Targets d)) _⦋0⦌ :=
    altSlice.coconeVertexOf (SSet.const a : (Δ[0] : SSet.{1}) ⊗ Δ[1] ⟶ Targets d) a
      (by rw [comp_const, Category.comp_id]) (by rw [comp_const])
  refine ⟨z, HomInitial.isStronglyInitial_identity a, ?_, ArrowLabels.usesOnly_univ z⟩
  have key : ∀ (o : NFin.{1} _⦋0⦌) (e : ComposableArrows FinPtd.{1} 1), e = NFin.σ 0 o →
      ∀ i j : Fin (e.obj 0).card, ComposableArrows.hom e i = ComposableArrows.hom e j →
        ComposableArrows.hom e i ≠ none → i = j := by
    rintro o _ rfl i j h -
    have e : ComposableArrows.hom (NFin.{1}.σ 0 o : ComposableArrows FinPtd.{1} 1) = 𝟙 _ :=
      (o : ComposableArrows FinPtd.{1} 0).map_id _
    rw [e] at h
    exact Option.some_injective _ h
  refine key ((singleCubesProj d).app _ a) _ ?_
  refine Eq.trans ?_ (σ_naturality_apply (singleCubesProj d) 0 a)
  refine congrArg ((singleCubesProj d).app _) ?_
  exact InfinityCat.const_app_one a _

/-- Pointed actions extend from the fine arrows. -/
theorem hasExtensions_fine (hd : 0 < d) (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B)
    (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) :
    HasExtensions q
      (nerve SmallFamily.{1} ◁ altSlice.forget (σ ≫ 𝟙 (Targets d)) ≫
        nerve SmallFamily.{1} ◁ (FactorizationHomology.singleCubes.{1} d).ι ≫
          smashProj smallEnvelope (cubeFamilies.proj.{1} d))
      (nerve SmallFamily.{1} ◁ (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ).ι)
      (IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
        (altSlice.forget (σ ≫ 𝟙 _) ≫ (FactorizationHomology.singleCubes.{1} d).ι)) Set.univ)
      (IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
        (fineMap σ Set.univ ≫ (FactorizationHomology.singleCubes.{1} d).ι)) Set.univ)
      (lift (SSet.const (nerveEquiv.symm smallModule.{1})) (𝟙 _))
      (lift (SSet.const (nerveEquiv.symm smallModule.{1})) (𝟙 _))
      (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ).ι
      (altSlice.forget (σ ≫ 𝟙 _) ≫ (FactorizationHomology.singleCubes.{1} d).ι ≫ B) := by
  have := hq
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := quasicategory_cubeFamilies.{1} d
  have : InnerFibration (cubeFamilies.proj.{1} d) := (isCoCartesianFibration_cubeFamilies d).1
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  have : Quasicategory (cells (𝟙 (Targets d)) σ) := altSlice.quasicategory _
  obtain ⟨z, hz, hPz⟩ := exists_isStronglyInitial_fine σ
  let π : cells (𝟙 (Targets d)) σ ⟶ Targets d := altSlice.forget (σ ≫ 𝟙 _)
  let P : (cells (𝟙 (Targets d)) σ) _⦋0⦌ → Prop := fun c =>
    ArrowLabels.IsFine (singleCubesProj d) c ∧
      ArrowLabels.UsesOnly (singleCubesProj d) Set.univ c
  have hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h) := by
    rw [show P = ArrowLabels.IsFine (singleCubesProj d) from funext fun c =>
      propext ⟨And.left, fun h => ⟨h, ArrowLabels.usesOnly_univ c⟩⟩]
    exact fun h => isCofinal_fineSlice hd h
  refine LineExtensions.hasExtensions_fullPart hB.1 (P := P) hz hPz (fun f hfq hf x h => ?_)
    hB.2 hj
  exact isExtendedAt_starAction _ _ ((FactorizationHomology.singleCubes.{1} d).ι ≫ B)
    (PartActions.comp_eq_lift_smashProj hB.1) (hj h) f hfq hf (starVertex x)

/-- **Restriction to the fine arrows is a trivial fibration.** -/
theorem trivialFibrations_pull_fine (hd : 0 < d) (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B)
    (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) :
    SSet.trivialFibrations
      (pull (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ).ι rfl :
        (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) ⟶
          (actionsOn q B (fineMap σ Set.univ) : SSet.{1})) :=
  trivialFibrations_classRestrict _ _ _ (hasExtensions_fine hd hq hB σ)

/-- **A pointed action is final exactly when it is on the fine arrows.** -/
theorem isStronglyFinal_iff_fineUsing (hd : 0 < d) (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B) (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌) :
    IsStronglyFinal z ↔ IsStronglyFinal
      ((pull (ArrowLabels.fineUsing (singleCubesProj d) σ Set.univ).ι rfl :
        (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) ⟶
          (actionsOn q B (fineMap σ Set.univ) : SSet.{1})).app _ z) :=
  ⟨fun h => h.app_of_trivialFibration (trivialFibrations_pull_fine hd hq hB σ),
    fun h => h.of_trivialFibration (trivialFibrations_pull_fine hd hq hB σ)⟩

/-- **Final pointed actions on the fine arrows give ones on all arrows.** -/
theorem exists_isStronglyFinal_of_fineUsing (hd : 0 < d)
    (hq : InfinityCat.IsSymmetricMonoidal q)
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) q B) (σ : (Δ[0] : SSet.{1}) ⟶ Targets d)
    (h : ∃ y : (actionsOn q B (fineMap σ Set.univ) : SSet.{1}) _⦋0⦌, IsStronglyFinal y) :
    ∃ z : (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}) _⦋0⦌, IsStronglyFinal z := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, rfl⟩ := PartActions.exists_vertex_of_trivialFibration
    (trivialFibrations_pull_fine hd hq hB σ) y
  exact ⟨z, (isStronglyFinal_iff_fineUsing hd hq hB σ z).2 hy⟩

end FieldTheoryResults.DefectTriple.SliceActions

end

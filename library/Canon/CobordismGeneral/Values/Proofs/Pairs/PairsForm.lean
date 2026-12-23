import Canon.CobordismGeneral.Values.Proofs.Pairs.Restriction
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBase

/-!
# The pairs form of one dimension

The maps out of `T` are pairs of a map out of `N` and a cap when every one puts the cap in the
chosen components and restriction is a weak equivalence onto these pairs.  For all framed bordisms,
those without critical points and a universal cap, this is the form of one dimension which is used
for the two hemispheres of the next.  It follows from evaluation, and it passes along maps which
are weak equivalences on theories, as forgetting labels is.

## Main definitions

* `CobordismGeneral.Values.IsPairsForm`

## Main results

* `CobordismGeneral.Values.isPairsForm_of_evaluation`
* `CobordismGeneral.Values.IsPairsForm.of_comparison`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {Z : Local.Diagram n} {O B N T : Local.Diagram n} {v : O ⟶ N} {i : O ⟶ B}
  {a : N ⟶ T} {c : B ⟶ T}

/-- **The pairs form.** All maps out of `T` put the cap in `U`, and are the pairs of a map out of
`N` and a cap in `U`. -/
def IsPairsForm (w : v ≫ a = i ≫ c) (U : Set (SSet.π₀ (mapSpace B Z))) : Prop :=
  ∃ h, Canon.IsWeakEquivalence
    (componentsLift (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U) (pairsMap w Z) h)

/-- Every map out of `T` of a pairs form puts its cap in the chosen components. -/
theorem IsPairsForm.cap_mem {w : v ≫ a = i ≫ c} {U : Set (SSet.π₀ (mapSpace B Z))}
    (hP : IsPairsForm w U) (y : (mapSpace T Z) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp c Z).app (op ⦋0⦌) y) ∈ U := by
  have h := hP.1 y
  rwa [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd] at h

/-- **The pairs form from evaluation**, by two out of three. -/
theorem isPairsForm_of_evaluation (w : v ≫ a = i ≫ c) {U : Set (SSet.π₀ (mapSpace B Z))}
    (hU : ∀ y : (mapSpace T Z) _⦋0⦌, SSet.π₀.mk ((mapSpace.precomp c Z).app (op ⦋0⦌) y) ∈ U)
    {W : Local.Diagram n} (p : W ⟶ N)
    (hbase : Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp v Z) (mapSpace.precomp i Z) U).ι ≫ pullback.fst _ _ ≫
        mapSpace.precomp p Z))
    (hT : Canon.IsWeakEquivalence (mapSpace.precomp (p ≫ a) Z)) :
    IsPairsForm w U :=
  ⟨_, isWeakEquivalence_pairsRestriction w U hU p hbase hT⟩

/-- **The pairs form along a comparison.** If `φN` and `φT` are weak equivalences on maps into `Z`
and commute with the inclusions, a pairs form passes from their sources to their targets. -/
theorem IsPairsForm.of_comparison (hZ : Canon.IsInjectivelyFibrant Z) [Mono i]
    {N' T' : Local.Diagram n} {v' : O ⟶ N'} {a' : N' ⟶ T'} {c' : B ⟶ T'} {w' : v' ≫ a' = i ≫ c'}
    {U : Set (SSet.π₀ (mapSpace B Z))} (hP : IsPairsForm w' U) {φN : N' ⟶ N} {φT : T' ⟶ T}
    (hN : Canon.IsWeakEquivalence (mapSpace.precomp φN Z))
    (hT : Canon.IsWeakEquivalence (mapSpace.precomp φT Z)) (ha : a' ≫ φT = φN ≫ a)
    (w : (v' ≫ φN) ≫ a = i ≫ c' ≫ φT) :
    IsPairsForm w U := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp (v' ≫ φN) Z) (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst (mapSpace.precomp v' Z) (mapSpace.precomp i Z)
  have : SSet.KanComplex (pullback (mapSpace.precomp (v' ≫ φN) Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp (v' ≫ φN) Z) (mapSpace.precomp i Z))
  have : SSet.KanComplex (pullback (mapSpace.precomp v' Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp v' Z) (mapSpace.precomp i Z))
  -- the comparison of the pairs
  let κ : pullback (mapSpace.precomp (v' ≫ φN) Z) (mapSpace.precomp i Z) ⟶
      pullback (mapSpace.precomp v' Z) (mapSpace.precomp i Z) :=
    pullback.map _ _ _ _ (mapSpace.precomp φN Z) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Canon.mapSpace.precomp_comp]) (by simp)
  have hκ : Canon.IsWeakEquivalence κ :=
    Slices.isWeakEquivalence_pullback_map_flip _ _ hN (.of_isIso _) (.of_isIso _)
  have he : pairsMap w Z ≫ κ = mapSpace.precomp φT Z ≫ pairsMap w' Z := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_fst, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, ha]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        pullback.lift_snd, Category.comp_id, ← Canon.mapSpace.precomp_comp]
  have hset : SSet.mapπ₀ κ ⁻¹' (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U) =
      SSet.mapπ₀ (pullback.snd (mapSpace.precomp (v' ≫ φN) Z) (mapSpace.precomp i Z)) ⁻¹' U := by
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← SSet.mapπ₀_comp_apply,
      pullback.lift_snd, Category.comp_id]
  obtain ⟨h', hwe⟩ := hP
  have hmem : ∀ z, SSet.π₀.mk ((mapSpace.precomp φT Z ≫ pairsMap w' Z).app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U := fun z ↦ by
    rw [NatTrans.comp_app_apply]
    exact h' _
  have hcomp : componentsLift _ (mapSpace.precomp φT Z ≫ pairsMap w' Z) hmem =
      mapSpace.precomp φT Z ≫ componentsLift _ (pairsMap w' Z) h' :=
    (cancel_mono (componentsSubcomplex _ _).ι).1 (by
      rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι])
  rw [IsPairsForm, ← hset]
  exact ⟨fun z ↦ (by
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, he]
      exact hmem z),
    Slices.isWeakEquivalence_componentsLift_preimage hκ _ he
      (hcomp ▸ hT.comp hwe) _⟩

end CobordismGeneral.Values

import Canon.CobordismGeneral.Values.Proofs.Classes.Parameters
import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.BoxRestriction

/-!
# The pairs form along changes of the cap

A pairs form does not change when the cap and its boundary are precomposed with maps which are
weak equivalences on maps into the target.  So it does not change along a path of caps whose
boundaries stay among the prescribed bordisms.

## Main results

* `CobordismGeneral.Values.isPairsForm_precomp_iff`
* `CobordismGeneral.Values.IsPairsForm.of_path`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open CobordismLow.Local (classesOver insertParam)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {Z : Local.Diagram n} {O B N T : Local.Diagram n} {v : O ⟶ N} {i : O ⟶ B}
  {a : N ⟶ T} {c : B ⟶ T}

/-- **The pairs form along weak equivalences of the shapes of the cap.** -/
theorem isPairsForm_precomp_iff (hZ : Canon.IsInjectivelyFibrant Z) [Mono i]
    {O' B' : Local.Diagram n} {i' : O' ⟶ B'} [Mono i'] {v' : O' ⟶ N} {c' : B' ⟶ T}
    {w : v ≫ a = i ≫ c} (w' : v' ≫ a = i' ≫ c') {ψO : O' ⟶ O} {ψB : B' ⟶ B}
    (hi : i' ≫ ψB = ψO ≫ i) (hv : ψO ≫ v = v') (hc : ψB ≫ c = c')
    (hO : Canon.IsWeakEquivalence (mapSpace.precomp ψO Z))
    (hB : Canon.IsWeakEquivalence (mapSpace.precomp ψB Z))
    (U : Set (SSet.π₀ (mapSpace B' Z))) :
    IsPairsForm w (SSet.mapπ₀ (mapSpace.precomp ψB Z) ⁻¹' U) ↔ IsPairsForm w' U := by
  subst hv hc
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have : Fibration (mapSpace.precomp i' Z) := Canon.mapSpace.fibration_precomp i' hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp v Z) (mapSpace.precomp i Z)
  have := Canon.fibration_pullback_fst (mapSpace.precomp (ψO ≫ v) Z) (mapSpace.precomp i' Z)
  have : SSet.KanComplex (pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp v Z) (mapSpace.precomp i Z))
  have : SSet.KanComplex (pullback (mapSpace.precomp (ψO ≫ v) Z) (mapSpace.precomp i' Z)) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp (ψO ≫ v) Z) (mapSpace.precomp i' Z))
  let κ : pullback (mapSpace.precomp v Z) (mapSpace.precomp i Z) ⟶
      pullback (mapSpace.precomp (ψO ≫ v) Z) (mapSpace.precomp i' Z) :=
    pullback.map _ _ _ _ (𝟙 _) (mapSpace.precomp ψB Z) (mapSpace.precomp ψO Z)
      (by rw [Category.id_comp, Canon.mapSpace.precomp_comp])
      (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hi])
  have hκ : Canon.IsWeakEquivalence κ :=
    Slices.isWeakEquivalence_pullback_map_flip _ _ (.of_isIso _) hB hO
  have he : pairsMap w Z ≫ κ = pairsMap w' Z := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        ← Canon.mapSpace.precomp_comp]
  have hset : SSet.mapπ₀ κ ⁻¹' (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U) =
      SSet.mapπ₀ (pullback.snd (mapSpace.precomp v Z) (mapSpace.precomp i Z)) ⁻¹'
        (SSet.mapπ₀ (mapSpace.precomp ψB Z) ⁻¹' U) := by
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
      ← SSet.mapπ₀_comp_apply, pullback.lift_snd, SSet.mapπ₀_comp_apply]
  unfold IsPairsForm
  rw [← hset]
  constructor
  · rintro ⟨h, hwe⟩
    have h' : ∀ z, SSet.π₀.mk ((pairsMap w' Z).app (op ⦋0⦌) z) ∈
        SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U := fun z ↦ by
      rw [← he, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk κ]
      exact h z
    let k := componentsLift
      (SSet.mapπ₀ (pullback.snd (mapSpace.precomp (ψO ≫ v) Z) (mapSpace.precomp i' Z)) ⁻¹' U)
      ((componentsSubcomplex _
        (SSet.mapπ₀ κ ⁻¹' (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U))).ι ≫ κ) fun z ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk κ]
        exact Canon.π₀_mk_mem_of_componentsSubcomplex (SSet.mapπ₀ κ ⁻¹' _) z
    have hk : Canon.IsWeakEquivalence k :=
      Canon.isWeakEquivalence_componentsLift hκ (fun _ ↦ Iff.rfl) rfl
    have e : componentsLift _ (pairsMap w Z) h ≫ k = componentsLift _ (pairsMap w' Z) h' :=
      (cancel_mono (componentsSubcomplex _ _).ι).1 (by
        rw [Category.assoc, Canon.componentsLift_ι, ← Category.assoc, Canon.componentsLift_ι,
          Canon.componentsLift_ι, he])
    exact ⟨h', e ▸ hwe.comp hk⟩
  · rintro ⟨h', hwe⟩
    exact ⟨fun z ↦ (by
        rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, he]
        exact h' z),
      Slices.isWeakEquivalence_componentsLift_preimage hκ _ he hwe _⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **The pairs form along a path of caps**: the cap moves along a path whose boundary stays in
`N`. -/
theorem IsPairsForm.of_path (hC : IsSymmetricMonoidalComplete C) [Mono i]
    (H : B ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{0}) ⟶ T)
    (G : O ⋙ MonoidalCategory.tensorRight (Δ[1] : SSet.{0}) ⟶ N)
    (hG : G ≫ a = Functor.whiskerRight i (MonoidalCategory.tensorRight Δ[1]) ≫ H)
    (s t : (Δ[1] : SSet.{0}) _⦋0⦌) {U : Set (SSet.π₀ (mapSpace B (Local.model C)))}
    {w : (insertParam O s ≫ G) ≫ a = i ≫ insertParam B s ≫ H}
    (hP : IsPairsForm w U) (w' : (insertParam O t ≫ G) ≫ a = i ≫ insertParam B t ≫ H) :
    IsPairsForm w' U := by
  have hZ := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete
    (Local.isSymmetricMonoidalComplete_curry_model hC)
  have : Mono (Functor.whiskerRight i (MonoidalCategory.tensorRight (Δ[1] : SSet.{0}))) :=
    Local.mono_whiskerRight _ _
  have hwe (X : Local.Diagram n) (r : (Δ[1] : SSet.{0}) _⦋0⦌) :
      Canon.IsWeakEquivalence (mapSpace.precomp (insertParam X r) (Local.model C)) :=
    Local.IsLocal.isWeakEquivalence_precomp_of_fibrant (Local.isLocal_insertParam_interval X r)
      hZ hT
  have hU : classesOver (insertParam B s) U = classesOver (insertParam B t) U := by
    have h := classesOver_insertParam_congr (𝟙 _) U (s := s) (t := t) (Subsingleton.elim _ _)
    rwa [Category.comp_id, Category.comp_id] at h
  have hH : IsPairsForm hG (classesOver (insertParam B s) U) :=
    (isPairsForm_precomp_iff hZ w (Local.insertParam_naturality i s) rfl rfl (hwe O s) (hwe B s)
      U).2 hP
  exact (isPairsForm_precomp_iff hZ w' (Local.insertParam_naturality i t) rfl rfl (hwe O t)
    (hwe B t) U).1 (hU ▸ hH)

end CobordismGeneral.Values

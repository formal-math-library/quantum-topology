import Canon.CobordismGeneral.Values.Proofs.Pairs.PairsForm

/-!
# The pairs form under a change of indices

When maps out of the images of diagrams under a functor are naturally equivalent to maps out of
the diagrams into another target, a pairs form into the second target gives one of the images into
the first.  An isomorphism of the bordisms which are the source keeps the form as well.

## Main results

* `CobordismGeneral.Values.IsPairsForm.map`
* `CobordismGeneral.Values.IsPairsForm.of_iso`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {n m : ℕ} {O B N T : Local.Diagram n} {v : O ⟶ N} {i : O ⟶ B} {a : N ⟶ T} {c : B ⟶ T}
  {Z' : Local.Diagram n}

/-- **The pairs form under a change of indices.** -/
theorem IsPairsForm.map {w : v ≫ a = i ≫ c} {U : Set (SSet.π₀ (mapSpace B Z'))}
    (hP : IsPairsForm w U) (hZ' : Canon.IsInjectivelyFibrant Z') [Mono i]
    (F : Local.Diagram n ⥤ Local.Diagram m) [Mono (F.map i)] {Z : Local.Diagram m}
    (hZ : Canon.IsInjectivelyFibrant Z) (Φ : ∀ X, mapSpace (F.obj X) Z ⟶ mapSpace X Z')
    (hwe : ∀ X, Canon.IsWeakEquivalence (Φ X))
    (hΦ : ∀ {X Y : Local.Diagram n} (f : X ⟶ Y),
      Φ Y ≫ mapSpace.precomp f Z' = mapSpace.precomp (F.map f) Z ≫ Φ X)
    (w' : F.map v ≫ F.map a = F.map i ≫ F.map c) :
    IsPairsForm w' (SSet.mapπ₀ (Φ B) ⁻¹' U) := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z') := Canon.mapSpace.kanComplex hZ'
  have (X : Local.Diagram m) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z') := Canon.mapSpace.fibration_precomp i hZ'
  have : Fibration (mapSpace.precomp (F.map i) Z) :=
    Canon.mapSpace.fibration_precomp (F.map i) hZ
  have := Canon.fibration_pullback_fst (mapSpace.precomp v Z') (mapSpace.precomp i Z')
  have := Canon.fibration_pullback_fst (mapSpace.precomp (F.map v) Z)
    (mapSpace.precomp (F.map i) Z)
  have : SSet.KanComplex (pullback (mapSpace.precomp v Z') (mapSpace.precomp i Z')) :=
    isFibrant_of_fibration (pullback.fst (mapSpace.precomp v Z') (mapSpace.precomp i Z'))
  have : SSet.KanComplex (pullback (mapSpace.precomp (F.map v) Z) (mapSpace.precomp (F.map i) Z)) :=
    isFibrant_of_fibration
      (pullback.fst (mapSpace.precomp (F.map v) Z) (mapSpace.precomp (F.map i) Z))
  let κ : pullback (mapSpace.precomp (F.map v) Z) (mapSpace.precomp (F.map i) Z) ⟶
      pullback (mapSpace.precomp v Z') (mapSpace.precomp i Z') :=
    pullback.map _ _ _ _ (Φ N) (Φ B) (Φ O) (hΦ v).symm (hΦ i).symm
  have hκ : Canon.IsWeakEquivalence κ :=
    Slices.isWeakEquivalence_pullback_map_flip _ _ (hwe N) (hwe B) (hwe O)
  have he : pairsMap w' Z ≫ κ = Φ T ≫ pairsMap w Z' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_fst, hΦ]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        pullback.lift_snd, hΦ]
  have hset : SSet.mapπ₀ κ ⁻¹' (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U) =
      SSet.mapπ₀ (pullback.snd (mapSpace.precomp (F.map v) Z) (mapSpace.precomp (F.map i) Z)) ⁻¹'
        (SSet.mapπ₀ (Φ B) ⁻¹' U) := by
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
      ← SSet.mapπ₀_comp_apply, pullback.lift_snd, SSet.mapπ₀_comp_apply]
  obtain ⟨h', hP⟩ := hP
  have hmem : ∀ z, SSet.π₀.mk ((Φ T ≫ pairsMap w Z').app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (pullback.snd _ _) ⁻¹' U := fun z ↦ by
    rw [NatTrans.comp_app_apply]
    exact h' _
  have hcomp : componentsLift _ (Φ T ≫ pairsMap w Z') hmem =
      Φ T ≫ componentsLift _ (pairsMap w Z') h' :=
    (cancel_mono (componentsSubcomplex _ _).ι).1 (by
      rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι])
  rw [IsPairsForm, ← hset]
  exact ⟨fun z ↦ (by
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, he]
      exact hmem z),
    Slices.isWeakEquivalence_componentsLift_preimage hκ _ he
      (hcomp ▸ (hwe T).comp hP) _⟩

/-- The pairs form along isomorphisms of the bordisms which are the source. -/
theorem IsPairsForm.of_iso {w : v ≫ a = i ≫ c} {U : Set (SSet.π₀ (mapSpace B Z'))}
    (hP : IsPairsForm w U) (hZ' : Canon.IsInjectivelyFibrant Z') [Mono i]
    {N' T' : Local.Diagram n} (eN : N ≅ N') (eT : T ≅ T') {a' : N' ⟶ T'}
    (ha : a ≫ eT.hom = eN.hom ≫ a') {v' : O ⟶ N'} (hv : v ≫ eN.hom = v') {c' : B ⟶ T'}
    (hc : c ≫ eT.hom = c') (w' : v' ≫ a' = i ≫ c') : IsPairsForm w' U := by
  subst hv hc
  have hwe {X Y : Local.Diagram n} (e : X ≅ Y) :
      Canon.IsWeakEquivalence (mapSpace.precomp e.hom Z') :=
    have : IsIso (mapSpace.precomp e.hom Z') := ⟨mapSpace.precomp e.inv Z',
      by rw [← Canon.mapSpace.precomp_comp, e.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, e.hom_inv_id, Canon.mapSpace.precomp_id]⟩
    .of_isIso _
  exact hP.of_comparison hZ' (hwe eN) (hwe eT) ha w'

end CobordismGeneral.Values

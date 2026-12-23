/-
Markings which agree outside a block of two or three holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TreeSteps

/-!
# Markings inside a block of holes

Standard markings which agree with the marking of a bracketing outside the circle around two or three
neighbouring holes come from it by words in the half twists and twists of these holes, and from a
rotation there, up to isotopy inside.

## Main results

* `AdditionalLemmas.Lego.exists_joins_pair`, `AdditionalLemmas.Lego.IsFlip.exists_joins_block`
* `AdditionalLemmas.Lego.IsFlip.joins_relator`: words with trivial framed braid.
-/

open scoped Manifold ContDiff Topology
open Metric Set BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings
  BordismPresentation.FlagWalks Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k s g n : ℕ} {Ψ : ℂ → S} {t t' : Bracketing Unit} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}

/-- Markings of one class in the model are markings of one class, joined by the label `1`. -/
theorem Joins.of_cls_eq {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {U : Set S}
    {M : Marking X} (hθ : IsFlat θ) (hU : Marking.IsMovePiece U) (hπ : IsInnerModel Z M U π)
    (hM : M.IsStandard) {R R' : StandardMarking Z} (h : cls R = cls R') :
    cls (pushStd hπ hM R) = cls (pushStd hπ hM R') ∧
      Joins θ U (pushStd hπ hM R) (pushStd hπ hM R') 1 := by
  have e : cls (pushStd hπ hM R) = cls (pushStd hπ hM R') := congrArg (pushClass hπ hM) h
  have h1 := Joins.of_near hθ hU hπ hM (.inl h)
  rw [e, hθ.self] at h1
  exact ⟨e, h1⟩

/-- **Two holes.** -/
theorem exists_joins_pair {i : ℕ} (hθ : IsFlat θ) (hS : IsOfType S g n 0) (hΨ : IsParam X k Ψ)
    (hk : 2 ≤ k) (ht : size t = k) (hi : (i, 1, 1) ∈ pieces 0 t) (hik : i + 2 ≤ k)
    {N : StandardMarking X}
    (hN : Marking.AgreeOutside (Ψ '' nodeRegion k (i, 1, 1)) (treeStd hΨ hk ht).1 N.1) :
    ∃ w, cls (wordStd hΨ hk (blockWord hik w) ht) = cls N ∧
      Joins θ (Ψ '' nodeRegion k (i, 1, 1)) (wordStd hΨ hk (blockWord hik w) ht) N 1 := by
  obtain ⟨Y, _, _, _, _, Z, π, Φ, hπ, hΦ, hP, h⟩ := exists_pairModel hS hΨ hk ht hi hik
  obtain ⟨R', hR', e⟩ := hπ.exists_push_eq hN N.2
  obtain ⟨w, u, hu, hw⟩ := exists_wordMarking hΦ le_rfl hR'
  obtain rfl := eq_of_size_eq_two hu
  obtain ⟨R, h1, h2⟩ := h w
  have key := Joins.of_cls_eq hθ hP hπ (treeStd hΨ hk ht).2 (R := R) (R' := ⟨R', hR'⟩)
    (h2.trans (Subtype.ext (hw _ (isTreeMarking_treeStd _ le_rfl _))))
  rw [h1, show pushStd hπ (treeStd hΨ hk ht).2 ⟨R', hR'⟩ = N from Subtype.ext e] at key
  exact ⟨w, key⟩

omit [TopologicalSpace S] [T2Space S] in
/-- Words of a block keep its region. -/
theorem image_comp_blockRegion {m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hs : s + m ≤ k)
    (w : FreeGroup (Fin (m - 1) ⊕ Fin m)) :
    (Ψ ∘ wordHomeo k (blockWord hs w)) '' blockRegion k s m = Ψ '' blockRegion k s m := by
  rw [image_comp, image_blockRegion (isModelHomeo_wordHomeo hk _)
    fun z hz => wordHomeo_blockWord_of_notMem hm hs w hz]

omit [FiniteDimensional ℝ E] in
/-- Words of a block change a marking only there. -/
theorem IsFlip.agreeOutside_word (h : IsFlip k t t' s 1 1 1) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (hs : s + 3 ≤ k) (w : FreeGroup (Fin (3 - 1) ⊕ Fin 3)) :
    Marking.AgreeOutside (Ψ '' fourRegion k s 1 1 1) (treeStd hΨ hk h.size_eq).1
        (wordStd hΨ hk (blockWord hs w) h.size_eq).1 ∧
      Marking.AgreeOutside (Ψ '' fourRegion k s 1 1 1) (treeStd hΨ hk h.size_eq).1
        (wordStd hΨ hk (blockWord hs w) h.size_eq').1 := by
  have hw := hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (blockWord hs w))
  have h1 := h.agreeOutside_block hΨ hk (isModelHomeo_wordHomeo hk (blockWord hs w))
    (fun z hz => wordHomeo_blockWord_of_notMem (by norm_num) hs w hz)
    (isTreeMarking_treeStd hΨ hk h.size_eq) (isTreeMarking_treeStd hw hk h.size_eq)
  refine ⟨h1, agreeOutside_trans h1 ?_⟩
  rw [fourRegion_eq_blockRegion hs, ← image_comp_blockRegion hk (by norm_num) hs w,
    ← fourRegion_eq_blockRegion hs]
  exact h.agreeOutside_treeStd hw hk

/-- **The model of three neighbouring holes** which form a node. -/
theorem IsFlip.exists_blockModel (h : IsFlip k t t' s 1 1 1) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (hs : s + 3 ≤ k) :
    ∃ (π : FusionWitness.Sphere4 → S) (Φ : ℂ → FusionWitness.Sphere4)
      (hπ : IsInnerModel FusionWitness.eSurface (treeStd hΨ hk h.size_eq).1
        (Ψ '' fourRegion k s 1 1 1) π) (hΦ : IsParam FusionWitness.eSurface 3 Φ),
      ∀ w, ∃ (R R' : StandardMarking FusionWitness.eSurface) (u u' : Bracketing Unit)
        (hu : size u = 3) (hu' : size u' = 3), u ≠ u' ∧
          pushStd hπ (treeStd hΨ hk h.size_eq).2 R = wordStd hΨ hk (blockWord hs w) h.size_eq ∧
          pushStd hπ (treeStd hΨ hk h.size_eq).2 R' = wordStd hΨ hk (blockWord hs w) h.size_eq' ∧
          cls R = cls (wordStd hΦ (by norm_num) w hu) ∧
          cls R' = cls (wordStd hΦ (by norm_num) w hu') := by
  have hM := isTreeMarking_treeStd hΨ hk h.size_eq
  obtain ⟨-, π, -, -, hπ, -⟩ := h.exists_model hΨ hk hM
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_blockParam hΨ h.size_eq h.upper rfl hM hs
    (by rwa [← fourRegion_eq_blockRegion hs]) isOfType_sphere4
  refine ⟨π, Φ, hπ, hΦ, fun w => ?_⟩
  obtain ⟨h1, h2⟩ := h.agreeOutside_word hΨ hk hs w
  obtain ⟨R, u, hu, hR, hRu⟩ := exists_lift_word hΨ hk (by norm_num) hs hΦ hΦe hπ h.size_eq w h1
  obtain ⟨R', u', hu', hR', hRu'⟩ :=
    exists_lift_word hΨ hk (by norm_num) hs hΦ hΦe hπ h.size_eq' w h2
  refine ⟨R, R', u, u', hu, hu', ?_, hR, hR', hRu, hRu'⟩
  rintro rfl
  have e := congrArg (pushClass hπ (treeStd hΨ hk h.size_eq).2) (hRu.trans hRu'.symm)
  refine h.ne (bracketing_eq (hΨ.comp_modelHomeo (isModelHomeo_wordHomeo hk (blockWord hs w))) hk
    h.size_eq h.size_eq' ?_)
  exact (congrArg cls hR).symm.trans (e.trans (congrArg cls hR'))

/-- **Three holes.** -/
theorem IsFlip.exists_joins_block (hθ : IsFlat θ) (h : IsFlip k t t' s 1 1 1) (hΨ : IsParam X k Ψ)
    (hk : 2 ≤ k) (hs : s + 3 ≤ k) {N : StandardMarking X}
    (hN : Marking.AgreeOutside (Ψ '' fourRegion k s 1 1 1) (treeStd hΨ hk h.size_eq).1 N.1) :
    ∃ w, (cls (wordStd hΨ hk (blockWord hs w) h.size_eq) = cls N ∧
        Joins θ (Ψ '' fourRegion k s 1 1 1) (wordStd hΨ hk (blockWord hs w) h.size_eq) N 1) ∨
      cls (wordStd hΨ hk (blockWord hs w) h.size_eq') = cls N ∧
        Joins θ (Ψ '' fourRegion k s 1 1 1) (wordStd hΨ hk (blockWord hs w) h.size_eq') N 1 := by
  obtain ⟨π, Φ, hπ, hΦ, hl⟩ := h.exists_blockModel hΨ hk hs
  obtain ⟨P, hP, e⟩ := hπ.exists_push_eq hN N.2
  obtain ⟨w, v, hv, hw⟩ := exists_wordMarking hΦ (by norm_num) hP
  obtain ⟨R, R', u, u', hu, hu', hne, hR, hR', hRu, hRu'⟩ := hl w
  have e : pushStd hπ (treeStd hΨ hk h.size_eq).2 ⟨P, hP⟩ = N := Subtype.ext e
  have hw : cls (wordStd hΦ (by norm_num) w hv) = cls ⟨P, hP⟩ :=
    Subtype.ext (hw _ (isTreeMarking_treeStd _ (by norm_num) _))
  refine ⟨w, ?_⟩
  rcases eq_or_eq_of_ne hu hu' hne hv with rfl | rfl
  · exact .inl (hR ▸ e ▸ Joins.of_cls_eq hθ (h.isMovePiece hΨ hk) hπ _ (hRu.trans hw))
  · exact .inr (hR' ▸ e ▸ Joins.of_cls_eq hθ (h.isMovePiece hΨ hk) hπ _ (hRu'.trans hw))

/-- **Words with trivial framed braid.** -/
theorem IsFlip.joins_relator (hθ : IsFlat θ) (h : IsFlip k t t' s 1 1 1) (hΨ : IsParam X k Ψ)
    (hk : 2 ≤ k) (hs : s + 3 ≤ k) {w : FreeGroup (Fin (3 - 1) ⊕ Fin 3)} (hw : framedBraid 3 w = 1) :
    Joins θ (Ψ '' fourRegion k s 1 1 1) (treeStd hΨ hk h.size_eq)
      (wordStd hΨ hk (blockWord hs w) h.size_eq) 1 := by
  obtain ⟨π, Φ, hπ, hΦ, hl⟩ := h.exists_blockModel hΨ hk hs
  obtain ⟨R, R', u, u', hu, hu', hne, hR, hR', hRu, hRu'⟩ := hl 1
  obtain ⟨P, -, v, -, hv, -, -, hP, -, hPv, -⟩ := hl w
  have hk3 : 2 ≤ 3 := by norm_num
  have e (hr : size v = 3) : cls (wordStd hΦ hk3 1 hr) = cls (wordStd hΦ hk3 w hr) :=
    (cls_wordStd_eq_iff hΦ hk3 hr hr).2 ⟨(map_one _).trans hw.symm, rfl⟩
  rw [map_one] at hR hR'
  rcases eq_or_eq_of_ne hu hu' hne hv with rfl | rfl
  · have := Joins.of_cls_eq hθ (h.isMovePiece hΨ hk) hπ (treeStd hΨ hk h.size_eq).2
      (hRu.trans ((e hu).trans hPv.symm))
    rw [hR, hP] at this
    exact this.2
  · have := congrArg (pushClass hπ (treeStd hΨ hk h.size_eq).2)
      (hRu'.trans ((e hu').trans hPv.symm))
    have := (congrArg cls hR').symm.trans (this.trans (congrArg cls hP))
    exact absurd ((cls_wordStd_eq_iff hΨ hk _ _).1 this).2 h.ne.symm

end AdditionalLemmas.Lego

import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.FirstPiece
import Canon.Lemmas.CobordismLow.Sum

/-!
# The factors of a horizontal composite of closings

The rest of a closing of `M₁` followed by `M₂`, after the piece that closes `M₁` is taken away, is
the closing of `M₂` after an empty line. So if the parts of the closings of `M₁` reach down to the
bottom, the composite determines both factors.

## Main definitions

* `CobordismLow.FramedBordism.emptyLine`: the line of a given length without points.

## Main results

* `CobordismLow.FramedTwoBordism.exists_pieces`
* `CobordismLow.FramedTwoCell.eq_and_eq_of_closing_eq`
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- The line of length `L` without points. -/
def FramedBordism.emptyLine (L : ℝ) (hL : 0 ≤ L) :
    FramedBordism FramedPoints.empty FramedPoints.empty where
  length := L
  toSurface := FramedPoints.empty.sheet
  length_nonneg := hL
  isHeightInvariant a := FramedPoints.empty.translate_sheet a 0
  isCompact_slab := by
    convert isCompact_empty
    exact Set.eq_empty_of_forall_notMem fun q hq ↦ Finset.notMem_empty _ hq.1
  exists_collar := ⟨1, one_pos, .refl _ _, .refl _ _⟩

namespace FramedTwoBordism

/-- The surface without points between bordisms without points. -/
def nothing (N N' : FramedBordism FramedPoints.empty FramedPoints.empty)
    (hN : N.toSurface = FramedPoints.empty.sheet)
    (hN' : N'.toSurface = FramedPoints.empty.sheet) : FramedTwoBordism N N' where
  toSurface := FramedPoints.empty.sheet
  isCompact_inter K _ := by
    convert isCompact_empty
    exact Set.eq_empty_of_forall_notMem fun q hq ↦ Finset.notMem_empty _ hq.1
  exists_bottom := ⟨0, hN ▸ .refl _ _⟩
  exists_top := ⟨0, hN' ▸ .refl _ _⟩
  exists_left := ⟨1, one_pos, .refl _ _⟩
  exists_right := ⟨0, .refl _ _⟩

/-- The surface without points is invertible. -/
theorem mk_nothing_vcomp (N N' : FramedBordism FramedPoints.empty FramedPoints.empty)
    (hN : N.toSurface = FramedPoints.empty.sheet) (hN' : N'.toSurface = FramedPoints.empty.sheet) :
    (FramedTwoCell.mk (nothing N N' hN hN')).vcomp (.mk (nothing N' N hN' hN)) =
      (𝟙 N : N ⟶ N) := by
  refine (FramedTwoCell.vcomp_mk (U := nothing N N hN hN)
      ⟨0, 0, 1, zero_lt_one, ?_, ?_, ?_, ?_⟩).trans
    (FramedTwoCell.mk_eq_mk_iff.2 (isEquivalent_of_toSurface_eq ?_))
  · exact hN'.symm ▸ .refl _ _
  · rw [translate_zero]; exact hN'.symm ▸ .refl _ _
  · exact .refl _ _
  · rw [translate_zero]; exact .refl _ _
  · exact hN.symm

variable {M₁ M₂ P : FramedBordism FramedPoints.empty FramedPoints.empty}

/-- A closing of `M₁` then `M₂` has a representative that is, away from the closing of `M₁`, the
closing of `M₂` after an empty line. -/
theorem exists_pieces (S₁ : FramedTwoBordism M₁ (.id FramedPoints.empty))
    (S₂ : FramedTwoBordism ((FramedBordism.id FramedPoints.empty).comp M₂) P) :
    ∃ (W : FramedTwoBordism (M₁.comp M₂) ((FramedBordism.id FramedPoints.empty).comp M₂))
      (T : FramedTwoBordism (M₁.comp M₂) P)
      (W₂ : FramedTwoBordism
        ((FramedBordism.emptyLine M₁.length M₁.length_nonneg).comp M₂)
        ((FramedBordism.id FramedPoints.empty).comp M₂))
      (V : FramedTwoBordism ((FramedBordism.emptyLine M₁.length M₁.length_nonneg).comp M₂) P),
      IsWhiskerRight S₁ M₂ W ∧ IsVertComp W S₂ T ∧
      IsWhiskerRight (nothing (.emptyLine M₁.length M₁.length_nonneg) (.id FramedPoints.empty)
        rfl rfl) M₂ W₂ ∧
      IsVertComp W₂ S₂ V ∧ AgreeOn S₁.toSurface.carrierᶜ V.toSurface T.toSurface ∧
      V.toSurface.carrier ⊆ S₁.toSurface.carrierᶜ := by
  set E := FramedBordism.emptyLine M₁.length M₁.length_nonneg
  set R := nothing E (.id FramedPoints.empty) rfl rfl
  obtain ⟨μ, η₁, hη₁, hμ, hμ0, hμR, htan⟩ := M₂.exists_switch
  obtain ⟨δ, hδ, hM₂, -⟩ := M₂.exists_collar
  obtain ⟨c, η, hη, hη0, hc, hS, hR⟩ :=
    exists_common_profile S₁ R rfl rfl (lt_min hη₁ hδ)
  have hμ0' : ∀ r < η, μ r = 0 := fun r hr ↦ hμ0 r (hr.trans_le (hη0.trans (min_le_left _ _)))
  have hN : AgreeOn (beforeTime η) M₂.toSurface FramedPoints.empty.sheet :=
    hM₂.mono fun q (hq : q.2.1 < η) ↦ hq.trans_le (hη0.trans (min_le_right _ _))
  obtain ⟨W, hWl, hWr⟩ :=
    S₁.exists_isWhiskerRight_of_profile M₂ hη hc hμ hμ0' ⟨_, hμR⟩ htan hS hN
  obtain ⟨W₂, hW₂l, hW₂r⟩ :=
    R.exists_isWhiskerRight_of_profile M₂ hη hc hμ hμ0' ⟨_, hμR⟩ htan hR hN
  obtain ⟨b, hb⟩ := W.exists_top
  obtain ⟨b₂, hb₂⟩ := W₂.exists_top
  obtain ⟨a, ha⟩ := S₂.exists_bottom
  set k := max b b₂
  have hWk : AgreeOn (aboveHeight k) W.toSurface _ :=
    hb.mono fun q (hq : k < q.1) ↦ (le_max_left b b₂).trans_lt hq
  have hW₂k : AgreeOn (aboveHeight k) W₂.toSurface _ :=
    hb₂.mono fun q (hq : k < q.1) ↦ (le_max_right b b₂).trans_lt hq
  have hT := agreeOn_translate_below ha (k + 1 - a)
  rw [add_sub_cancel] at hT
  obtain ⟨T, hTW, hTS⟩ := exists_glue_heights W S₂ (lt_add_one k) hWk hT
  obtain ⟨V, hVW, hVS⟩ := exists_glue_heights W₂ S₂ (lt_add_one k) hW₂k hT
  have hlow : ∀ q ∈ S₁.toSurface.carrier, q.2.1 < c q.1 + η := fun q hq ↦ by
    have : ¬c q.1 - η < q.2.1 := fun h ↦ Finset.notMem_empty _ ((hS q h).1.1 hq)
    linarith
  refine ⟨W, T, W₂, V, ⟨c, μ, η, hη, hc, hμ, hμ0', hS, hWl, hWr⟩,
    ⟨_, k, k + 1, lt_add_one k, hWk, hT, hTW, hTS⟩,
    ⟨c, μ, η, hη, hc, hμ, hμ0', hR, hW₂l, hW₂r⟩,
    ⟨_, k, k + 1, lt_add_one k, hW₂k, hT, hVW, hVS⟩, fun q hq ↦ ?_, fun q hqV hqS ↦ ?_⟩
  · rcases lt_or_ge q.1 (k + 1) with hk | hk
    · suffices h : (q ∈ W₂.toSurface.carrier ↔ q ∈ W.toSurface.carrier) ∧
          W₂.toSurface.frame q = W.toSurface.frame q from
        ⟨(hVW q hk).1.trans (h.1.trans (hTW q hk).1.symm),
          (hVW q hk).2.trans (h.2.trans (hTW q hk).2.symm)⟩
      rcases lt_or_ge q.2.1 (c q.1 + η) with ht | ht
      · have hempty : q ∉ R.toSurface.carrier := Finset.notMem_empty _
        rw [(hW₂l q ht).2, (hWl q ht).2, R.toSurface.frame_eq_zero q hempty,
          S₁.toSurface.frame_eq_zero q hq, (hW₂l q ht).1, (hWl q ht).1]
        exact ⟨iff_of_false hempty hq, rfl⟩
      · have hright : c q.1 - η < q.2.1 := by linarith
        exact ⟨(hW₂r q hright).1.trans (hWr q hright).1.symm,
          (hW₂r q hright).2.trans (hWr q hright).2.symm⟩
    · have hk' : k < q.1 := by linarith
      exact ⟨(hVS q hk').1.trans (hTS q hk').1.symm, (hVS q hk').2.trans (hTS q hk').2.symm⟩
  · have ht := hlow q hqS
    have hnot : q ∉ W₂.toSurface.carrier := fun h ↦ Finset.notMem_empty _ ((hW₂l q ht).1.1 h)
    rcases lt_or_ge q.1 (k + 1) with hk | hk
    · exact hnot ((hVW q hk).1.1 hqV)
    · have hk' : k < q.1 := by linarith
      exact hnot ((hW₂k q hk').1.2 ((hWk q hk').1.1 ((hWl q ht).1.2 hqS)))

end FramedTwoBordism

namespace FramedTwoCell

variable {M₁ M₂ P : FramedBordism FramedPoints.empty FramedPoints.empty}

/-- A closing of `M₁` followed by one of `M₂` determines both, if the parts of the closings of
`M₁` reach down to the bottom. -/
theorem eq_and_eq_of_closing_eq {S₁ S₁' : FramedTwoBordism M₁ (.id FramedPoints.empty)}
    {θ θ' : FramedTwoCell ((FramedBordism.id FramedPoints.empty).comp M₂) P}
    (hS : S₁.toSurface.ReachesBelow) (hS' : S₁'.toSurface.ReachesBelow)
    (h : (whiskerRight (mk S₁) M₂).vcomp θ = (whiskerRight (mk S₁') M₂).vcomp θ') :
    mk S₁ = mk S₁' ∧ θ = θ' := by
  obtain ⟨S₂, rfl⟩ := exists_rep θ
  obtain ⟨S₂', rfl⟩ := exists_rep θ'
  obtain ⟨W, T, W₂, V, hW, hT, hW₂, hV, hag, hsub⟩ := FramedTwoBordism.exists_pieces S₁ S₂
  obtain ⟨W', T', W₂', V', hW', hT', hW₂', hV', hag', hsub'⟩ :=
    FramedTwoBordism.exists_pieces S₁' S₂'
  rw [whiskerRight_mk hW, whiskerRight_mk hW', vcomp_mk hT, vcomp_mk hT', mk_eq_mk_iff] at h
  obtain ⟨K, hK, f, g, hfg⟩ := h
  have hiff := fun p hp ↦ FramedTwoBordism.mem_firstPiece_iff hW hT hW' hT' hS hS' hK hfg
    (p := p) hp
  constructor
  · obtain ⟨O, hO, -, hres, -⟩ := FramedTwoBordism.exists_firstPiece hW hT
    obtain ⟨O', hO', -, hres', -⟩ := FramedTwoBordism.exists_firstPiece hW' hT'
    refine mk_eq_mk_iff.2 ⟨K, hK, f, g, hres ▸ hres' ▸ hfg.restrict hO hO' fun p hp ↦ ?_⟩
    have := hiff p hp
    rw [← hres, ← hres', mem_restrict, mem_restrict] at this
    exact ⟨fun h ↦ (this.1 ⟨hfg.mapsTo hp, h⟩).2, fun h ↦ (this.2 ⟨hp, h⟩).2⟩
  · have hopen := (isClosed_of_isCompact_inter S₁.isCompact_inter).isOpen_compl
    have hopen' := (isClosed_of_isCompact_inter S₁'.isCompact_inter).isOpen_compl
    have hVV : V.IsEquivalent V' := by
      refine ⟨K, hK, f, g, ?_⟩
      rw [← restrict_eq_of_agreeOn hopen hag hsub, ← restrict_eq_of_agreeOn hopen' hag' hsub']
      exact hfg.restrict hopen hopen' fun p hp ↦ not_congr (hiff p hp)
    have hcell := mk_eq_mk_iff.2 hVV
    rw [← vcomp_mk hV, ← vcomp_mk hV', ← whiskerRight_mk hW₂, ← whiskerRight_mk hW₂'] at hcell
    have hinv := fun x : FramedTwoCell ((FramedBordism.id FramedPoints.empty).comp M₂) P ↦
      congrArg (fun e ↦ (FramedTwoCell.whiskerRight e M₂).vcomp x)
        (FramedTwoBordism.mk_nothing_vcomp (.id FramedPoints.empty)
          (.emptyLine M₁.length M₁.length_nonneg) rfl rfl)
    simp only [vcomp_whiskerRight, id_whiskerRight] at hinv
    set A : (FramedBordism.id FramedPoints.empty).comp M₂ ⟶
        (FramedBordism.emptyLine M₁.length M₁.length_nonneg).comp M₂ :=
      whiskerRight (mk (FramedTwoBordism.nothing (.id FramedPoints.empty)
        (.emptyLine M₁.length M₁.length_nonneg) rfl rfl)) M₂
    set B : (FramedBordism.emptyLine M₁.length M₁.length_nonneg).comp M₂ ⟶
        (FramedBordism.id FramedPoints.empty).comp M₂ :=
      whiskerRight (mk (FramedTwoBordism.nothing (.emptyLine M₁.length M₁.length_nonneg)
        (.id FramedPoints.empty) rfl rfl)) M₂
    have key : ∀ x : (FramedBordism.id FramedPoints.empty).comp M₂ ⟶ P, x = A ≫ B ≫ x :=
      fun x ↦ (Category.id_comp x).symm.trans ((hinv x).symm.trans (Category.assoc A B x))
    exact (key _).trans ((congrArg _ hcell).trans (key _).symm)

end FramedTwoCell

end CobordismLow

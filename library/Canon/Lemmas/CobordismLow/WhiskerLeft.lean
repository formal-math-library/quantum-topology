import Canon.Lemmas.CobordismLow.Shear
import Canon.Lemmas.CobordismLow.TimeTransport
import Canon.Lemmas.CobordismLow.VerticalComp

/-!
# Whiskering on the left

A 2-bordism whiskered on the left by a 1-bordism exists and is unique. Whiskering respects
equivalence and vertical composition, takes cylinders to cylinders, and is unital and associative
for composition of 1-bordisms.

## Main results

* `CobordismLow.FramedTwoBordism.exists_isWhiskerLeft`,
  `CobordismLow.FramedTwoBordism.IsWhiskerLeft.isEquivalent`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedTwoBordism

open FramedSurface

variable {W X Y Z : FramedPoints} {M : FramedBordism X Y} {N N' N'' : FramedBordism Y Z}

/-- Left whiskerings exist. -/
theorem exists_isWhiskerLeft (M : FramedBordism X Y) (S : FramedTwoBordism N N') :
    ∃ U, IsWhiskerLeft M S U := by
  obtain ⟨δ₁, hδ₁, -, hM⟩ := M.exists_collar
  obtain ⟨δ₂, hδ₂, hS⟩ := S.exists_left
  set η := min δ₁ δ₂
  have hη : 0 < η := lt_min hδ₁ hδ₂
  set L := M.length
  set A := M.toSurface
  set B := S.toSurface.translate 0 L
  have hB : AgreeOn (beforeTime (L + η)) B Y.sheet :=
    Y.translate_sheet 0 L ▸ (hS.translate 0 L).mono fun q (hq : q.2.1 < L + η) ↦
      show q.2.1 - L < δ₂ by linarith [min_le_right δ₁ δ₂]
  have hA : AgreeOn (afterTime (L - η)) A Y.sheet := hM.mono fun q (hq : L - η < q.2.1) ↦
    show L - δ₁ < q.2.1 by linarith [min_le_left δ₁ δ₂]
  have hAB : AgreeOn (beforeTime (L + η) ∩ afterTime (L - η)) A B :=
    (hA.mono inter_subset_right).trans (hB.mono inter_subset_left).symm
  set U := glue A B (isOpen_beforeTime _) (isOpen_afterTime _) hAB
  have hUA : AgreeOn (beforeTime (L + η)) U A := agreeOn_glue_left _ _ hAB
  have hUB : AgreeOn (afterTime (L - η)) U B := agreeOn_glue_right _ _ hAB
  -- far below and far above the glued surface is a composite
  have hend : ∀ {P : FramedBordism Y Z} {O : Set SurfaceSpace},
      AgreeOn {q | (q.1, (q.2.1 - L, q.2.2)) ∈ O} B (P.toSurface.translate 0 L) →
      AgreeOn {q | (q.1, (q.2.1 - L, q.2.2)) ∈ O} U (M.comp P).toSurface := by
    intro P O hP q hq
    obtain ⟨δ, hδ, hl, hr⟩ := M.exists_agreeOn_comp P
    rcases lt_or_ge q.2.1 (L + min η δ) with h | h
    · exact ((hUA.mono inter_subset_left).trans (hl.mono inter_subset_right).symm) q
        ⟨show q.2.1 < L + η by linarith [min_le_left η δ],
          show q.2.1 < L + δ by linarith [min_le_right η δ]⟩
    · have hm := lt_min hη hδ
      exact (((hUB.mono (inter_subset_left.trans inter_subset_left)).trans
        (hP.mono (inter_subset_left.trans inter_subset_right))).trans
          (hr.mono inter_subset_right).symm) q
        ⟨⟨show L - η < q.2.1 by linarith, hq⟩, show L - δ < q.2.1 by linarith⟩
  refine ⟨⟨U, fun K hK ↦ ?_, ?_, ?_, ?_, ?_⟩, η, hη, hUA, hUB⟩
  · have he : U.carrier ∩ heightTime ⁻¹' K = (A.carrier ∩ heightTime ⁻¹' K ∩ {q | q.2.1 ≤ L}) ∪
        ((fun q : SurfaceSpace ↦ (q.1, (q.2.1 + L, q.2.2))) '' (S.toSurface.carrier ∩
          heightTime ⁻¹' ((fun x : ℝ × ℝ ↦ (x.1, x.2 - L)) '' K))) ∩ {q | L ≤ q.2.1} := by
      ext q
      constructor
      · rintro ⟨hq, hqK⟩
        rcases le_or_gt q.2.1 L with h | h
        · exact .inl ⟨⟨(hUA q (show q.2.1 < L + η by linarith)).1.1 hq, hqK⟩, h⟩
        · have hqB := mem_translate.1 ((hUB q (show L - η < q.2.1 by linarith)).1.1 hq)
          rw [sub_zero] at hqB
          exact .inr ⟨⟨_, ⟨hqB, _, hqK, rfl⟩, by simp⟩, h.le⟩
      · rintro (⟨⟨hq, hqK⟩, (h : q.2.1 ≤ L)⟩ | ⟨⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩, h⟩)
        · exact ⟨(hUA q (show q.2.1 < L + η by linarith)).1.2 hq, hqK⟩
        · refine ⟨(hUB _ ?_).1.2 (mem_translate.2 (by simpa using hr)), ?_⟩
          · exact show L - η < r.2.1 + L by linarith [show L ≤ r.2.1 + L from h]
          · have : heightTime (r.1, (r.2.1 + L, r.2.2)) = x := by
              simp only [heightTime, Prod.ext_iff] at hxr ⊢
              exact ⟨hxr.1.symm, by linarith [hxr.2]⟩
            rwa [mem_preimage, this]
    rw [he]
    exact ((M.isCompact_inter hK).inter_right
      (isClosed_le (continuous_fst.comp continuous_snd) continuous_const)).union
      (((S.isCompact_inter _ (hK.image (by fun_prop))).image (by fun_prop)).inter_right
        (isClosed_le continuous_const (continuous_fst.comp continuous_snd)))
  · obtain ⟨a, ha⟩ := S.exists_bottom
    exact ⟨a, (hend (O := belowHeight a) ((ha.translate 0 L).mono fun q hq ↦ by
      simpa using hq)).mono fun q hq ↦ hq⟩
  · obtain ⟨b, hb⟩ := S.exists_top
    exact ⟨b, (hend (O := aboveHeight b) ((hb.translate 0 L).mono fun q hq ↦ by
      simpa using hq)).mono fun q hq ↦ hq⟩
  · obtain ⟨δ, hδ, hX, -⟩ := M.exists_collar
    exact ⟨min δ η, lt_min hδ hη,
      (hUA.mono fun q (hq : q.2.1 < min δ η) ↦ show q.2.1 < L + η by
        linarith [M.length_nonneg, min_le_right δ η]).trans
      (hX.mono fun q (hq : q.2.1 < min δ η) ↦ hq.trans_le (min_le_left _ _))⟩
  · obtain ⟨R, hR⟩ := S.exists_right
    exact ⟨max L (R + L),
      (hUB.mono fun q (hq : max L (R + L) < q.2.1) ↦ show L - η < q.2.1 by
        linarith [le_max_left L (R + L)]).trans
      (Z.translate_sheet 0 L ▸ (hR.translate 0 L).mono fun q (hq : max L (R + L) < q.2.1) ↦
        show R < q.2.1 - L by linarith [le_max_right L (R + L)])⟩

/-- Left whiskerings of equivalent 2-bordisms are equivalent. -/
theorem IsWhiskerLeft.isEquivalent {S S' : FramedTwoBordism N N'}
    {U U' : FramedTwoBordism (M.comp N) (M.comp N')} (h : IsWhiskerLeft M S U)
    (h' : IsWhiskerLeft M S' U') (hS : S.IsEquivalent S') : U.IsEquivalent U' := by
  obtain ⟨η₀, hη₀, K, hK, hKη, f, g, hfg⟩ := hS.exists_isFramedDiffeo_afterTime
  obtain ⟨η, hη, hA, hB⟩ := h
  obtain ⟨η', hη', hA', hB'⟩ := h'
  set L := M.length
  set K' : Set (ℝ × ℝ) := {x | (x.1 - 0, x.2 - L) ∈ K}
  have hK' : IsCompact K' := by
    have hg : K' = (fun x : ℝ × ℝ ↦ (x.1, x.2 + L)) '' K := by
      ext x
      exact ⟨fun hx ↦ ⟨_, hx, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa [K'] using hy⟩
    exact hg ▸ hK.image (by fun_prop)
  have hK'L : ∀ x ∈ K', L + η₀ < x.2 := fun x hx ↦ by
    have h := hKη (x.1 - 0, x.2 - L) hx
    simp only at h
    linarith
  have hagree := hfg.agreeOn hK.isClosed
  obtain ⟨f', g', hfg'⟩ := IsFramedDiffeo.of_agreeOn (S' := U.toSurface) (T' := U'.toSurface)
    (hfg.translate 0 L) hK'.isClosed (U := {x | L - min η η' < x.2})
    (isOpen_lt continuous_const continuous_snd)
    (fun x hx ↦ show L - min η η' < x.2 by linarith [hK'L x hx, lt_min hη hη'])
    (hB.mono fun q (hq : L - min η η' < q.2.1) ↦ show L - η < q.2.1 by
      linarith [min_le_left η η'])
    (hB'.mono fun q (hq : L - min η η' < q.2.1) ↦ show L - η' < q.2.1 by
      linarith [min_le_right η η'])
    fun q hq ↦ by
      rcases le_or_gt q.2.1 L with h | h
      · exact ((hA.mono inter_subset_left).trans (hA'.mono inter_subset_right).symm) q
          ⟨show q.2.1 < L + η by linarith, show q.2.1 < L + η' by linarith⟩
      · exact (((hB.mono (inter_subset_left.trans inter_subset_left)).trans
          ((hagree.translate 0 L).mono (inter_subset_left.trans inter_subset_right))).trans
          (hB'.mono inter_subset_right).symm) q
          ⟨⟨show L - η < q.2.1 by linarith, hq⟩, show L - η' < q.2.1 by linarith⟩
  exact ⟨K', hK', f', g', hfg'⟩

/-- A cylinder whiskered on the left is the cylinder on the composite. -/
theorem isWhiskerLeft_id {I : FramedTwoBordism N N} {J : FramedTwoBordism (M.comp N) (M.comp N)}
    (hI : I.toSurface = N.toSurface) (hJ : J.toSurface = (M.comp N).toSurface) :
    IsWhiskerLeft M I J := by
  obtain ⟨δ, hδ, hl, hr⟩ := M.exists_agreeOn_comp N
  exact ⟨δ, hδ, hJ ▸ hl, by rw [hI, hJ]; exact hr⟩

/-- Left whiskering by an identity changes nothing. -/
theorem IsWhiskerLeft.toSurface_id_left {S : FramedTwoBordism N N'}
    {U : FramedTwoBordism ((FramedBordism.id Y).comp N) ((FramedBordism.id Y).comp N')}
    (h : IsWhiskerLeft (FramedBordism.id Y) S U) : U.toSurface = S.toSurface := by
  obtain ⟨η, hη, hA, hB⟩ := h
  obtain ⟨δ, hδ, hS⟩ := S.exists_left
  simp only [FramedBordism.length_id, FramedBordism.toSurface_id, translate_zero, zero_add,
    zero_sub] at hA hB
  refine eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases le_or_gt q.2.1 0 with h | h
  · exact ((hA.mono inter_subset_left).trans (hS.mono inter_subset_right).symm) q
      ⟨show q.2.1 < η by linarith, show q.2.1 < δ by linarith⟩
  · exact hB q (show -η < q.2.1 by linarith)

/-- Left whiskering by an identity gives an equivalent surface. -/
theorem IsWhiskerLeft.id_left {S : FramedTwoBordism N N'}
    {U : FramedTwoBordism ((FramedBordism.id Y).comp N) ((FramedBordism.id Y).comp N')}
    (h : IsWhiskerLeft (FramedBordism.id Y) S U) : U.toSurface.IsEquivalent S.toSurface :=
  h.toSurface_id_left ▸ .refl _

/-- Whiskering on the left by a composite is whiskering twice. -/
theorem IsWhiskerLeft.comp_left {L : FramedBordism W X} {S : FramedTwoBordism N N'}
    {U : FramedTwoBordism ((L.comp M).comp N) ((L.comp M).comp N')}
    {V : FramedTwoBordism (M.comp N) (M.comp N')}
    {V' : FramedTwoBordism (L.comp (M.comp N)) (L.comp (M.comp N'))}
    (hU : IsWhiskerLeft (L.comp M) S U) (hV : IsWhiskerLeft M S V)
    (hV' : IsWhiskerLeft L V V') : U.toSurface.IsEquivalent V'.toSurface := by
  suffices h : U.toSurface = V'.toSurface by rw [h]; exact .refl _
  obtain ⟨η, hη, hA, hB⟩ := hU
  obtain ⟨η₁, hη₁, hA₁, hB₁⟩ := hV
  obtain ⟨η₂, hη₂, hA₂, hB₂⟩ := hV'
  have hlen : (L.comp M).length = L.length + M.length := rfl
  refine eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases le_or_gt q.2.1 L.length with h | h
  · exact ((hA.mono (inter_subset_left.trans inter_subset_left)).trans
      ((L.agreeOn_comp_of_le M).mono (inter_subset_left.trans inter_subset_right))
      |>.trans (hA₂.mono inter_subset_right).symm) q
        ⟨⟨show q.2.1 < (L.comp M).length + η by linarith [M.length_nonneg], h⟩,
          show q.2.1 < L.length + η₂ by linarith⟩
  · have e := hB₂ q (show L.length - η₂ < q.2.1 by linarith)
    rcases le_or_gt q.2.1 (L.length + M.length) with h' | h'
    · have e₁ := (hA₁.translate 0 L.length) q
        (show q.2.1 - L.length < M.length + η₁ by linarith)
      have e₂ := hA q (show q.2.1 < (L.comp M).length + η by linarith)
      have e₃ := L.agreeOn_comp_of_gt M q h
      exact ⟨(e₂.1.trans e₃.1).trans (e.1.trans e₁.1).symm,
        (e₂.2.trans e₃.2).trans (e.2.trans e₁.2).symm⟩
    · have e₁ := (hB₁.translate 0 L.length) q
        (show M.length - η₁ < q.2.1 - L.length by linarith)
      rw [translate_translate, zero_add, add_comm M.length, ← hlen] at e₁
      have e₂ := hB q (show (L.comp M).length - η < q.2.1 by linarith)
      exact ⟨e₂.1.trans (e.1.trans e₁.1).symm, e₂.2.trans (e.2.trans e₁.2).symm⟩

/-- Left whiskering respects vertical composition. -/
theorem IsWhiskerLeft.vcomp {S : FramedTwoBordism N N'} {T : FramedTwoBordism N' N''}
    {U : FramedTwoBordism (M.comp N) (M.comp N')} {U' : FramedTwoBordism (M.comp N') (M.comp N'')}
    {V : FramedTwoBordism N N''} {G V' : FramedTwoBordism (M.comp N) (M.comp N'')}
    (hU : IsWhiskerLeft M S U) (hU' : IsWhiskerLeft M T U') (hV : IsVertComp S T V)
    (hG : IsVertComp U U' G) (hV' : IsWhiskerLeft M V V') : G.IsEquivalent V' := by
  obtain ⟨η, hη, hA, hB⟩ := hU
  obtain ⟨η', hη', hA', hB'⟩ := hU'
  obtain ⟨η'', hη'', hA'', hB''⟩ := hV'
  obtain ⟨c, k₁, k₂, hk, hS, hT, hl, hu⟩ := hV
  set L := M.length
  have hMc : ∀ {O : Set SurfaceSpace} {A : FramedSurface},
      AgreeOn O A M.toSurface → AgreeOn {q | (q.1 - c, q.2) ∈ O} (A.translate c 0) M.toSurface :=
    fun {O A} h ↦ by
      have := h.translate c 0
      rw [M.isHeightInvariant c] at this
      exact this.mono fun q hq ↦ by simpa using hq
  refine IsVertComp.isEquivalent hG ⟨c, k₁, k₂, hk, ?_, ?_, ?_, ?_⟩ (IsEquivalent.refl _)
    (IsEquivalent.refl _)
  all_goals intro q hq; rcases le_or_gt q.2.1 L with h | h
  · exact ((hA.mono inter_subset_left).trans (((M.agreeOn_comp_of_le N')).mono
      inter_subset_right).symm) q ⟨show q.2.1 < L + η by linarith, h⟩
  · have e₁ := hB q (show L - η < q.2.1 by linarith)
    have e₂ := (hS.translate 0 L) q (show k₁ < q.1 - 0 by rw [sub_zero]; exact hq)
    have e₃ := M.agreeOn_comp_of_gt N' q h
    exact ⟨(e₁.1.trans e₂.1).trans e₃.1.symm, (e₁.2.trans e₂.2).trans e₃.2.symm⟩
  · exact ((hMc hA' |>.mono inter_subset_left).trans ((M.agreeOn_comp_of_le N').mono
      inter_subset_right).symm) q ⟨show q.2.1 < L + η' by linarith, h⟩
  · have e₁ := (hB'.translate c 0) q (show L - η' < q.2.1 - 0 by linarith)
    rw [translate_translate, add_comm 0 c, add_comm L 0, ← translate_translate c 0 0 L] at e₁
    have e₂ := (hT.translate 0 L) q (show q.1 - 0 < k₂ by rw [sub_zero]; exact hq)
    have e₃ := M.agreeOn_comp_of_gt N' q h
    exact ⟨(e₁.1.trans e₂.1).trans e₃.1.symm, (e₁.2.trans e₂.2).trans e₃.2.symm⟩
  · exact ((hA''.mono inter_subset_left).trans (hA.mono inter_subset_right).symm) q
      ⟨show q.2.1 < L + η'' by linarith, show q.2.1 < L + η by linarith⟩
  · have e₁ := hB'' q (show L - η'' < q.2.1 by linarith)
    have e₂ := (hl.translate 0 L) q (show q.1 - 0 < k₂ by rw [sub_zero]; exact hq)
    have e₃ := hB q (show L - η < q.2.1 by linarith)
    exact ⟨(e₁.1.trans e₂.1).trans e₃.1.symm, (e₁.2.trans e₂.2).trans e₃.2.symm⟩
  · exact ((hA''.mono inter_subset_left).trans ((hMc hA').mono inter_subset_right).symm) q
      ⟨show q.2.1 < L + η'' by linarith, show q.2.1 < L + η' by linarith⟩
  · have e₁ := hB'' q (show L - η'' < q.2.1 by linarith)
    have e₂ := (hu.translate 0 L) q (show k₁ < q.1 - 0 by rw [sub_zero]; exact hq)
    have e₃ := (hB'.translate c 0) q (show L - η' < q.2.1 - 0 by linarith)
    rw [translate_translate, add_comm c 0, add_comm 0 L, ← translate_translate 0 L c 0] at e₂
    exact ⟨(e₁.1.trans e₂.1).trans e₃.1.symm, (e₁.2.trans e₂.2).trans e₃.2.symm⟩

end FramedTwoBordism

end CobordismLow

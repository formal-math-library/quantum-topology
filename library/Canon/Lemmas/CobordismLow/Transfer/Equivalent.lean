import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.Transfer.Conjugate
import Canon.CobordismLow.Framed.Relabelling
import Canon.Lemmas.CobordismLow.Transfer.PlaneMapGlue
import Canon.Lemmas.CobordismLow.VerticalComp

/-!
# Transfers of equivalent 2-bordisms and of vertical composites

Transfers of equivalent framed 2-bordisms along the same relabellings are equivalent: outside a
compact part of the plane the two transfers move the points in the same way, so the equivalence
is conjugated by them. Transfers of two composable 2-bordisms, glued over a common band, transfer
a vertical composite to a vertical composite.

## Main results

* `CobordismLow.FramedTwoBordism.IsTransfer.isEquivalent`: transfers respect equivalence.
* `CobordismLow.FramedTwoBordism.IsTransfer.exists_vcomp`: vertical composites transfer.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface FramedBordism

namespace FramedTwoBordism

variable {X X' Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
  {M N L : FramedBordism X Y} {M' N' L' : FramedBordism X' Y'}
  {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'} {r'' : Relabelling e e' L L'}

/-- Transfers of equivalent framed 2-bordisms along the same relabellings are equivalent. -/
theorem IsTransfer.isEquivalent {S S' : FramedTwoBordism M N} {T T' : FramedTwoBordism M' N'}
    (h : IsTransfer r r' S T) (h' : IsTransfer r r' S' T') (hS : S.IsEquivalent S') :
    T.IsEquivalent T' := by
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  obtain ⟨P', R', δ', hδ', hP'⟩ := h'
  obtain ⟨K, hK, f, g, hfg⟩ := hS
  set B := max R R' with hB
  set K' := K ∪ Icc (-B) B ×ˢ Icc 0 B
  refine ⟨K', hK.union (isCompact_Icc.prod isCompact_Icc), _, _,
    (hfg.mono (L := K') subset_union_left).conjugate P.isFramedMap P.isFramedMap_inv
      ⟨P.left_inv, P.right_inv⟩ P'.isFramedMap P'.isFramedMap_inv ⟨P'.left_inv, P'.right_inv⟩
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q hq hqK ↦ ?_⟩
  simp only [K', mem_union, not_or] at hqK
  obtain ⟨hqK, hqB⟩ := hqK
  have e₁ := hP q hq
  have e₂ := hP' q ((hfg.mem_iff_of_notMem hqK).1 hq)
  suffices P.pos q = P'.pos q by simp [overPlane, this]
  have hR : R ≤ B := le_max_left _ _
  have hR' : R' ≤ B := le_max_right _ _
  by_cases h₁ : q.2.1 < 0
  · rw [e₁.1 (by linarith), e₂.1 (by linarith)]
  by_cases h₂ : B < q.2.1
  · rw [e₁.2.1 (by linarith), e₂.2.1 (by linarith)]
  by_cases h₃ : q.1 < -B
  · rw [e₁.2.2.1 (by linarith), e₂.2.2.1 (by linarith)]
  by_cases h₄ : B < q.1
  · rw [e₁.2.2.2 (by linarith), e₂.2.2.2 (by linarith)]
  · exact absurd ⟨⟨le_of_not_gt h₃, le_of_not_gt h₄⟩, le_of_not_gt h₁, le_of_not_gt h₂⟩ hqB

/-- Transfers of two composable framed 2-bordisms transfer a vertical composite of the two
sources to a vertical composite of the two transfers. -/
theorem IsTransfer.exists_vcomp {S : FramedTwoBordism M N} {T : FramedTwoBordism M' N'}
    {S₂ : FramedTwoBordism N L} {T₂ : FramedTwoBordism N' L'}
    (h : IsTransfer r r' S T) (h₂ : IsTransfer r' r'' S₂ T₂) :
    ∃ U U', IsVertComp S S₂ U ∧ IsVertComp T T₂ U' ∧ IsTransfer r r'' U U' := by
  obtain ⟨P, R, δ, hδ, hP⟩ := h
  obtain ⟨P₂, R₂, δ₂, hδ₂, hP₂⟩ := h₂
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨b', hb'⟩ := T.exists_top
  obtain ⟨a, ha⟩ := S₂.exists_bottom
  obtain ⟨a', ha'⟩ := T₂.exists_bottom
  -- A band of heights in which all four are cylinders and both maps are the middle relabelling.
  set k₁ := max (max b b') R
  set k₂ := k₁ + 1 with hk₂
  set c := k₂ - min (min a a') (-R₂) with hc
  have hk : k₁ < k₂ := lt_add_one k₁
  have hab : min (min a a') (-R₂) ≤ a ∧ min (min a a') (-R₂) ≤ a' ∧
      min (min a a') (-R₂) ≤ -R₂ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hS : AgreeOn (aboveHeight k₁) S.toSurface N.toSurface := hb.mono fun q (hq : k₁ < q.1) ↦
    ((le_max_left b b').trans (le_max_left _ R)).trans_lt hq
  have hT : AgreeOn (aboveHeight k₁) T.toSurface N'.toSurface := hb'.mono fun q (hq : k₁ < q.1) ↦
    ((le_max_right b b').trans (le_max_left _ R)).trans_lt hq
  have hS₂ : AgreeOn (belowHeight k₂) (S₂.toSurface.translate c 0) N.toSurface :=
    (agreeOn_translate_below ha c).mono fun q (hq : q.1 < k₂) ↦ show q.1 < a + c by linarith
  have hT₂ : AgreeOn (belowHeight k₂) (T₂.toSurface.translate c 0) N'.toSurface :=
    (agreeOn_translate_below ha' c).mono fun q (hq : q.1 < k₂) ↦ show q.1 < a' + c by linarith
  obtain ⟨U, hU₁, hU₂⟩ := exists_glue_heights S S₂ hk hS hS₂
  obtain ⟨U', hU₁', hU₂'⟩ := exists_glue_heights T T₂ hk hT hT₂
  set Q := P₂.translate c 0
  have hQ : ∀ q, Q.pos q = P₂.pos (q - (c, (0, 0))) := fun q ↦ rfl
  have hband : ∀ q ∈ U.toSurface.carrier, k₁ < q.1 →
      q - (c, (0, 0)) ∈ S₂.toSurface.carrier := fun q hq h ↦ (hU₂ q h).1.1 hq
  obtain ⟨W, hW₁, hW₂⟩ := PlaneMap.exists_glue
    (W₁ := {x : ℝ × ℝ | x.1 < k₂}) (W₂ := {x : ℝ × ℝ | k₁ < x.1})
    (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
    (fun x ↦ (lt_or_ge x.1 k₂).imp id fun h ↦ hk.trans_le h) hU₁ hU₂ hU₁' hU₂' P Q
    fun q hq (hb₂ : q.1 < k₂) (hb₁ : k₁ < q.1) ↦ by
    rw [hQ, (hP q ((hU₁ q hb₂).1.1 hq)).2.2.2 ((le_max_right _ _).trans_lt hb₁),
      (hP₂ _ (hband q hq hb₁)).2.2.1 (show q.1 - c < -R₂ by linarith [hab.2.2])]
    simp only [Prod.snd_sub, Prod.mk_zero_zero, sub_zero]
  refine ⟨U, U', ⟨c, k₁, k₂, hk, hS, hS₂, hU₁, hU₂⟩, ⟨c, k₁, k₂, hk, hT, hT₂, hU₁', hU₂'⟩, W,
    max (max R R₂) (max (|k₂| + 1) (R₂ + |c|)), min δ δ₂, lt_min hδ hδ₂, fun q hq ↦ ?_⟩
  set Z := max (max R R₂) (max (|k₂| + 1) (R₂ + |c|))
  have hZ₁ : R ≤ Z := (le_max_left _ _).trans (le_max_left _ _)
  have hZ₂ : R₂ ≤ Z := (le_max_right _ _).trans (le_max_left _ _)
  have hZ₃ : |k₂| + 1 ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hZ₄ : R₂ + |c| ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  rcases lt_or_ge q.1 k₂ with h | h
  · have e₁ := hP q ((hU₁ q h).1.1 hq)
    rw [hW₁ q hq h]
    exact ⟨fun h' ↦ e₁.1 (h'.trans_le (min_le_left _ _)), fun h' ↦ e₁.2.1 (hZ₁.trans_lt h'),
      fun h' ↦ e₁.2.2.1 (by linarith), fun h' ↦ by linarith [le_abs_self k₂]⟩
  · have h' : k₁ < q.1 := hk.trans_le h
    have e₂ := hP₂ _ (hband q hq h')
    rw [hW₂ q hq h', hQ]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.mk_zero_zero] at e₂ ⊢
    exact ⟨fun h ↦ e₂.1 (h.trans_le (min_le_right _ _)), fun h ↦ e₂.2.1 (hZ₂.trans_lt h),
      fun h'' ↦ by linarith [neg_abs_le k₂], fun h'' ↦ e₂.2.2.2 (by linarith [le_abs_self c])⟩

end FramedTwoBordism

end CobordismLow

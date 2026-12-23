import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.HeightLevel

/-!
# Splitting framed 2-bordisms along a level

A framed 2-bordism which agrees with a framed 1-bordism over a band of heights is a vertical
composite of two.

## Main results

* `CobordismLow.FramedTwoBordism.exists_isVertComp_of_agreeOn`.
-/

open Set Filter Topology

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- Compactness over the plane passes to a surface contained in two such surfaces and closed. -/
theorem isCompact_inter_of_agreeOn {U S T : FramedSurface} {a b : ℝ} (hab : a < b)
    (hS : AgreeOn (belowHeight b) U S) (hT : AgreeOn (aboveHeight a) U T) {K : Set (ℝ × ℝ)}
    (hSK : IsCompact (S.carrier ∩ heightTime ⁻¹' K))
    (hTK : IsCompact (T.carrier ∩ heightTime ⁻¹' K)) :
    IsCompact (U.carrier ∩ heightTime ⁻¹' K) := by
  have heq : U.carrier ∩ heightTime ⁻¹' K =
      (S.carrier ∩ heightTime ⁻¹' K ∩ {q | q.1 ≤ (a + b) / 2}) ∪
        (T.carrier ∩ heightTime ⁻¹' K ∩ {q | (a + b) / 2 ≤ q.1}) := by
    have hlow : ∀ {q : SurfaceSpace}, q.1 ≤ (a + b) / 2 → q ∈ belowHeight b :=
      fun {q} h ↦ show q.1 < b by linarith
    have hhigh : ∀ {q : SurfaceSpace}, (a + b) / 2 ≤ q.1 → q ∈ aboveHeight a :=
      fun {q} h ↦ show a < q.1 by linarith
    ext q
    constructor
    · rintro ⟨hq, hqK⟩
      rcases le_total q.1 ((a + b) / 2) with h | h
      · exact Or.inl ⟨⟨(hS q (hlow h)).1.1 hq, hqK⟩, h⟩
      · exact Or.inr ⟨⟨(hT q (hhigh h)).1.1 hq, hqK⟩, h⟩
    · rintro (⟨⟨hq, hqK⟩, h⟩ | ⟨⟨hq, hqK⟩, h⟩)
      · exact ⟨(hS q (hlow h)).1.2 hq, hqK⟩
      · exact ⟨(hT q (hhigh h)).1.2 hq, hqK⟩
  rw [heq]
  exact (hSK.inter_right (isClosed_le continuous_fst continuous_const)).union
    (hTK.inter_right (isClosed_le continuous_const continuous_fst))

/-- A framed 2-bordism that is a framed 1-bordism over a band of heights is a vertical composite,
whose parts agree with it below and above the band. -/
theorem exists_isVertComp_of_agreeOn (S : FramedTwoBordism M N) {a b : ℝ} (hab : a < b)
    (h : AgreeOn (betweenHeights a b) S.toSurface P.toSurface) :
    ∃ (A : FramedTwoBordism M P) (B : FramedTwoBordism P N), IsVertComp A B S ∧
      AgreeOn (belowHeight b) A.toSurface S.toSurface ∧
      AgreeOn (aboveHeight a) A.toSurface P.toSurface ∧
      AgreeOn (belowHeight b) B.toSurface P.toSurface ∧
      AgreeOn (aboveHeight a) B.toSurface S.toSurface := by
  have h₁ : AgreeOn (belowHeight b ∩ aboveHeight a) S.toSurface P.toSurface :=
    h.mono fun q hq ↦ ⟨hq.2, hq.1⟩
  have h₂ : AgreeOn (belowHeight b ∩ aboveHeight a) P.toSurface S.toSurface := h₁.symm
  set U := glue S.toSurface P.toSurface (isOpen_belowHeight b) (isOpen_aboveHeight a) h₁
  set V := glue P.toSurface S.toSurface (isOpen_belowHeight b) (isOpen_aboveHeight a) h₂
  have hUS : AgreeOn (belowHeight b) U S.toSurface := agreeOn_glue_left _ _ _
  have hUP : AgreeOn (aboveHeight a) U P.toSurface := agreeOn_glue_right _ _ _
  have hVP : AgreeOn (belowHeight b) V P.toSurface := agreeOn_glue_left _ _ _
  have hVS : AgreeOn (aboveHeight a) V S.toSurface := agreeOn_glue_right _ _ _
  have hcase : ∀ q : SurfaceSpace, q ∈ belowHeight b ∨ q ∈ aboveHeight a := fun q ↦
    (lt_or_ge q.1 b).imp id fun hq ↦ hab.trans_le hq
  obtain ⟨δS, hδS, hSX⟩ := S.exists_left
  obtain ⟨RS, hSY⟩ := S.exists_right
  obtain ⟨δP, hδP, hPX, hPY⟩ := P.exists_collar
  obtain ⟨a₀, hSM⟩ := S.exists_bottom
  obtain ⟨b₀, hSN⟩ := S.exists_top
  have hl : ∀ {q : SurfaceSpace}, q ∈ beforeTime (min δS δP) →
      q ∈ beforeTime δS ∧ q ∈ beforeTime δP := fun hq ↦
    ⟨lt_of_lt_of_le hq (min_le_left δS δP), lt_of_lt_of_le hq (min_le_right δS δP)⟩
  have hr : ∀ {q : SurfaceSpace}, q ∈ afterTime (max RS (P.length - δP)) →
      q ∈ afterTime RS ∧ q ∈ afterTime (P.length - δP) := fun hq ↦
    ⟨lt_of_le_of_lt (le_max_left RS (P.length - δP)) hq,
      lt_of_le_of_lt (le_max_right RS (P.length - δP)) hq⟩
  refine ⟨{
    toSurface := U
    isCompact_inter := fun K hK ↦ isCompact_inter_of_agreeOn hab hUS hUP (S.isCompact_inter K hK)
      (P.isCompact_inter hK)
    exists_bottom := ⟨min a₀ b, (hUS.mono fun q hq ↦ lt_of_lt_of_le
      (show q.1 < min a₀ b from hq) (min_le_right _ _)).trans (hSM.mono fun q hq ↦ lt_of_lt_of_le
      (show q.1 < min a₀ b from hq) (min_le_left _ _))⟩
    exists_top := ⟨a, hUP⟩
    exists_left := ⟨min δS δP, lt_min hδS hδP, fun q hq ↦ (hcase q).elim
      (fun hb ↦ ((hUS.mono inter_subset_left).trans (hSX.mono inter_subset_right)) q ⟨hb,
          (hl hq).1⟩)
      fun ha ↦ ((hUP.mono inter_subset_left).trans (hPX.mono inter_subset_right)) q ⟨ha, (hl hq).2⟩⟩
    exists_right := ⟨max RS (P.length - δP), fun q hq ↦ (hcase q).elim
      (fun hb ↦ ((hUS.mono inter_subset_left).trans (hSY.mono inter_subset_right)) q ⟨hb,
          (hr hq).1⟩)
      fun ha ↦ ((hUP.mono inter_subset_left).trans (hPY.mono inter_subset_right)) q ⟨ha,
          (hr hq).2⟩⟩ },
    {
    toSurface := V
    isCompact_inter := fun K hK ↦ isCompact_inter_of_agreeOn hab hVP hVS (P.isCompact_inter hK)
      (S.isCompact_inter K hK)
    exists_bottom := ⟨b, hVP⟩
    exists_top := ⟨max b₀ a, (hVS.mono fun q hq ↦ lt_of_le_of_lt (le_max_right b₀ a)
      (show max b₀ a < q.1 from hq)).trans (hSN.mono fun q hq ↦ lt_of_le_of_lt (le_max_left b₀ a)
      (show max b₀ a < q.1 from hq))⟩
    exists_left := ⟨min δS δP, lt_min hδS hδP, fun q hq ↦ (hcase q).elim
      (fun hb ↦ ((hVP.mono inter_subset_left).trans (hPX.mono inter_subset_right)) q ⟨hb,
          (hl hq).2⟩)
      fun ha ↦ ((hVS.mono inter_subset_left).trans (hSX.mono inter_subset_right)) q ⟨ha, (hl hq).1⟩⟩
    exists_right := ⟨max RS (P.length - δP), fun q hq ↦ (hcase q).elim
      (fun hb ↦ ((hVP.mono inter_subset_left).trans (hPY.mono inter_subset_right)) q ⟨hb,
          (hr hq).2⟩)
      fun ha ↦ ((hVS.mono inter_subset_left).trans (hSY.mono inter_subset_right)) q ⟨ha,
          (hr hq).1⟩⟩ },
    ⟨0, a, b, hab, hUP, by simpa using hVP, hUS.symm, by simpa using hVS.symm⟩,
    hUS, hUP, hVP, hVS⟩

end FramedTwoBordism

end CobordismLow

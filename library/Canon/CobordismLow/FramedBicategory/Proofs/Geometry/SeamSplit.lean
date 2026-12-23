import Canon.CobordismLow.Framed.VerticalComposite
import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Profiles
import Canon.Lemmas.CobordismLow.SeamWinding

/-!
# Splitting a framed 2-bordism along seams

A framed 2-bordism between composites may have, on one side of a seam, the points of the product
on the common factor. When its framing does not turn along the vertical lines on that side, it is
equivalent to a whiskering of a 2-bordism between the other factors. The factors on the seam side
may contain closed components, whose turning has then to vanish as well.

## Main results

* `CobordismLow.FramedTwoBordism.exists_isWhiskerLeft_of_seamWinding`: the first factor is split
  off.
* `CobordismLow.FramedTwoBordism.exists_isWhiskerRight_of_seamWinding`: the second one, when the
  two lengths on the other side are equal.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y Z : FramedPoints}

/-- The translate of a surface that is compact over compact parts of the plane is one too. -/
theorem FramedSurface.isCompact_inter_translate {S : FramedSurface}
    (hS : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K)) (b : ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact ((S.translate 0 b).carrier ∩ heightTime ⁻¹' K) := by
  convert (hS _ (hK.image (continuous_id.sub (continuous_const (y := ((0 : ℝ), b)))))).image
    (continuous_id.add (continuous_const (y := ((0, (b, 0)) : SurfaceSpace)))) using 1
  ext q
  constructor
  · rintro ⟨hq, hK'⟩
    refine ⟨q - (0, (b, 0)), ⟨hq, heightTime q, hK', ?_⟩, by simp⟩
    simp [heightTime]
  · rintro ⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩
    refine ⟨by simpa [mem_translate] using hr, ?_⟩
    have : x = heightTime r + (0, b) := sub_eq_iff_eq_add.1 hxr
    simpa [heightTime, this] using hx

/-- Two surfaces that are compact over compact parts of the plane, glued in time, give one. -/
theorem FramedSurface.isCompact_inter_glueTime {S T : FramedSurface} {L : ℝ}
    (h : ∃ δ > 0, AgreeOn (afterTime (L - δ) ∩ beforeTime (L + δ)) S T)
    (hS : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K))
    (hT : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (T.carrier ∩ heightTime ⁻¹' K))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact ((glueTime S T L h).carrier ∩ heightTime ⁻¹' K) := by
  obtain ⟨δ, hδ, hl, hr⟩ := exists_agreeOn_glueTime h
  have h1 : IsClosed {x : ℝ × ℝ | x.2 ≤ L} := isClosed_le continuous_snd continuous_const
  have h2 : IsClosed {x : ℝ × ℝ | L ≤ x.2} := isClosed_le continuous_const continuous_snd
  convert (hS _ (hK.inter_right h1)).union (hT _ (hK.inter_right h2)) using 1
  ext q
  constructor
  · rintro ⟨hq, hK'⟩
    rcases le_or_gt q.2.1 L with ht | ht
    · exact .inl ⟨(hl q (lt_of_le_of_lt ht (lt_add_of_pos_right L hδ))).1.1 hq, hK', ht⟩
    · exact .inr ⟨(hr q (lt_trans (sub_lt_self L hδ) ht)).1.1 hq, hK', ht.le⟩
  · rintro (⟨hq, hK', ht⟩ | ⟨hq, hK', ht⟩)
    · exact ⟨(hl q (lt_of_le_of_lt (show q.2.1 ≤ L from ht) (lt_add_of_pos_right L hδ))).1.2 hq,
        hK'⟩
    · exact ⟨(hr q (lt_of_lt_of_le (sub_lt_self L hδ) (show L ≤ q.2.1 from ht))).1.2 hq, hK'⟩

namespace FramedTwoBordism

/-- A representative with the points of the first factor on the side of the seam forms a band
there, with some bounds for the heights. -/
theorem exists_isSeamBand_left {f : FramedBordism X Y} {N N' : FramedBordism Y Z}
    (U : FramedTwoBordism (f.comp N) (f.comp N')) {η : ℝ} (hη : 0 < η)
    (hcar : ∀ q : SurfaceSpace, q.2.1 < f.length + η →
      (q ∈ U.toSurface.carrier ↔ q ∈ f.toSurface.carrier)) :
    ∃ η' a b : ℝ, 0 < η' ∧ η' ≤ η ∧
      IsSeamBand f.toSurface U.toSurface (Iio (f.length + η')) a b := by
  obtain ⟨δ, hδ, hN, -⟩ := f.exists_agreeOn_comp N
  obtain ⟨δ', hδ', hN', -⟩ := f.exists_agreeOn_comp N'
  obtain ⟨a, ha⟩ := U.exists_bottom
  obtain ⟨b, hb⟩ := U.exists_top
  have h1 : min η (min δ δ') ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min η (min δ δ') ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min η (min δ δ'), min a b - 1, max a b + 1, lt_min hη (lt_min hδ hδ'), min_le_left _ _,
    f.isHeightInvariant, isOpen_Iio, fun q (hq : q.2.1 < _) ↦ hcar q
      (by linarith [min_le_left η (min δ δ')]), by linarith [min_le_max (a := a) (b := b)],
    fun q _ (hq : q.2.1 < _) hqs ↦ ?_⟩
  simp only [mem_Ioo, not_and_or, not_lt] at hqs
  rcases hqs with hs | hs
  · exact (ha q (show q.1 < a by linarith [min_le_left a b])).2.trans
      (hN q (show q.2.1 < f.length + δ by linarith)).2
  · exact (hb q (show b < q.1 by linarith [le_max_right a b])).2.trans
      (hN' q (show q.2.1 < f.length + δ' by linarith)).2

/-- A representative with the points of the second factor on the side of the seam forms a band
there, when the two lengths on the other side are equal. -/
theorem exists_isSeamBand_right {M M' : FramedBordism X Y} {g : FramedBordism Y Z}
    (hlen : M'.length = M.length) (U : FramedTwoBordism (M.comp g) (M'.comp g)) {η : ℝ}
    (hη : 0 < η) (hcar : ∀ q : SurfaceSpace, M.length - η < q.2.1 →
      (q ∈ U.toSurface.carrier ↔ q ∈ (g.toSurface.translate 0 M.length).carrier)) :
    ∃ η' a b : ℝ, 0 < η' ∧ η' ≤ η ∧
      IsSeamBand (g.toSurface.translate 0 M.length) U.toSurface (Ioi (M.length - η')) a b := by
  obtain ⟨δ, hδ, -, hM⟩ := M.exists_agreeOn_comp g
  obtain ⟨δ', hδ', -, hM'⟩ := M'.exists_agreeOn_comp g
  rw [hlen] at hM'
  obtain ⟨a, ha⟩ := U.exists_bottom
  obtain ⟨b, hb⟩ := U.exists_top
  have h1 : min η (min δ δ') ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min η (min δ δ') ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min η (min δ δ'), min a b - 1, max a b + 1, lt_min hη (lt_min hδ hδ'), min_le_left _ _,
    g.isHeightInvariant.translate _, isOpen_Ioi, fun q (hq : _ < q.2.1) ↦ hcar q
      (by linarith [min_le_left η (min δ δ')]), by linarith [min_le_max (a := a) (b := b)],
    fun q _ (hq : _ < q.2.1) hqs ↦ ?_⟩
  simp only [mem_Ioo, not_and_or, not_lt] at hqs
  rcases hqs with hs | hs
  · exact (ha q (show q.1 < a by linarith [min_le_left a b])).2.trans
      (hM q (show M.length - δ < q.2.1 by linarith)).2
  · exact (hb q (show b < q.1 by linarith [le_max_right a b])).2.trans
      (hM' q (show M.length - δ' < q.2.1 by linarith)).2

/-- A surface with the points of a 2-bordism, with its framing outside a box of heights and times,
and starting as the sheet is a 2-bordism between the same bordisms. -/
theorem exists_toSurface_eq {M N : FramedBordism X Y}
    (U : FramedTwoBordism M N) {V : FramedSurface}
    (hVU : V.carrier = U.toSurface.carrier) {a b c d : ℝ}
    (hout : ∀ q : SurfaceSpace, heightTime q ∉ Icc a b ×ˢ Icc c d →
      V.frame q = U.toSurface.frame q)
    (hleft : ∃ δ > 0, AgreeOn (beforeTime δ) V X.sheet) :
    ∃ U' : FramedTwoBordism M N, U'.toSurface = V := by
  obtain ⟨R, hR⟩ := U.exists_right
  obtain ⟨a₀, ha₀⟩ := U.exists_bottom
  obtain ⟨b₀, hb₀⟩ := U.exists_top
  have hV : ∀ {O : Set SurfaceSpace} {T : FramedSurface}, AgreeOn O U.toSurface T →
      (∀ q ∈ O, heightTime q ∉ Icc a b ×ˢ Icc c d) → AgreeOn O V T := fun hT hO q hq ↦
    ⟨by rw [hVU]; exact (hT q hq).1, (hout q (hO q hq)).trans (hT q hq).2⟩
  exact ⟨{
    toSurface := V
    isCompact_inter := fun K hK ↦ hVU ▸ U.isCompact_inter K hK
    exists_bottom := ⟨min a a₀, hV
      (ha₀.mono fun q (hq : q.1 < _) ↦ hq.trans_le (min_le_right a a₀))
      fun q (hq : q.1 < _) hm ↦ not_le.2 (hq.trans_le (min_le_left a a₀)) hm.1.1⟩
    exists_top := ⟨max b b₀, hV
      (hb₀.mono fun q (hq : _ < q.1) ↦ (le_max_right b b₀).trans_lt hq)
      fun q (hq : _ < q.1) hm ↦ not_le.2 ((le_max_left b b₀).trans_lt hq) hm.1.2⟩
    exists_left := hleft
    exists_right := ⟨max R d, hV
      (hR.mono fun q (hq : _ < q.2.1) ↦ (le_max_left R d).trans_lt hq)
      fun q (hq : _ < q.2.1) hm ↦ not_le.2 ((le_max_right R d).trans_lt hq) hm.2.2⟩ }, rfl⟩

/-- A 2-bordism which is the first factor up to after the seam is a whiskering on the left by it:
the other factor is cut off at the seam and glued to the sheet. -/
theorem exists_isWhiskerLeft_of_agreeOn {f : FramedBordism X Y} {N N' : FramedBordism Y Z}
    (U : FramedTwoBordism (f.comp N) (f.comp N')) {ζ : ℝ} (hζ : 0 < ζ)
    (hleft : AgreeOn (beforeTime (f.length + ζ)) U.toSurface f.toSurface) :
    ∃ S : FramedTwoBordism N N', IsWhiskerLeft f S U ∧
      ∀ q : SurfaceSpace, 0 < q.2.1 → (q ∈ S.toSurface.carrier ↔
        ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace) ∈ U.toSurface.carrier) := by
  obtain ⟨δ₂, hδ₂, -, hfY⟩ := f.exists_collar
  obtain ⟨δN, hδN, hNY, -⟩ := N.exists_collar
  obtain ⟨δN', hδN', hN'Y, -⟩ := N'.exists_collar
  set ε := min (ζ) δ₂
  have hε : 0 < ε := lt_min hζ hδ₂
  have hε1 : ε ≤ ζ := min_le_left _ _
  have hε2 : ε ≤ δ₂ := min_le_right _ _
  have hglue : ∃ δ > 0, AgreeOn (afterTime (0 - δ) ∩ beforeTime (0 + δ))
      Y.sheet (U.toSurface.translate 0 (-f.length)) := by
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hq1' : 0 - ε < q.2.1 := hq1
    have hq2' : q.2.1 < 0 + ε := hq2
    rw [mem_translate, frame_translate, sub_zero, sub_neg_eq_add]
    obtain ⟨h1, h2⟩ := hleft ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace)
      (show q.2.1 + f.length < f.length + ζ by linarith)
    obtain ⟨h3, h4⟩ := hfY ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace)
      (show f.length - δ₂ < q.2.1 + f.length by linarith)
    exact ⟨(h1.trans h3).symm, (h2.trans h4).symm⟩
  obtain ⟨δS, hδS, hSl, hSr⟩ := exists_agreeOn_glueTime hglue
  have key : ∀ q : SurfaceSpace, 0 < q.2.1 →
      (q ∈ (glueTime _ _ 0 hglue).carrier ↔
        ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace) ∈ U.toSurface.carrier) ∧
      (glueTime _ _ 0 hglue).frame q =
        U.toSurface.frame (q.1, (q.2.1 + f.length, q.2.2)) := fun q hq ↦ by
    simpa [mem_translate, frame_translate] using
      hSr q (show 0 - δS < q.2.1 by linarith)
  have hside : ∀ (s₀ : ℝ) (O : Set SurfaceSpace) (N₁ : FramedBordism Y Z) (δ₀ : ℝ), 0 < δ₀ →
      AgreeOn (beforeTime δ₀) N₁.toSurface Y.sheet →
      (∀ q ∈ O, ∀ t : ℝ, ((q.1, (t, q.2.2)) : SurfaceSpace) ∈ O) →
      AgreeOn O U.toSurface (f.comp N₁).toSurface →
      AgreeOn O (glueTime _ _ 0 hglue) N₁.toSurface := by
    intro _ O N₁ δ₀ hδ₀ hN₁ hO hV q hq
    rcases le_or_gt q.2.1 0 with ht | ht
    · obtain ⟨h1, h2⟩ := hSl q (show q.2.1 < 0 + δS by linarith)
      obtain ⟨h3, h4⟩ := hN₁ q (show q.2.1 < δ₀ by linarith)
      exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
    · obtain ⟨h1, h2⟩ := key q ht
      obtain ⟨h3, h4⟩ := hV _ (hO q hq (q.2.1 + f.length))
      obtain ⟨h5, h6⟩ := f.agreeOn_comp_of_gt N₁ ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace)
        (show f.length < q.2.1 + f.length by linarith)
      simp [mem_translate, frame_translate] at h5 h6
      exact ⟨h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩
  obtain ⟨a₁, ha₁⟩ := U.exists_bottom
  obtain ⟨b₁, hb₁⟩ := U.exists_top
  obtain ⟨R₁, hR₁⟩ := U.exists_right
  let S : FramedTwoBordism N N' :=
    { toSurface := glueTime _ _ 0 hglue
      isCompact_inter := fun K hK ↦ isCompact_inter_glueTime hglue
        (fun K hK ↦ (FramedBordism.id Y).isCompact_inter hK)
        (fun K hK ↦ isCompact_inter_translate U.isCompact_inter _ hK) hK
      exists_bottom := ⟨a₁, hside a₁ _ N δN hδN hNY (fun _ hq _ ↦ hq) ha₁⟩
      exists_top := ⟨b₁, hside b₁ _ N' δN' hδN' hN'Y (fun _ hq _ ↦ hq) hb₁⟩
      exists_left := ⟨δS, hδS, by simpa using hSl⟩
      exists_right := ⟨max 0 (R₁ - f.length), fun q (hq : _ < q.2.1) ↦ by
        obtain ⟨h1, h2⟩ := key q ((le_max_left 0 (R₁ - f.length)).trans_lt hq)
        obtain ⟨h3, h4⟩ := hR₁ ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace)
          (show R₁ < q.2.1 + f.length by linarith [le_max_right 0 (R₁ - f.length)])
        exact ⟨h1.trans h3, h2.trans h4⟩⟩ }
  refine ⟨S, ⟨min ε δS, lt_min hε hδS, ?_, ?_⟩, fun q hq ↦ (key q hq).1⟩
  · exact hleft.mono fun q (hq : q.2.1 < _) ↦
      show q.2.1 < f.length + ζ by linarith [min_le_left ε δS]
  · intro q hq
    have hq' : f.length - min ε δS < q.2.1 := hq
    rw [mem_translate, frame_translate, sub_zero]
    obtain ⟨h1, h2⟩ := hSr ((q.1, (q.2.1 - f.length, q.2.2)) : SurfaceSpace)
      (show 0 - δS < q.2.1 - f.length by linarith [min_le_right ε δS])
    simp [mem_translate, frame_translate] at h1 h2
    exact ⟨h1.symm, h2.symm⟩

/-- If the framing of `U` does not turn on the band of the first factor, `U` is equivalent to a
whiskering on the left by that factor, with the same points. -/
theorem exists_isWhiskerLeft_of_seamWinding {f : FramedBordism X Y} {N N' : FramedBordism Y Z}
    (U : FramedTwoBordism (f.comp N) (f.comp N')) {η a b : ℝ} (hη : 0 < η)
    (h : IsSeamBand f.toSurface U.toSurface (Iio (f.length + η)) a b)
    (hw : ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ f.toSurface.carrier → x.1 < f.length + η →
      seamWinding f.toSurface U.toSurface a b x = 0) :
    ∃ (S : FramedTwoBordism N N') (U' : FramedTwoBordism (f.comp N) (f.comp N')),
      IsWhiskerLeft f S U' ∧ U.IsEquivalent U' ∧ U'.toSurface.carrier = U.toSurface.carrier ∧
        (∀ q : SurfaceSpace, 0 < q.2.1 → (q ∈ S.toSurface.carrier ↔
          ((q.1, (q.2.1 + f.length, q.2.2)) : SurfaceSpace) ∈ U.toSurface.carrier)) ∧
        ∃ K, U'.toSurface.FramingsIsotopic K U.toSurface.frame U'.toSurface.frame := by
  obtain ⟨δ₁, hδ₁, hUX⟩ := U.exists_left
  obtain ⟨δ₂, hδ₂, hfX, -⟩ := f.exists_collar
  obtain ⟨w, hw₁, -, hw₂, hw₃, hw₄⟩ := exists_step
    (show f.length + η / 3 < f.length + η / 2 by linarith) (zero_le_one' ℝ)
  set l : ℝ → ℝ := fun t ↦ 1 - w t
  have hsupp : tsupport l ⊆ Iio (f.length + η) := fun t ht ↦ by
    have hsub : Function.support l ⊆ Iic (f.length + η / 2) := fun s hs ↦ by
      refine show s ≤ f.length + η / 2 from le_of_not_gt fun hs' ↦ ?_
      exact Function.mem_support.1 hs (by simp [l, hw₃ s hs'.le])
    have : t ∈ Iic (f.length + η / 2) := closure_minimal hsub isClosed_Iic ht
    change t < f.length + η
    linarith [show t ≤ f.length + η / 2 from this]
  set c := min δ₁ δ₂
  set d := f.length + η
  have hc : 0 < c := lt_min hδ₁ hδ₂
  obtain ⟨V, hVU, hiso, hout, -, hone, -⟩ := h.exists_flatten hw
    (contDiff_const.sub hw₁ : ContDiff ℝ ∞ l)
    (fun t ↦ ⟨by linarith [(hw₄ t).2], by linarith [(hw₄ t).1]⟩) hsupp (c := c) (d := d)
    fun q _ (hq : q.2.1 < _) hqc _ s ↦ by
      have : q.2.1 < c := by
        by_contra hlt
        exact hqc ⟨not_lt.1 hlt, hq.le⟩
      exact (hUX ((s, q.2) : SurfaceSpace)
          (show q.2.1 < δ₁ from this.trans_le (min_le_left _ _))).2.trans
        (hfX ((s, q.2) : SurfaceSpace)
          (show q.2.1 < δ₂ from this.trans_le (min_le_right _ _))).2.symm
  have hVout : ∀ q : SurfaceSpace, heightTime q ∉ Icc a b ×ˢ Icc c d →
      (q ∈ V.carrier ↔ q ∈ U.toSurface.carrier) ∧ V.frame q = U.toSurface.frame q :=
    fun q hq ↦ ⟨by rw [hVU], hout q hq⟩
  obtain ⟨U', rfl⟩ := U.exists_toSurface_eq hVU hout ⟨c, hc, fun q (hq : q.2.1 < c) ↦ by
    obtain ⟨h1, h2⟩ := hVout q fun hm ↦ not_le.2 hq hm.2.1
    obtain ⟨h3, h4⟩ := hUX q (show q.2.1 < δ₁ from hq.trans_le (min_le_left _ _))
    exact ⟨h1.trans h3, h2.trans h4⟩⟩
  have hleft : AgreeOn (beforeTime (f.length + η / 3)) U'.toSurface f.toSurface :=
    agreeOn_of_eqOn (fun q (hq : q.2.1 < _) ↦ by
      rw [hVU]; exact h.mem_iff q (show q.2.1 < f.length + η by linarith))
      fun q (hq : q.2.1 < _) hqV ↦ by
        have hqJ : q.2.1 < f.length + η := by linarith
        refine hone q ((h.mem_iff q hqJ).1 (hVU ▸ hqV)) hqJ ?_
        simp [hw₂ _ hq.le]
  obtain ⟨S, hS, hSU⟩ := U'.exists_isWhiskerLeft_of_agreeOn (ζ := η / 3) (by linarith) hleft
  exact ⟨S, U', hS, isEquivalent_of_framingsIsotopic (isCompact_Icc.prod isCompact_Icc) hVU.symm
    hiso, hVU, fun q hq ↦ (hSU q hq).trans (by rw [hVU]), _, hiso⟩

/-- A 2-bordism which is the second factor from before the seam is a whiskering on the right by
it along the constant profile: the other factor is cut off at the seam and glued to the sheet. -/
theorem exists_isWhiskerRight_of_agreeOn {M M' : FramedBordism X Y} {g : FramedBordism Y Z}
    (hlen : M'.length = M.length) (U : FramedTwoBordism (M.comp g) (M'.comp g)) {ζ : ℝ}
    (hζ : 0 < ζ) (hright : AgreeOn (afterTime (M.length - ζ)) U.toSurface
      (g.toSurface.translate 0 M.length)) :
    ∃ S : FramedTwoBordism M M', IsWhiskerRight S g U ∧
      ∃ ζ > 0, AgreeOn (afterTime (M.length - ζ)) S.toSurface Y.sheet ∧
        AgreeOn (beforeTime (M.length + ζ)) U.toSurface S.toSurface := by
  obtain ⟨δ₁, hδ₁, hgY, -⟩ := g.exists_collar
  obtain ⟨δX, hδX, hUX⟩ := U.exists_left
  obtain ⟨δM, hδM, -, hMY⟩ := M.exists_collar
  obtain ⟨δM', hδM', -, hM'Y⟩ := M'.exists_collar
  have hM0 := M.length_nonneg
  set ε := min (ζ) δ₁
  have hε : 0 < ε := lt_min hζ hδ₁
  have hε1 : ε ≤ ζ := min_le_left _ _
  have hε2 : ε ≤ δ₁ := min_le_right _ _
  have hglue : ∃ δ > 0, AgreeOn (afterTime (M.length - δ) ∩ beforeTime (M.length + δ))
      U.toSurface Y.sheet := by
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    obtain ⟨hq1, hq2⟩ := hq
    have hq1' : M.length - ε < q.2.1 := hq1
    have hq2' : q.2.1 < M.length + ε := hq2
    obtain ⟨h1, h2⟩ := hright q (show M.length - ζ < q.2.1 by linarith)
    obtain ⟨h3, h4⟩ := hgY ((q.1, (q.2.1 - M.length, q.2.2)) : SurfaceSpace)
      (show q.2.1 - M.length < δ₁ by linarith)
    simp only [mem_translate, frame_translate, sub_zero] at h1 h2
    exact ⟨h1.trans h3, h2.trans h4⟩
  obtain ⟨δS, hδS, hSl, hSr⟩ := exists_agreeOn_glueTime hglue
  obtain ⟨a₁, ha₁⟩ := U.exists_bottom
  obtain ⟨b₁, hb₁⟩ := U.exists_top
  have hside : ∀ (O : Set SurfaceSpace) (M₁ : FramedBordism X Y) (δ₀ : ℝ),
      M₁.length = M.length → 0 < δ₀ →
      AgreeOn (afterTime (M₁.length - δ₀)) M₁.toSurface Y.sheet →
      AgreeOn O U.toSurface (M₁.comp g).toSurface →
      AgreeOn O (glueTime _ _ _ hglue) M₁.toSurface := by
    intro O M₁ δ₀ hM₁ hδ₀ hY hV q hq
    rcases le_or_gt q.2.1 M.length with ht | ht
    · obtain ⟨h1, h2⟩ := hSl q (show q.2.1 < M.length + δS by linarith)
      obtain ⟨h3, h4⟩ := hV q hq
      obtain ⟨h5, h6⟩ := M₁.agreeOn_comp_of_le g q (show q.2.1 ≤ M₁.length by linarith)
      exact ⟨h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩
    · obtain ⟨h1, h2⟩ := hSr q (show M.length - δS < q.2.1 by linarith)
      obtain ⟨h3, h4⟩ := hY q (show M₁.length - δ₀ < q.2.1 by linarith)
      exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  let S : FramedTwoBordism M M' :=
    { toSurface := glueTime _ _ _ hglue
      isCompact_inter := fun K hK ↦ isCompact_inter_glueTime hglue U.isCompact_inter
        (fun K hK ↦ (FramedBordism.id Y).isCompact_inter hK) hK
      exists_bottom := ⟨a₁, hside _ M δM rfl hδM hMY ha₁⟩
      exists_top := ⟨b₁, hside _ M' δM' hlen hδM' hM'Y hb₁⟩
      exists_left := ⟨min δX (M.length + δS), lt_min hδX (by linarith),
        (hSl.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le (min_le_right _ _)).trans
          (hUX.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le (min_le_left _ _))⟩
      exists_right := ⟨M.length - δS, hSr⟩ }
  refine ⟨S, ⟨fun _ ↦ M.length, fun _ ↦ 0, min ε δS, lt_min hε hδS,
      ⟨contDiff_const, fun _ ↦ hM0, 0, fun _ _ ↦ rfl, fun _ _ ↦ hlen.symm⟩,
      contDiff_const, fun _ _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩,
    δS, hδS, hSr, hSl.symm⟩
  · exact hSr.mono fun q (hq : M.length - min ε δS < q.2.1) ↦
      show M.length - δS < q.2.1 by linarith [min_le_right ε δS]
  · exact (hSl.mono fun q (hq : q.2.1 < M.length + min ε δS) ↦
      show q.2.1 < M.length + δS by linarith [min_le_right ε δS]).symm
  · have hq' : M.length - min ε δS < q.2.1 := hq
    obtain ⟨h1, h2⟩ := hright q
      (show M.length - ζ < q.2.1 by linarith [min_le_left ε δS])
    simp only [mem_translate, frame_translate, sub_zero] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    funext i
    simp [shearFrame, unshear]

/-- If the framing of `U` does not turn on the band of the second factor, and the two lengths on
the other side are equal, `U` is equivalent to a whiskering on the right by that factor, with the
same points, along the constant profile. -/
theorem exists_isWhiskerRight_of_seamWinding {M M' : FramedBordism X Y} {g : FramedBordism Y Z}
    (hlen : M'.length = M.length) (U : FramedTwoBordism (M.comp g) (M'.comp g)) {η a b : ℝ}
    (hη : 0 < η)
    (h : IsSeamBand (g.toSurface.translate 0 M.length) U.toSurface (Ioi (M.length - η)) a b)
    (hw : ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ (g.toSurface.translate 0 M.length).carrier →
      M.length - η < x.1 →
        seamWinding (g.toSurface.translate 0 M.length) U.toSurface a b x = 0) :
    ∃ (S : FramedTwoBordism M M') (U' : FramedTwoBordism (M.comp g) (M'.comp g)),
      IsWhiskerRight S g U' ∧ U.IsEquivalent U' ∧ U'.toSurface.carrier = U.toSurface.carrier ∧
        (∃ ζ > 0, AgreeOn (afterTime (M.length - ζ)) S.toSurface Y.sheet ∧
          AgreeOn (beforeTime (M.length + ζ)) U'.toSurface S.toSurface) ∧
        ∃ K, U'.toSurface.FramingsIsotopic K U.toSurface.frame U'.toSurface.frame := by
  set A := g.toSurface.translate 0 M.length
  obtain ⟨δ₁, hδ₁, -, hgZ⟩ := g.exists_collar
  obtain ⟨δ₂, hδ₂, hUX⟩ := U.exists_left
  obtain ⟨R, hR⟩ := U.exists_right
  obtain ⟨l, hl₁, -, hl₂, hl₃, hl₄⟩ := exists_step
    (show M.length - η / 2 < M.length - η / 3 by linarith) (zero_le_one' ℝ)
  have hsupp : tsupport l ⊆ Ioi (M.length - η) := fun t ht ↦ by
    have hsub : Function.support l ⊆ Ici (M.length - η / 2) := fun s hs ↦
      le_of_not_gt fun hs' ↦ Function.mem_support.1 hs (hl₂ s hs'.le)
    change M.length - η < t
    linarith [show M.length - η / 2 ≤ t from closure_minimal hsub isClosed_Ici ht]
  set c := M.length - η / 2
  set d := max c (max R (M.length + g.length))
  have hcd : ∀ t, d < t → R < t ∧ M.length + g.length < t := fun t ht ↦
    ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right c _)) ht,
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right c _)) ht⟩
  obtain ⟨V, hVU, hiso, hout, hzero, hone, hline⟩ := h.exists_flatten hw hl₁ (fun t ↦ hl₄ t) hsupp
    (c := c) (d := d) fun q _ _ hqc hl0 s ↦ by
      have hd : d < q.2.1 := by
        by_contra hle
        exact hqc ⟨le_of_not_gt fun hlt ↦ hl0 (hl₂ _ hlt.le), not_lt.1 hle⟩
      obtain ⟨h1, h2⟩ := hcd _ hd
      rw [(hR ((s, q.2) : SurfaceSpace) (show R < q.2.1 from h1)).2]
      simp only [A, frame_translate, sub_zero]
      rw [(hgZ ((s, (q.2.1 - M.length, q.2.2)) : SurfaceSpace)
        (show g.length - δ₁ < q.2.1 - M.length by linarith)).2]
      rfl
  have hright : AgreeOn (afterTime (M.length - η / 3)) V A :=
    agreeOn_of_eqOn (fun q (hq : _ < q.2.1) ↦ by
      rw [hVU]; exact h.mem_iff q (show M.length - η < q.2.1 by linarith))
      fun q (hq : _ < q.2.1) hqV ↦ by
        have hqJ : M.length - η < q.2.1 := by linarith
        exact hone q ((h.mem_iff q hqJ).1 (hVU ▸ hqV)) hqJ (hl₃ _ hq.le)
  -- before the start both framings are constant along lines, so nothing is changed there
  have hVX : AgreeOn (beforeTime δ₂) V X.sheet := fun q (hq : q.2.1 < δ₂) ↦ by
    have hXq : ∀ s, U.toSurface.frame ((s, q.2) : SurfaceSpace) = X.sheet.frame q := fun s ↦
      (hUX ((s, q.2) : SurfaceSpace) hq).2.trans rfl
    obtain ⟨h3, h4⟩ := hUX q hq
    refine ⟨by rw [hVU]; exact h3, ?_⟩
    by_cases hJ : M.length - η < q.2.1
    swap
    · refine (hzero q (hl₂ _ (show q.2.1 ≤ M.length - η / 2 from ?_))).trans h4
      linarith [not_lt.1 hJ]
    by_cases hqU : q ∈ U.toSurface.carrier
    swap
    · rw [V.frame_eq_zero q (hVU ▸ hqU), X.sheet.frame_eq_zero q fun hqX ↦ hqU (h3.2 hqX)]
    have hqa := (h.isHeightInvariant.mem_iff a q).1 ((h.mem_iff q hJ).1 hqU)
    refine (hline q fun s ↦ ?_).trans h4
    rw [hXq s, ← hXq a, h.frame_eq ((a, q.2) : SurfaceSpace) hqa hJ fun hs ↦ lt_irrefl _ hs.1]
    exact h.isHeightInvariant.frame_eq s ((a, q.2) : SurfaceSpace)
  obtain ⟨U', rfl⟩ := U.exists_toSurface_eq hVU hout ⟨δ₂, hδ₂, hVX⟩
  obtain ⟨S, hS, hSU⟩ := U'.exists_isWhiskerRight_of_agreeOn hlen (ζ := η / 3) (by linarith) hright
  exact ⟨S, U', hS, isEquivalent_of_framingsIsotopic (isCompact_Icc.prod isCompact_Icc) hVU.symm
    hiso, hVU, hSU, _, hiso⟩

end FramedTwoBordism

end CobordismLow

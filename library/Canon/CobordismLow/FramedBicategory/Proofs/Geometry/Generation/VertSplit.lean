import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetLiftRel
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetOps
import Canon.Lemmas.CobordismLow.HeightLevel
import Canon.Lemmas.CobordismLow.VerticalSplit
import Canon.Lemmas.CobordismLow.VerticalComp
import Canon.Other.Proofs.TQFT.Extended.VerticalComp

/-!
# Framed surfaces over vertical composites of oriented surfaces

A framed 2-bordism without boundary points whose oriented 2-bordism is equivalent to a vertical
composite is equivalent to a vertical composite of framed 2-bordisms whose oriented 2-bordisms
are the two given factors.

## Main results

* `CobordismLow.FramedTwoBordism.exists_vertComp_lift`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A cylinder gives a frame the same sign at all heights. -/
theorem hasSign_cylinder_height {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {ε : Type*} [InvolutiveNeg ε] (M : Canon.SignedSubmanifold ε d V) {q : ℝ × V}
    {v : Fin (d + 1) → ℝ × V} {a : ε} (h : M.cylinder.HasSign q v a) (s : ℝ) :
    M.cylinder.HasSign (s, q.2) v a := by
  rw [← M.hasSign_translate_cylinder (s - q.1), Canon.SignedSubmanifold.hasSign_translate]
  simpa using h

namespace FramedTwoBordism

/-- A surface without boundary points over the ends agrees with a sheet where it has no
points. -/
theorem agreeOn_sheet_of_empty {Z : FramedPoints} (hZ : Z.carrier = ∅) {S : FramedSurface}
    {U : Set SurfaceSpace} (hU : ∀ q ∈ U, q ∉ S.carrier) : AgreeOn U S Z.sheet := fun q hq ↦ by
  have hq' : q ∉ Z.sheet.carrier := fun h ↦ by simp [FramedPoints.sheet, hZ] at h
  refine ⟨iff_of_false (hU q hq) hq', ?_⟩
  rw [Z.sheet.frame_eq_zero q hq', S.frame_eq_zero q (hU q hq)]

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- Moving a framed 2-bordism in height. -/
theorem exists_translate (S : FramedTwoBordism M N) (c : ℝ) :
    ∃ S' : FramedTwoBordism M N, S'.toSurface = S.toSurface.translate c 0 := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨R, hr⟩ := S.exists_right
  refine ⟨{
    toSurface := S.toSurface.translate c 0
    isCompact_inter := fun K hK ↦ ?_
    exists_bottom := ⟨a + c, agreeOn_translate_below ha c⟩
    exists_top := ⟨b + c, agreeOn_translate_above hb c⟩
    exists_left := ⟨δ, hδ, agreeOn_translate_sheet (W := {u | u.1 < δ}) hl c⟩
    exists_right := ⟨R, agreeOn_translate_sheet (W := {u | R < u.1}) hr c⟩ }, rfl⟩
  have hg : Continuous fun x : ℝ × ℝ ↦ (x.1 - c, x.2) := by fun_prop
  have h := (S.isCompact_inter _ (hK.image hg)).image
    (continuous_id.add continuous_const : Continuous fun q : SurfaceSpace ↦
      q + (c, ((0 : ℝ), (0 : Ambient))))
  refine h.of_isClosed_subset ?_ fun q hq ↦
    ⟨q - (c, ((0 : ℝ), (0 : Ambient))), ⟨hq.1, ⟨heightTime q, hq.2, ?_⟩⟩, sub_add_cancel _ _⟩
  · obtain ⟨R', hR'⟩ := hK.isBounded.subset_closedBall 0
    convert h.isClosed.inter (hK.isClosed.preimage continuous_heightTime) using 1
    ext q
    constructor
    · exact fun hq ↦ ⟨⟨q - (c, ((0 : ℝ), (0 : Ambient))), ⟨hq.1, heightTime q, hq.2,
        by simp [heightTime]⟩, sub_add_cancel _ _⟩, hq.2⟩
    · rintro ⟨⟨p, ⟨hp, -⟩, rfl⟩, hqK⟩
      exact ⟨by simpa [mem_translate] using hp, hqK⟩
  · simp [heightTime]

/-- A framed 2-bordism without boundary points whose orientation is a cylinder over a band of
heights is equivalent to one which is, over a smaller band, a framed 1-bordism with that curve,
and which has the same orientation. -/
theorem exists_level_oriented (hX : X.carrier = ∅) (hY : Y.carrier = ∅) (S : FramedTwoBordism M N)
    {Q : Canon.MooreBordism X.orientedPoints Y.orientedPoints} {k₁ k₂ : ℝ} (hk : k₁ < k₂)
    (h : Canon.SignedSubmanifold.AgreeOn (betweenHeights k₁ k₂) S.oriented.toSubmanifold
      Q.toSubmanifold.cylinder) :
    ∃ (P : FramedBordism X Y) (S' : FramedTwoBordism M N) (a b : ℝ), P.oriented = Q ∧
      k₁ < a ∧ a < b ∧ b < k₂ ∧ AgreeOn (betweenHeights a b) S'.toSurface P.toSurface ∧
        S.IsEquivalent S' ∧ S'.oriented = S.oriented := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hk
  have hc : c ∈ Ioo k₁ k₂ := ⟨hc₁, hc₂⟩
  have hcar : ∀ q ∈ betweenHeights k₁ k₂, q ∈ S.toSurface.carrier ↔ q.2 ∈ Q.toSubmanifold.carrier :=
    fun q hq ↦ ((h q hq).1).trans ⟨fun h' ↦ h'.2, fun h' ↦ ⟨trivial, h'⟩⟩
  have hp : S.toSurface.IsProductOver k₁ k₂ c := ⟨hc, fun q hq ↦
    (hcar q hq).trans (hcar (c, q.2) hc).symm⟩
  obtain ⟨a', ha₁, ha₂⟩ := exists_between hc₁
  obtain ⟨a, ha'a, hac⟩ := exists_between ha₂
  obtain ⟨b, hcb, hb₂⟩ := exists_between hc₂
  obtain ⟨b', hbb', hb'⟩ := exists_between hb₂
  obtain ⟨β, hβ, hβ1, hβl, hβr, hβ01⟩ := exists_bump (a' := a') (a := a) (b := b) (b' := b')
    ha'a hbb'
  set φ : ℝ → ℝ := fun s ↦ s + β s * (c - s)
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.add (hβ.mul (contDiff_const.sub contDiff_id))
  have hout : ∀ s ∉ Ioo k₁ k₂, φ s = s := fun s hs ↦ by
    rcases le_or_gt s k₁ with h' | h'
    · simp [φ, hβl s (h'.trans ha₁.le)]
    · simp [φ, hβr s (hb'.le.trans (not_lt.1 fun h'' ↦ hs ⟨h', h''⟩))]
  have hin : MapsTo φ (Ioo k₁ k₂) (Ioo k₁ k₂) := fun s hs ↦
    (convex_Ioo k₁ k₂).add_smul_sub_mem hs hc (hβ01 s)
  obtain ⟨δ, hδ, hQl, hQr⟩ := Q.exists_collar
  have hQempty : ∀ q ∈ Q.toSubmanifold.carrier, δ ≤ q.1 ∧ q.1 ≤ Q.length - δ := fun q hq ↦ by
    constructor <;> by_contra hlt
    · have := ((hQl q ⟨not_le.1 hlt, trivial⟩).1.1 hq).2
      rw [X.carrier_orientedPoints, hX] at this
      simp at this
    · have := ((hQr q ⟨not_le.1 hlt, trivial⟩).1.1 hq).2
      rw [Y.carrier_orientedPoints, hY] at this
      simp at this
  have hlev : ∀ q, q ∈ (level hp).carrier ↔ q.2 ∈ Q.toSubmanifold.carrier := fun q ↦
    hcar (c, q.2) hc
  have hsign : ∀ q : SurfaceSpace, q.2 ∈ Q.toSubmanifold.carrier → ∀ s ∈ Ioo k₁ k₂,
      Q.toSubmanifold.cylinder.HasSign q (S.toSurface.frame (s, q.2)) 1 := fun q hq s hs ↦
    hasSign_cylinder_height _ (((h (s, q.2) hs).2 _ _).1
      (hasSign_frame ((hcar (s, q.2) hs).2 hq))) q.1
  let P : FramedBordism X Y :=
    { length := Q.length
      toSurface := level hp
      length_nonneg := Q.length_nonneg
      isHeightInvariant := isHeightInvariant_level hp
      isCompact_slab := by
        convert (isCompact_singleton (x := (0 : ℝ))).prod Q.isCompact_slab using 1
        ext ⟨s, t, u⟩
        exact ⟨fun ⟨h, hs, ht⟩ ↦ ⟨hs, (hlev _).1 h, ht, trivial⟩,
          fun ⟨hs, h, ht, _⟩ ↦ ⟨(hlev _).2 h, hs, ht⟩⟩
      exists_collar := ⟨δ, hδ,
        agreeOn_sheet_of_empty hX fun q hq hqP ↦ (hQempty _ ((hlev q).1 hqP)).1.not_gt hq,
        agreeOn_sheet_of_empty hY fun q hq hqP ↦ (hQempty _ ((hlev q).1 hqP)).2.not_gt hq⟩ }
  have hP : P.oriented = Q := Canon.MooreBordism.ext rfl (eq_of_cylinder_eq
    (P.cylinder_oriented.trans (orientation_eq (Set.ext fun q ↦
      (hlev q).trans ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩)
      fun q hq ↦ hsign q ((hlev q).1 hq) c hc)))
  obtain ⟨δS, hδS, hSX⟩ := S.exists_left
  obtain ⟨R, hSY⟩ := S.exists_right
  obtain ⟨a₀, hM⟩ := S.exists_bottom
  obtain ⟨b₀, hN⟩ := S.exists_top
  have hl : ∀ q ∈ beforeTime δS, q ∉ S.toSurface.carrier := fun q hq h' ↦ by
    have := (hSX q hq).1.1 h'
    simp [FramedPoints.sheet, hX] at this
  have hr : ∀ q ∈ afterTime R, q ∉ S.toSurface.carrier := fun q hq h' ↦ by
    have := (hSY q hq).1.1 h'
    simp [FramedPoints.sheet, hY] at this
  let S' : FramedTwoBordism M N :=
    { toSurface := reheight hp hφ hout hin
      isCompact_inter := S.isCompact_inter
      exists_bottom := ⟨min a₀ k₁, fun q hq ↦ by
        have hq' : q.1 < min a₀ k₁ := hq
        have hφq : φ q.1 = q.1 := hout _ fun h' ↦
          lt_asymm h'.1 (hq'.trans_le (min_le_right _ _))
        have := hM q (hq'.trans_le (min_le_left _ _))
        exact ⟨this.1, by simpa [reheight, hφq] using this.2⟩⟩
      exists_top := ⟨max b₀ k₂, fun q hq ↦ by
        have hq' : max b₀ k₂ < q.1 := hq
        have hφq : φ q.1 = q.1 := hout _ fun h' ↦
          lt_asymm h'.2 ((le_max_right _ _).trans_lt hq')
        have := hN q ((le_max_left _ _).trans_lt hq')
        exact ⟨this.1, by simpa [reheight, hφq] using this.2⟩⟩
      exists_left := ⟨δS, hδS, agreeOn_sheet_of_empty hX hl⟩
      exists_right := ⟨R, agreeOn_sheet_of_empty hY hr⟩ }
  refine ⟨P, S', a, b, hP, ha₁.trans ha'a, hac.trans hcb, hb₂, fun q hq ↦ ?_, ?_, ?_⟩
  · refine ⟨hp.2 q ⟨(ha₁.trans ha'a).trans hq.1, hq.2.trans hb₂⟩, ?_⟩
    change S.toSurface.frame (φ q.1, q.2) = S.toSurface.frame (c, q.2)
    rw [show φ q.1 = c by simp [φ, hβ1 q.1 ⟨hq.1.le, hq.2.le⟩]]
  · refine isEquivalent_reheight hp hφ hout hin (R := max |R| |δS|) fun q hq ht ↦ ?_
    have hno : ∀ s, ((s, q.2) : SurfaceSpace) ∉ S.toSurface.carrier := fun s ↦ by
      rcases lt_or_ge R q.2.1 with h' | h'
      · exact hr (s, q.2) h'
      · refine hl (s, q.2) (show q.2.1 < δS from ?_)
        rcases le_or_gt 0 q.2.1 with h0 | h0
        · rw [abs_of_nonneg h0] at ht
          linarith [le_max_left |R| |δS|, le_abs_self R]
        · linarith
    rw [S.toSurface.frame_eq_zero (c, q.2) (hno c), show q = (q.1, q.2) from rfl,
      S.toSurface.frame_eq_zero _ (hno q.1)]
  · refine Canon.TwoBordism.ext ?_
    change (reheight hp hφ hout hin).orientation = S.toSurface.orientation
    refine orientation_eq rfl fun q hq ↦ ?_
    change S.toSurface.orientation.HasSign q (S.toSurface.frame (φ q.1, q.2)) 1
    by_cases hs : q.1 ∈ Ioo k₁ k₂
    · exact ((h q hs).2 _ _).2 (hsign q ((hcar q hs).1 hq) _ (hin hs))
    · rw [hout _ hs]
      exact hasSign_frame hq

/-- A framed 2-bordism without boundary points whose oriented 2-bordism is equivalent to a vertical
composite is equivalent to a vertical composite with the given oriented factors. -/
theorem exists_vertComp_lift (hX : X.carrier = ∅) (hY : Y.carrier = ∅) (S : FramedTwoBordism M N)
    {Q : Canon.MooreBordism X.orientedPoints Y.orientedPoints}
    {A : Canon.TwoBordism M.oriented Q} {B : Canon.TwoBordism Q N.oriented}
    {U : Canon.TwoBordism M.oriented N.oriented} (hU : Canon.TwoBordism.IsVertComp A B U)
    (h : Canon.TwoBordism.IsEquivalent S.oriented U) :
    ∃ (P : FramedBordism X Y) (A' : FramedTwoBordism M P) (B' : FramedTwoBordism P N)
      (S' : FramedTwoBordism M N), P.oriented = Q ∧ S.IsEquivalent S' ∧ IsVertComp A' B' S' ∧
        A'.oriented.toSubmanifold = A.toSubmanifold ∧
        B'.oriented.toSubmanifold = B.toSubmanifold := by
  obtain ⟨S₁, hS₁, rfl⟩ := S.exists_oriented_eq_rel h
  obtain ⟨c, k₁, k₂, hk, hA, hB, hUA, hUB⟩ := hU
  have hband : Canon.SignedSubmanifold.AgreeOn (betweenHeights k₁ k₂)
      S₁.oriented.toSubmanifold Q.toSubmanifold.cylinder :=
    (hUA.mono fun q hq ↦ hq.2).trans (hA.mono fun q hq ↦ hq.1)
  obtain ⟨P, S₂, a, b, hP, ha, hab, hb, hag, heq, hor⟩ :=
    exists_level_oriented hX hY S₁ hk hband
  subst hP
  obtain ⟨A', B₀, -, hA₁, hA₂, hB₁, hB₂⟩ := S₂.exists_isVertComp_of_agreeOn hab hag
  obtain ⟨B', hB'⟩ := B₀.exists_translate (-c)
  have hB₀ : B'.toSurface.translate c 0 = B₀.toSurface := by
    rw [hB', translate_translate, add_zero, neg_add_cancel, translate_zero]
  have hor' : S₂.toSurface.orientation = S₁.toSurface.orientation :=
    congrArg Canon.TwoBordism.toSubmanifold hor
  have hcyl := P.cylinder_oriented
  refine ⟨P, A', B', S₂, rfl, hS₁.trans heq, ⟨c, a, b, hab, hA₂, ?_, hA₁.symm, ?_⟩, ?_, ?_⟩
  · rw [hB₀]
    exact hB₁
  · rw [hB₀]
    exact hB₂.symm
  · change A'.toSurface.orientation = A.toSubmanifold
    refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
    rcases lt_or_ge q.1 b with hq | hq
    · have h₁ := hA₁.orientation
      rw [hor'] at h₁
      exact ((h₁.mono inter_subset_left).trans (hUA.mono inter_subset_right)) q
        ⟨hq, show q.1 < k₂ from hq.trans hb⟩
    · have h₁ := hA₂.orientation
      rw [← hcyl] at h₁
      exact ((h₁.mono inter_subset_left).trans (hA.mono inter_subset_right).symm) q
        ⟨show a < q.1 from hab.trans_le hq, show k₁ < q.1 from ha.trans (hab.trans_le hq)⟩
  · have e : B₀.toSurface.orientation = B.toSubmanifold.translate c := by
      refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
      rcases lt_or_ge q.1 b with hq | hq
      · have h₁ := hB₁.orientation
        rw [← hcyl] at h₁
        exact ((h₁.mono inter_subset_left).trans (hB.mono inter_subset_right).symm) q
          ⟨hq, show q.1 < k₂ from hq.trans hb⟩
      · have h₁ := hB₂.orientation
        rw [hor'] at h₁
        exact ((h₁.mono inter_subset_left).trans (hUB.mono inter_subset_right)) q
          ⟨show a < q.1 from hab.trans_le hq, show k₁ < q.1 from ha.trans (hab.trans_le hq)⟩
    change B'.toSurface.orientation = B.toSubmanifold
    rw [hB', orientation_translate_height, e, Canon.SignedSubmanifold.translate_translate,
      add_neg_cancel, Canon.SignedSubmanifold.translate_zero]

end FramedTwoBordism

end CobordismLow

import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveFramingIso
import Canon.Lemmas.CobordismLow.Exchange
import Canon.Lemmas.CobordismLow.FramingHomotopy

/-!
# Uniform turnings commute with every 2-cell

Between empty manifolds the surface of a 2-bordism is compact over every interval of heights. So
turning it uniformly between two heights does not depend on the heights up to equivalence, and
turning below it is turning above it.

## Main results

* `CobordismLow.FramedSurface.isEquivalent_rotateFrame`: angles that agree outside a box give
  equivalent surfaces.
* `CobordismLow.FramedBordism.rotationHom_comp`: rotations are natural.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

open FramedSurface

/-- Rotations of one surface by angles which agree outside a compact part of the plane are
equivalent. -/
theorem FramedSurface.isEquivalent_rotateFrame (T : FramedSurface) {θ θ' : SurfaceSpace → ℝ}
    (hθ : ContDiffOn ℝ ∞ θ T.carrier) (hθ' : ContDiffOn ℝ ∞ θ' T.carrier) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (h : ∀ p ∈ T.carrier, heightTime p ∉ K → θ p = θ' p) :
    (T.rotateFrame θ hθ).IsEquivalent (T.rotateFrame θ' hθ') := by
  have hm : ∀ p ∈ (T.rotateFrame θ' hθ').carrier,
      changeMatrix (T.rotateFrame θ' hθ') (T.rotateFrame θ hθ) p = rotation2 (θ p - θ' p) :=
    fun p hp ↦ changeMatrix_eq hp (by
      rw [frame_rotateFrame, frame_rotateFrame, ← recombine_mul2, mul2_rotation2, sub_add_cancel])
  refine isEquivalent_of_framingsIsotopic hK rfl (framingsIsotopic_of_isAngle rfl
    (ψ := fun p ↦ θ p - θ' p) (hθ.continuousOn.sub hθ'.continuousOn) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_) fun p hp hpK ↦ ⟨?_, sub_eq_zero.2 (h p hp hpK)⟩)
  · rw [hm p hp, det2_rotation2]
    exact one_pos
  · rw [hm p hp]
    exact ⟨1, one_pos, by simp [rotation2], by simp [rotation2]⟩
  · rw [frame_rotateFrame, frame_rotateFrame, h p hp hpK]

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- A 2-bordism is equivalent to one which is the cylinder on its source up to any given height. -/
theorem exists_equivalent_above (S : FramedTwoBordism M N) (h : ℝ) :
    ∃ S' : FramedTwoBordism M N, S'.IsEquivalent S ∧
      ∃ a > h, AgreeOn (belowHeight a) S'.toSurface M.toSurface := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨r, hr⟩ := S.exists_right
  set d := max 0 (h + 1 - a)
  let S' : FramedTwoBordism M N :=
    { toSurface := S.toSurface.translate d 0
      isCompact_inter := fun K hK ↦ by
        have hK' : IsCompact ((fun z : ℝ × ℝ ↦ (z.1 - d, z.2)) '' K) := hK.image (by fun_prop)
        convert (S.isCompact_inter _ hK').image
          (continuous_id.add (continuous_const (y := ((d, (0, 0)) : SurfaceSpace)))) using 1
        ext q
        constructor
        · rintro ⟨hq, hqK⟩
          exact ⟨q - (d, (0, 0)), ⟨hq, heightTime q, hqK, by simp [heightTime]⟩,
            sub_add_cancel q _⟩
        · rintro ⟨p, ⟨hp, z, hz, hzp⟩, rfl⟩
          refine ⟨show p + (d, (0, 0)) - (d, (0, 0)) ∈ S.toSurface.carrier by
            rwa [add_sub_cancel_right], ?_⟩
          have e : heightTime (p + ((d, (0, 0)) : SurfaceSpace)) = z := by
            rw [Prod.ext_iff] at hzp ⊢
            simp [heightTime] at hzp ⊢
            constructor <;> linarith [hzp.1, hzp.2]
          exact (congrArg (· ∈ K) e).mpr hz
      exists_bottom := ⟨a + d, agreeOn_translate_below ha d⟩
      exists_top := ⟨b + d, agreeOn_translate_above hb d⟩
      exists_left := ⟨δ, hδ, agreeOn_translate_sheet (W := {x | x.1 < δ}) hl d⟩
      exists_right := ⟨r, agreeOn_translate_sheet (W := {x | r < x.1}) hr d⟩ }
  exact ⟨S', (S.isEquivalent_translate (le_max_left 0 _)).symm, a + d,
    by linarith [le_max_right (0 : ℝ) (h + 1 - a)], agreeOn_translate_below ha d⟩

/-- Between empty manifolds a 2-bordism has no points near and beyond the left and the right
side. -/
theorem exists_sides_empty (S : FramedTwoBordism M N) (hX : X.carrier = ∅) (hY : Y.carrier = ∅) :
    ∃ u v, 0 < u ∧ ∀ q ∈ S.toSurface.carrier, q.2.1 ∈ Icc u v := by
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨r, hr⟩ := S.exists_right
  refine ⟨δ, r, hδ, fun q hq ↦ ⟨not_lt.1 fun h ↦ ?_, not_lt.1 fun h ↦ ?_⟩⟩
  · have h' : q.2.2 ∈ X.carrier := (hl q h).1.1 hq
    simp [hX] at h'
  · have h' : q.2.2 ∈ Y.carrier := (hr q h).1.1 hq
    simp [hY] at h'

end FramedTwoBordism

namespace FramedBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- A uniform turning below a 2-cell equals one above it. -/
theorem rotationHom_comp (hX : X.carrier = ∅) (hY : Y.carrier = ∅) (k : ℤ) (x : M ⟶ N) :
    rotationHom hX hY M k ≫ x = x ≫ rotationHom hX hY N k := by
  obtain ⟨S₀, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨S, hS, a, ha2, ha⟩ := S₀.exists_equivalent_above 2
  rw [← FramedTwoCell.mk_eq_mk_iff.2 hS]
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨u, v, hu, huv⟩ := S.exists_sides_empty hX hY
  set c := max b a + 1
  have hcb : b < c := by linarith [le_max_left b a]
  have hca : a < c := by linarith [le_max_right b a]
  have hθ : ∀ e : ℝ, ContDiff ℝ ∞ fun q : SurfaceSpace ↦ rotationAngle k (q.1 - e, q.2) :=
    fun e ↦ (contDiff_rotationAngle k).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  let U : ℝ → FramedSurface := fun e ↦
    S.toSurface.rotateFrame (fun q ↦ rotationAngle k (q.1 - e, q.2)) (hθ e).contDiffOn
  have hlow : ∀ (e : ℝ) (q : SurfaceSpace), q.1 ≤ e →
      (U e).frame q = S.toSurface.frame q := fun e q hq ↦ by
    simp only [U, frame_rotateFrame]
    rw [rotationAngle_of_nonpos (sub_nonpos.2 hq), rotation2_zero, recombine_one2]
  have hhigh : ∀ (e : ℝ) (q : SurfaceSpace), e + 1 ≤ q.1 →
      (U e).frame q = S.toSurface.frame q := fun e q hq ↦
    frame_rotateFrame_eq _ (hθ e).contDiffOn (n := k)
      (rotationAngle_of_one_le (show 1 ≤ q.1 - e by linarith))
  let V : ∀ e : ℝ, FramedTwoBordism M N := fun e ↦
    { toSurface := U e
      isCompact_inter := fun K hK ↦ S.isCompact_inter K hK
      exists_bottom := ⟨min a e, fun q (hq : q.1 < min a e) ↦
        ⟨(ha q (hq.trans_le (min_le_left _ _))).1,
          (hlow e q (hq.le.trans (min_le_right _ _))).trans
            (ha q (hq.trans_le (min_le_left _ _))).2⟩⟩
      exists_top := ⟨max b (e + 1), fun q (hq : max b (e + 1) < q.1) ↦
        ⟨(hb q ((le_max_left _ _).trans_lt hq)).1,
          (hhigh e q ((le_max_right _ _).trans hq.le)).trans
            (hb q ((le_max_left _ _).trans_lt hq)).2⟩⟩
      exists_left := ⟨u, hu, fun q (hq : q.2.1 < u) ↦ by
        have hc : q ∉ S.toSurface.carrier := fun h ↦ absurd (huv q h).1 (not_le.2 hq)
        have hs : q ∉ X.sheet.carrier := fun h ↦ by
          have h' : q.2.2 ∈ X.carrier := h
          simp [hX] at h'
        exact ⟨iff_of_false hc hs,
          ((U e).frame_eq_zero q hc).trans (X.sheet.frame_eq_zero q hs).symm⟩⟩
      exists_right := ⟨v, fun q (hq : v < q.2.1) ↦ by
        have hc : q ∉ S.toSurface.carrier := fun h ↦ absurd (huv q h).2 (not_le.2 hq)
        have hs : q ∉ Y.sheet.carrier := fun h ↦ by
          have h' : q.2.2 ∈ Y.carrier := h
          simp [hY] at h'
        exact ⟨iff_of_false hc hs,
          ((U e).frame_eq_zero q hc).trans (Y.sheet.frame_eq_zero q hs).symm⟩⟩ }
  have h₁ : (M.rotation hX hY k).IsVertComp S (V 0) := by
    refine ⟨0, 1, 2, one_lt_two, ?_, ?_, ?_, ?_⟩
    · exact agreeOn_turningSurface_self (contDiff_rotationAngle k).contDiffOn fun q hq _ ↦ by
        rw [rotationAngle_of_one_le (le_of_lt hq)]
        exact ⟨k, rfl⟩
    · rw [translate_zero]
      exact ha.mono fun q (hq : q.1 < 2) ↦ show q.1 < a by linarith
    · intro q (hq : q.1 < 2)
      have h := ha q (show q.1 < a by linarith)
      refine ⟨h.1, ?_⟩
      change recombine (rotation2 (rotationAngle k (q.1 - 0, q.2))) (S.toSurface.frame q) = _
      rw [h.2, sub_zero]
      rfl
    · rw [translate_zero]
      exact fun q (hq : 1 < q.1) ↦ ⟨Iff.rfl, hhigh 0 q (by linarith)⟩
  have h₂ : S.IsVertComp (N.rotation hX hY k) (V c) := by
    refine ⟨c, b, c, hcb, hb, ?_, fun q (hq : q.1 < c) ↦ ⟨Iff.rfl, hlow c q hq.le⟩, ?_⟩
    · rw [show (N.rotation hX hY k).toSurface =
        N.turningSurface (rotationAngle k) (contDiff_rotationAngle k).contDiffOn from rfl,
        translate_turningSurface _ (hθ c).contDiffOn]
      exact agreeOn_turningSurface_self _ fun q (hq : q.1 < c) _ ↦ by
        rw [rotationAngle_of_nonpos (show q.1 - c ≤ 0 by linarith)]
        exact isWholeTurn_zero
    · rw [show (N.rotation hX hY k).toSurface =
        N.turningSurface (rotationAngle k) (contDiff_rotationAngle k).contDiffOn from rfl,
        translate_turningSurface _ (hθ c).contDiffOn]
      intro q (hq : b < q.1)
      refine ⟨(hb q hq).1, ?_⟩
      change recombine (rotation2 (rotationAngle k (q.1 - c, q.2))) (S.toSurface.frame q) = _
      rw [(hb q hq).2]
      rfl
  refine (FramedTwoCell.vcomp_mk h₁).trans
    ((FramedTwoCell.mk_eq_mk_iff.2 ?_).trans (FramedTwoCell.vcomp_mk h₂).symm)
  refine S.toSurface.isEquivalent_rotateFrame (hθ 0).contDiffOn (hθ c).contDiffOn
    (K := Icc 0 (c + 1) ×ˢ Icc u v) (isCompact_Icc.prod isCompact_Icc) fun q hq hqK ↦ ?_
  have hs : q.1 ∉ Icc 0 (c + 1) := fun hs ↦ hqK ⟨hs, huv q hq⟩
  rcases lt_or_ge q.1 0 with h | h
  · rw [rotationAngle_of_nonpos (show q.1 - 0 ≤ 0 by linarith),
      rotationAngle_of_nonpos (show q.1 - c ≤ 0 by linarith)]
  · have h' : c + 1 < q.1 := not_le.1 fun h' ↦ hs ⟨h, h'⟩
    rw [rotationAngle_of_one_le (show 1 ≤ q.1 - 0 by linarith),
      rotationAngle_of_one_le (show 1 ≤ q.1 - c by linarith)]

end FramedBordism

end CobordismLow

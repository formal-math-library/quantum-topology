/-
Crossings of tangles are crossings of links.
-/
import Canon.Bridge.Proofs.Skein.Marked.Bridge
import Canon.Bridge.Proofs.Skein.Marked.ColumnPictures
import Canon.Bridge.Proofs.Skein.Marked.PinnedClass
import Canon.Bridge.Proofs.Skein.Marked.SmoothingMove
import Canon.Bridge.Proofs.Skein.Marked.SurgeryCurves
import Canon.Bridge.Proofs.Skein.Marked.TriplePinning

/-!
# Crossings of tangles are crossings of links

A Kauffman triple of links of a marked surface is pinned over the dual points in its column.  The
crossing is then the axis of a good link which is the standard crossing in the ball of the column,
and the smoothings, moved to the profile of the standard smoothings, are the axes of the links
obtained by surgery in the ball: these three links are a skein triple.

## Main results

* `Skein.MarkedBridge.exists_isSkeinTriple_of_kauffmanTriple`.
-/

noncomputable section

open Set Function Canon Canon.Skein
open Skein.OtherBridge (smoothingCores)
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- An exact strip is a strand of a crossing. -/
theorem IsExactStrip.crossStrip {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsExactStrip c a φ σ) :
    IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ := by
  obtain ⟨t₀, v, e, hv, he, h⟩ := h
  have hI : Icc (-3 : ℝ) 3 ⊆ Icc (-(7 / 2)) (7 / 2) := Icc_subset_Icc (by norm_num) (by norm_num)
  exact h.imp (fun ⟨i, hi⟩ => ⟨i, t₀, v, e, hv, he, fun t ht s hs => hi t (hI ht) s hs⟩)
    fun ⟨j, hj⟩ => ⟨j, t₀, v, e, hv, he, fun t ht s hs =>
      ⟨(hj t (hI ht) s hs).1.1.le, (hj t (hI ht) s hs).1.2.le, (hj t (hI ht) s hs).2⟩⟩

/-- A link with good bands along curves corresponds to the tangles isotopic to the lowered
curves. -/
theorem correspondsTo_of_isAxis {hB : IsDual S B}
    {e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ} (he : IsAxisCorrespondence hB e)
    {T : MarkedCurves S.carrier B} {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ}
    {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ} {L : MarkedLink (𝓡∂ 2) B}
    (hg : IsGoodParam B c a) (hax : IsAxis B c a T.loop T.arc) (hL : L.1 = bandSystemSet c a)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α)
    (hiso : (T.toTangle hB).IsIsotopic α) : CorrespondsTo e L α :=
  ⟨hα, by
    rw [he T c a L hg hax hL, MulOpposite.unop_op]
    exact (coe_lowerClass_mk hB T).trans (Quotient.sound hiso)⟩

variable [T2Space S.carrier] [CompactSpace S.carrier]

/-- **A Kauffman triple of links gives a skein triple** of links which correspond to it. -/
theorem exists_isSkeinTriple_of_kauffmanTriple (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
    (ho : S.orientation = o.toOther) (hB : IsDual S B)
    {e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ} (he : IsAxisCorrespondence hB e)
    {α αA αB : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α) (hA : S.IsLink αA)
    (hB' : S.IsLink αB) (h : IsStatedKauffmanTriple S.puncturedOrientation α αA αB) :
    ∃ Lp L0 Li, CorrespondsTo e Lp α ∧ CorrespondsTo e L0 αA ∧ CorrespondsTo e Li αB ∧
      MarkedLink.IsSkeinTriple o Lp L0 Li := by
  obtain ⟨β, βA, βB, ⟨iα, lα, eα⟩, ⟨iA, lA, eA⟩, ⟨iB, lB, eB⟩, ψ, c, r, K, E, hψ, hK, k0, k1,
    k2⟩ := exists_endsOver_kauffmanTriple hB hα hA hB' h
  have hψ' : IsPositivePlaneChart (o.toOther.restrict S.punctured) ψ := by
    rw [← ho]
    exact hψ
  set φ := columnChart ψ c r ∘ cubeMap (1 / 4)
  obtain ⟨hball, hemb, -⟩ := isOrientedBall_columnBall o hψ' hK.1 hK.2.1 hK.2.2.1
  obtain ⟨loop, arc, cb, ab, hg, hT, hstep, hrl, hra, hmid, -, hov, hun, hset⟩ :=
    exists_exactStrips_column o hB hψ' hK k0 eα
  set T : MarkedCurves S.carrier B := ⟨β.numLoops, β.numArcs, loop, arc, hT.1⟩
  have hTs : T.support = (fun z => raisePoint (inclPoint z)) '' β.support := by
    rw [← support_curvesOf hB β eα]
    exact congrArg₂ (· ∪ ·) (iUnion_congr hrl) (iUnion_congr hra)
  let Lp : MarkedLink (𝓡∂ 2) B := ⟨bandSystemSet cb ab, _, _, cb, ab, hg.1, rfl⟩
  have hp : CorrespondsTo e Lp α := by
    refine correspondsTo_of_isAxis he (T := T) hg hT rfl hα ?_
    exact ((Relation.EqvGen.rel _ _ (hstep.toTangle hB)).symm _ _).trans _ _ _
      ((Relation.EqvGen.rel _ _ (isotopyStep_toTangle_curvesOf hB β eα lα.1)).trans _ _ _
        (iα.symm _ _))
  -- a smoothing by surgery in the ball
  have key : ∀ (κ : ℝ), (κ = 1 ∨ κ = -1) → ∀ {σ γ : Canon.Skein.StatedTangle S.punctured},
      S.IsLink σ → σ.IsIsotopic γ → S.IsLink γ → EndsOver S B γ →
      AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E (profileModel κ bendExcess 0)
        ∅ γ →
      ∃ L : MarkedLink (𝓡∂ 2) B, CorrespondsTo e L σ ∧
        L.1 ∩ φ '' standardBall =
          φ '' ((if κ = 1 then zeroSmoothing else inftySmoothing) ∩ standardBall) ∧
        Lp.1 \ φ '' standardBall = L.1 \ φ '' standardBall := by
    intro κ hκ σ γ hσ hσγ hγ eγ hM
    have hQ := isProfile_cube (k := 1 / 4) (by norm_num) (by norm_num)
    obtain ⟨δ, hδ, eδ, -⟩ := exists_smoothingMove hψ.isPlaneChartMap hK hκ isProfile_bendExcess hQ
      hM eγ
    have hiso : γ.IsIsotopic δ :=
      isIsotopic_of_profiles hψ.isPlaneChartMap hK hκ isProfile_bendExcess hQ hM hδ
    have hδl : S.IsLink δ := hγ.of_isIsotopic hiso
    have hT' := support_curvesOf hB δ eδ
    have hX := isBallCrossing_of_orientedBall hball hemb hg hov.crossStrip hun.crossStrip hset
    obtain ⟨c', a', hg', hax', -, hset'⟩ :=
      hX.exists_surgery o (T := T) (T' := curvesOf hB δ eδ) hg hT hmid hκ
      (by
        rw [hTs, hT']
        exact Subset.antisymm
          (fun y hy => ⟨support_outside_ball_eq hK.1 hK.2.1 hK.2.2.1 k0 hδ
            isAxialOutside_crossingModel
            (isAxialOutside_profileModel hκ (by norm_num) (by norm_num)) hy, hy.2⟩)
          fun y hy => ⟨support_outside_ball_eq hK.1 hK.2.1 hK.2.2.1 hδ k0
            (isAxialOutside_profileModel hκ (by norm_num) (by norm_num))
            isAxialOutside_crossingModel hy, hy.2⟩)
      (fun p hp => by
        rw [hT', exists_proj_eq_columnBall_iff hψ.isPlaneChartMap hK hδ hp,
          squeeze_cubeMap_mem_profileModel_iff])
      (fun y hy p hp e => exists_vector_eq_columnBall o hψ' hK hδ (hT'.subset hy) hp e)
    refine ⟨⟨bandSystemSet c' a', _, _, c', a', hg'.1, rfl⟩,
      correspondsTo_of_isAxis he hg' hax' rfl hσ ?_, ?_, ?_⟩
    · exact (Relation.EqvGen.rel _ _ (isotopyStep_toTangle_curvesOf hB δ eδ hδl.1)).trans _ _ _
        ((hiso.symm _ _).trans _ _ _ (hσγ.symm _ _))
    · show bandSystemSet c' a' ∩ _ = _
      rw [hset', union_inter_distrib_right, sdiff_inter_self, empty_union,
        inter_eq_left.2 (image_mono inter_subset_right)]
    · show bandSystemSet cb ab \ _ = bandSystemSet c' a' \ _
      rw [hset', union_sdiff_distrib, sdiff_idem,
        sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  have hA' := key 1 (.inl rfl) hA iA lA eA (by
    rw [← smoothingModel_eq_profileModel, ← OtherBridge.smoothingModelA_eq]; exact k1)
  have hB'' := key (-1) (.inr rfl) hB' iB lB eB (by
    rw [← smoothingModel_eq_profileModel, ← OtherBridge.smoothingModelB_eq]; exact k2)
  obtain ⟨L0, h0, s0, d0⟩ := hA'
  obtain ⟨Li, hi, si, di⟩ := hB''
  rw [if_pos rfl] at s0
  rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)] at si
  exact ⟨Lp, L0, Li, hp, h0, hi, φ, hball, ⟨_, _, cb, ab, hg.1, rfl, hov.crossStrip,
    hun.crossStrip⟩, hset, s0, si, d0, di⟩

end Skein.MarkedBridge

/-
Shifted lifts of crossingless diagrams, carried from a model to the surface.
-/
import Canon.Bridge.Proofs.Export.Skein.BoundaryOrder
import Canon.Bridge.Proofs.Export.Skein.SlidShift
import Canon.Export.Skein.PlusStated
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Export.Skein.MulticurveHomotopy
import Canon.Lemmas.Export.Skein.TangleTransport
import Canon.Lemmas.Export.Skein.VerticalLift
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftOrder

/-!
# Shifted lifts of crossingless diagrams

A crossingless diagram on a model of a marked surface, slid off the marked points and lifted at
heights in positive order, gives on the punctured surface a plus-stated, positively ordered
vertical lift of its shifted curves.

## Main results

* `Export.exists_diffeomorph_punctured`: the diffeomorphism of the punctured surfaces.
* `Export.exists_plusLift_slide`: the vertical lift over the slid curves.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Canon.Skein Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes
open _root_.Skein.HomotopicMulticurves (MarkedCurve.domain)

variable {M : Canon.MarkedSurface} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}
  {oS : _root_.Manifold.Orientation (𝓡∂ 2) S} {oU : _root_.Manifold.Orientation (𝓡∂ 2) U}

/-- An orientation-preserving diffeomorphism of surfaces that carries the punctured model onto
the punctured surface restricts to an orientation-preserving diffeomorphism of them. -/
theorem exists_diffeomorph_punctured (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hΦ : (_root_.Manifold.Orientation.ofOther M.orientation).Preserves oS Φ)
    (hU : Φ '' (M.punctured : Set M.carrier) = U) (hoU : oU.Preserves oS Subtype.val) :
    ∃ ψ : M.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U, (∀ x, (ψ x : S) = Φ x) ∧
      ((_root_.Manifold.Orientation.ofOther M.orientation).restrictOpens M.punctured).Preserves
        oU ψ := by
  obtain ⟨ψ, hψ⟩ := _root_.Manifold.exists_diffeomorph_opens (V := M.punctured) (U := U)
    (fun x _ => Φ.isLocalDiffeomorph x) Φ.injective.injOn hU
  refine ⟨ψ, hψ, ?_⟩
  rw [_root_.Manifold.Orientation.eq_restrictOpens_of_preserves hoU]
  exact _root_.Manifold.Orientation.preserves_restrictOpens_of_comp hψ
    (fun v => ψ.mdifferentiable (by simp) v) (fun x _ => Φ.mdifferentiable (by simp) x)
    fun x _ => hΦ x

/-- **The shifted lift.**  The slid curves of a crossingless diagram of a model, at heights in
positive order, lift to a plus-stated positively ordered tangle of vertical bands over curves
with values `Φ` of the slid curves. -/
theorem exists_plusLift_slide (B : ShiftBoxes M)
    (hb : ∀ x ∈ M.boundary, ∃ p ∈ M.marked, p ∈ connectedComponentIn M.boundary x)
    (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hΦ : (_root_.Manifold.Orientation.ofOther M.orientation).Preserves oS Φ)
    (hU : Φ '' (M.punctured : Set M.carrier) = U) (hoU : oU.Preserves oS Subtype.val)
    (D : CurveDiagram M) (hD : D.IsCrossingless) {h : Fin hD.flatLink.numCurves → ℝ → ℝ}
    (H : IsShiftHeight B hD.flatLink h) (loop : Fin D.numCurves → Bool)
    (hloop : ∀ i, loop i = !D.isArc i) (y : Fin D.numCurves → ℝ → U)
    (hy : ∀ i, ∀ t ∈ MarkedCurve.domain (loop i), (y i t : S) = Φ (B.slidePunctured D i t))
    (hper : ∀ i, loop i = true → Periodic (y i) 1) :
    ∃ T' : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) U,
      Export.IsVerticalLift T' loop y ∧ IsPlusStated T' ∧ T'.IsPositivelyOrdered oU ∧
      (∃ ρ : ℝ, 0 < ρ ∧ T'.1.1 = ⋃ i, _root_.Skein.verticalBand (y i) (fun t => squash (h i t)) ρ ''
        (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1)) ∧
      Prod.fst '' T'.1.1 = ⋃ i, y i '' MarkedCurve.domain (loop i) := by
  set α := B.shiftTangle hD.flatLink h H.toIsLinkHeight
  obtain ⟨ψ, hψ, hψo⟩ := exists_diffeomorph_punctured Φ hΦ hU hoU
  have hemb : α.IsEmbeddedDiagram :=
    B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD H.toIsLinkHeight
  obtain ⟨T₀, hT₀⟩ := exists_diagramLift hemb
  have hord : _root_.Skein.StatedTangle.IsPositivelyOrdered
      ((_root_.Manifold.Orientation.ofOther M.orientation).restrictOpens M.punctured) T₀ :=
    isPositivelyOrdered_of_isDiagramLift hb _
      (_root_.Manifold.Orientation.restrictOpens_preserves _ _)
      (B.isPositivelyOrdered_shiftTangle hb H) hT₀
  obtain ⟨T', hT'⟩ := exists_tangleImage_diffeomorph ψ hψo T₀
  have hdom : ∀ i, MarkedCurve.domain (loop i) = paramDomain (D.isArc i) := fun i => by
    rw [hloop]
    cases D.isArc i <;> rfl
  have hy' : ∀ i, ∀ t ∈ paramDomain (D.isArc i), y i t = ψ (B.slidePunctured D i t) :=
    fun i t ht => Subtype.ext ((hy i t (hdom i ▸ ht)).trans (hψ _).symm)
  obtain ⟨ρ, hρ, hp, rfl⟩ := hT₀
  -- the bands over the slid curves
  have hband : T'.1.1 = ⋃ i : Fin D.numCurves,
      _root_.Skein.verticalBand (y i) (fun t => squash (h i t)) ρ ''
        (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1) := by
    rw [hT']
    ext z
    constructor
    · rintro ⟨p, ⟨j, s, r, hr, rfl⟩ | hp', rfl⟩
      · set i := loopOf hD.flatLink j
        have hs : s ∈ paramDomain (D.isArc i) := by
          rw [show D.isArc i = false from loopOf_isArc hD.flatLink j]
          trivial
        exact mem_iUnion.2 ⟨i, (s, r), ⟨(hdom i).symm ▸ hs, abs_le.1 hr⟩,
          Prod.ext (hy' i s hs) rfl⟩
      · obtain ⟨j, ⟨s, r⟩, ⟨hs, hr⟩, rfl⟩ := mem_iUnion.1 hp'
        set i := arcOf hD.flatLink j
        have hs' : s ∈ paramDomain (D.isArc i) := by
          rw [show D.isArc i = true from arcOf_isArc hD.flatLink j]
          exact hs
        exact mem_iUnion.2 ⟨i, (s, r), ⟨(hdom i).symm ▸ hs', hr⟩, Prod.ext (hy' i s hs') rfl⟩
    · intro hz
      obtain ⟨i, ⟨s, r⟩, ⟨hs, hr⟩, rfl⟩ := mem_iUnion.1 hz
      rw [hdom] at hs
      refine ⟨(B.slidePunctured D i s, squash (h i s) + ρ * r), ?_,
        Prod.ext (hy' i s hs).symm rfl⟩
      cases hi : D.isArc i
      · refine .inl ⟨Fintype.equivFin (LoopIndex hD.flatLink) ⟨i, hi⟩, s, r, abs_le.2 hr, ?_⟩
        exact congrArg (fun k => ((B.slidePunctured D k s, squash (h k s) + ρ * r) :
            M.punctured × ℝ)) (show loopOf hD.flatLink
          (Fintype.equivFin (LoopIndex hD.flatLink) ⟨i, hi⟩) = i from
            congrArg Subtype.val (Equiv.symm_apply_apply _ _))
      · rw [hi] at hs
        refine .inr (mem_iUnion.2
          ⟨Fintype.equivFin (ArcIndex hD.flatLink) ⟨i, hi⟩, (s, r), ⟨hs, hr⟩, ?_⟩)
        exact congrArg (fun k => ((B.slidePunctured D k s, squash (h k s) + ρ * r) :
            M.punctured × ℝ)) (show arcOf hD.flatLink
          (Fintype.equivFin (ArcIndex hD.flatLink) ⟨i, hi⟩) = i from
            congrArg Subtype.val (Equiv.symm_apply_apply _ _))
  refine ⟨T', Export.isVerticalLift_of_crossingless (fun i => ⟨?_, fun t ht => ?_, hper i⟩)
    (fun i s hs j t ht e => ?_) (η := fun i t => squash (h i t)) hρ
    (fun i => ⟨?_, fun hl t => ?_⟩) hband, ?_,
    isPositivelyOrdered_of_tangleImage ψ (hψo.of_inverse (fun z => ψ.apply_symm_apply z)
      (ψ.mdifferentiable (by simp)) (ψ.symm.mdifferentiable (by simp))) hord hT', ⟨ρ, hρ, hband⟩,
    ?_⟩
  · rw [hdom]
    exact (ψ.contMDiff.comp_contMDiffOn
      ((B.isProperCurveFamily_slidePunctured hD).contMDiffOn i)).congr (hy' i)
  · rw [hdom] at ht ⊢
    have hud : UniqueDiffWithinAt ℝ (paramDomain (D.isArc i)) t :=
      hdom i ▸ uniqueDiffOn_domain (loop i) t (hdom i ▸ ht)
    have hsd : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (B.slidePunctured D i)
        (paramDomain (D.isArc i)) t :=
      ((B.isProperCurveFamily_slidePunctured hD).contMDiffOn i t ht).mdifferentiableWithinAt
        (by simp)
    rw [mfderivWithin_congr (fun r hr => hy' i r hr) (hy' i t ht),
      show (fun r => ψ (B.slidePunctured D i r)) = ψ ∘ B.slidePunctured D i from rfl,
      mfderiv_comp_mfderivWithin t (ψ.mdifferentiable (by simp) _) hsd hud.uniqueMDiffWithinAt]
    intro h0
    refine (B.isProperCurveFamily_slidePunctured hD).velocity_ne_zero i t ht ?_
    have hv : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (B.slidePunctured D i) (paramDomain (D.isArc i)) t
        (1 : ℝ) = 0 :=
      (ψ.mfderivToContinuousLinearEquiv (by simp) _).injective
        ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
    rw [curveVelocityWithin, show (fun u => (B.slidePunctured D i u : M.carrier)) =
        Subtype.val ∘ B.slidePunctured D i from rfl,
      mfderiv_comp_mfderivWithin t
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hsd
        hud.uniqueMDiffWithinAt]
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) Subtype.val (B.slidePunctured D i t)) hv).trans
      (map_zero _)
  · rw [hdom] at hs ht
    rw [hy' i s hs, hy' j t ht] at e
    obtain ⟨hij, hk, harc⟩ := (B.isProperCurveFamily_slidePunctured hD).meet i j s hs t ht
      (ψ.injective e)
    refine ⟨hij, ?_⟩
    cases hi : D.isArc i
    · exact Or.inr ⟨by simp [hloop, hi], hk⟩
    · exact Or.inl (harc hi).symm
  · rw [hdom]
    exact contDiff_squash.comp_contDiffOn (H.toIsLinkHeight.contDiffOn i)
  · exact congrArg squash (H.toIsLinkHeight.periodic i
      (show D.isArc i = false by simpa [hloop] using hl) t)
  · show T'.1.2 (-1) = ∅
    rw [hT']
    refine image_eq_empty.2 (eq_empty_of_forall_notMem ?_)
    rintro p ⟨j, s, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> exact absurd e (by decide : (1 : ℤˣ) ≠ -1)
  · rw [hband, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image, Set.ext_iff]
    exact fun z => ⟨fun ⟨p, hp, e⟩ => ⟨p.1, hp.1, e⟩,
      fun ⟨t, ht, e⟩ => ⟨(t, 0), ⟨ht, by norm_num⟩, e⟩⟩

end Export

end

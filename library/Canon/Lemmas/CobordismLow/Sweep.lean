import Canon.Lemmas.CobordismLow.FreshCoordinates
import Canon.Lemmas.CobordismLow.Immersion
import Canon.CobordismLow.Framed.Relabelling

/-!
# Moving a framed surface between two positions

A map of a surface that keeps height and time is given by the position of each point. Two such
maps, each an embedding that carries the framing, are joined through fresh coordinates of `ℓ²`
by coefficients that depend on height and time; the result is again a framed surface, with the
framing pushed forward. It is the track of a motion of the points over the plane.

## Main definitions

* `CobordismLow.sweepPosition`: the interpolated positions.

## Main results

* `CobordismLow.FramedSurface.exists_sweep`: the interpolated framed surface.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A position map is smooth where the positions are. -/
theorem contDiffOn_overPlane {P : SurfaceSpace → Ambient} {s : Set SurfaceSpace}
    (h : ContDiffOn ℝ ∞ P s) : ContDiffOn ℝ ∞ (overPlane P) s :=
  contDiff_fst.contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk h)

/-- The positions of a smooth position map are smooth. -/
theorem contDiffOn_of_overPlane {P : SurfaceSpace → Ambient} {s : Set SurfaceSpace}
    (h : ContDiffOn ℝ ∞ (overPlane P) s) : ContDiffOn ℝ ∞ P s :=
  (contDiff_snd.comp contDiff_snd).comp_contDiffOn h

/-- The differential of a position map on tangent vectors. -/
theorem fderivWithin_overPlane {P : SurfaceSpace → Ambient} {s : Set SurfaceSpace}
    {p v : SurfaceSpace} (h : DifferentiableWithinAt ℝ P s p)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s p)) :
    fderivWithin ℝ (overPlane P) s p v = (v.1, (v.2.1, fderivWithin ℝ P s p v)) := by
  have hd : HasFDerivWithinAt (overPlane P)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
        (((ContinuousLinearMap.fst ℝ ℝ Ambient).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).prod (fderivWithin ℝ P s p))) s p :=
    hasFDerivWithinAt_fst.prodMk
      ((((ContinuousLinearMap.fst ℝ ℝ Ambient).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).hasFDerivWithinAt).prodMk h.hasFDerivWithinAt)
  rw [fderivWithin_apply_of_mem_span hd hv]
  rfl

/-- The interpolated positions: `P₀` and `P₁` joined with coefficients read at height and time. -/
def sweepPosition (α a : ℝ × ℝ → ℝ) (P₀ P₁ : SurfaceSpace → Ambient) (q : SurfaceSpace) :
    Ambient :=
  interpolate (α (heightTime q)) (a (heightTime q)) (P₀ q) (P₁ q)

/-- Interpolated positions are smooth. -/
theorem contDiffOn_sweepPosition {α a : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (ha : ContDiff ℝ ∞ a)
    {P₀ P₁ : SurfaceSpace → Ambient} {s : Set SurfaceSpace} (h₀ : ContDiffOn ℝ ∞ P₀ s)
    (h₁ : ContDiffOn ℝ ∞ P₁ s) : ContDiffOn ℝ ∞ (sweepPosition α a P₀ P₁) s := by
  have hπ : ContDiff ℝ ∞ heightTime := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hα' := (hα.comp hπ).contDiffOn (s := s)
  have ha' := (ha.comp hπ).contDiffOn (s := s)
  unfold sweepPosition interpolate
  exact ((contDiffOn_const.sub hα').smul (((contDiffOn_const.sub ha').smul h₀).add
    (ha'.smul h₁))).add (hα'.smul (((contDiffOn_const.sub ha').smul
      (oddCopy.toContinuousLinearMap.contDiff.comp_contDiffOn h₀)).add
        (ha'.smul (evenCopy.toContinuousLinearMap.contDiff.comp_contDiffOn h₁))))

/-- Along a tangent vector that keeps height and time the interpolation moves linearly. -/
theorem fderivWithin_sweepPosition {α a : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (ha : ContDiff ℝ ∞ a)
    {P₀ P₁ : SurfaceSpace → Ambient} {s : Set SurfaceSpace} {p v : SurfaceSpace}
    (h₀ : DifferentiableWithinAt ℝ P₀ s p) (h₁ : DifferentiableWithinAt ℝ P₁ s p)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s p)) (hv0 : heightTime v = 0) :
    fderivWithin ℝ (sweepPosition α a P₀ P₁) s p v =
      interpolate (α (heightTime p)) (a (heightTime p)) (fderivWithin ℝ P₀ s p v)
        (fderivWithin ℝ P₁ s p v) := by
  set π : SurfaceSpace →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))
  have hπv : π v = 0 := hv0
  have hA : HasFDerivWithinAt (fun q ↦ α (heightTime q))
      ((fderiv ℝ α (heightTime p)).comp π) s p :=
    ((hα.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasFDerivWithinAt p
      π.hasFDerivWithinAt
  have hB : HasFDerivWithinAt (fun q ↦ a (heightTime q))
      ((fderiv ℝ a (heightTime p)).comp π) s p :=
    ((ha.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasFDerivWithinAt p
      π.hasFDerivWithinAt
  have hP := h₀.hasFDerivWithinAt
  have hQ := h₁.hasFDerivWithinAt
  have hL := oddCopy.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt p hP
  have hR := evenCopy.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt p hQ
  have h := ((((hasFDerivWithinAt_const (1 : ℝ) p s).sub hA).smul
    ((((hasFDerivWithinAt_const (1 : ℝ) p s).sub hB).smul hP).add (hB.smul hQ))).add
      (hA.smul ((((hasFDerivWithinAt_const (1 : ℝ) p s).sub hB).smul hL).add (hB.smul hR))))
  refine (fderivWithin_apply_of_mem_span (f := sweepPosition α a P₀ P₁) h hv).trans ?_
  simp [interpolate, hπv]

namespace FramedSurface

variable {S T₀ T₁ : FramedSurface} {P₀ P₁ : SurfaceSpace → Ambient}

/-- An embedding that keeps height and time and carries the framing moves no tangent vector
without height and time to zero. -/
theorem eq_zero_of_fderivWithin_position (h : IsFramedMap (overPlane P₀) S T₀)
    {p v : SurfaceSpace} (hp : p ∈ S.carrier)
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) (hv0 : heightTime v = 0)
    (hd : fderivWithin ℝ P₀ S.carrier p v = 0) : v = 0 := by
  refine h.injOn_fderivWithin hp hv (Submodule.zero_mem _) ?_
  rw [fderivWithin_overPlane
    ((contDiffOn_of_overPlane h.contDiffOn p hp).differentiableWithinAt (by simp)) hv, hd,
    map_zero]
  simp only [heightTime, Prod.mk_eq_zero] at hv0
  rw [hv0.1, hv0.2]
  rfl

/-- A framed embedding of a surface which keeps height and time and smooth positions which embed
it where they are used are joined by the interpolation to a framed surface, if at each point the
interpolation is at an end, inside the fresh coordinates, or between equal positions. -/
theorem exists_sweep_of_injOn {α a : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (ha : ContDiff ℝ ∞ a)
    (hS : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K))
    (h₀ : IsFramedMap (overPlane P₀) S T₀) (i₀ : InjOn (overPlane P₀) S.carrier)
    (hd₁ : ContDiffOn ℝ ∞ P₁ S.carrier)
    (i₁ : InjOn (overPlane P₁) {p | p ∈ S.carrier ∧ a (heightTime p) ≠ 0})
    (v₁ : ∀ p ∈ S.carrier, a (heightTime p) ≠ 0 →
      ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p), heightTime w = 0 →
        fderivWithin ℝ P₁ S.carrier p w = 0 → w = 0)
    (hcase : ∀ p ∈ S.carrier, a (heightTime p) = 0 ∨ a (heightTime p) = 1 ∨
      α (heightTime p) = 1 ∨ P₁ =ᶠ[𝓝[S.carrier] p] P₀) :
    ∃ (T : FramedSurface) (g : SurfaceSpace → SurfaceSpace),
      T.carrier = overPlane (sweepPosition α a P₀ P₁) '' S.carrier ∧
        IsFramedMap (overPlane (sweepPosition α a P₀ P₁)) S T ∧ IsFramedMap g T S ∧
        InvOn g (overPlane (sweepPosition α a P₀ P₁)) S.carrier T.carrier ∧
        (∀ q ∈ T.carrier, heightTime (g q) = heightTime q) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (T.carrier ∩ heightTime ⁻¹' K) := by
  set P := sweepPosition α a P₀ P₁ with hP
  set f := overPlane P with hf
  have hd₀ := contDiffOn_of_overPlane h₀.contDiffOn
  have hfs : ContDiffOn ℝ ∞ f S.carrier :=
    contDiffOn_overPlane (contDiffOn_sweepPosition hα ha hd₀ hd₁)
  have hinj : InjOn f S.carrier := by
    intro p hp q hq he
    have hz : heightTime p = heightTime q := (congrArg heightTime he :)
    have hU : interpolate (α (heightTime p)) (a (heightTime p))
        (P₀ p - P₀ q) (P₁ p - P₁ q) = 0 := by
      have e : P p = P q := congrArg (fun x : SurfaceSpace ↦ x.2.2) he
      simp only [hP, sweepPosition, ← hz] at e
      rw [interpolate_sub, e, sub_self]
    have hc : a (heightTime p) = 0 ∨ a (heightTime p) = 1 ∨ α (heightTime p) = 1 ∨
        P₁ p - P₁ q = P₀ p - P₀ q := by
      rcases hcase p hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      rcases hcase q hq with k | k | k | k
      · exact Or.inl (hz ▸ k)
      · exact Or.inr (Or.inl (hz ▸ k))
      · exact Or.inr (Or.inr (Or.inl (hz ▸ k)))
      · exact Or.inr (Or.inr (Or.inr (by
          rw [h.self_of_nhdsWithin hp, k.self_of_nhdsWithin hq])))
    have hpair : ∀ Q : SurfaceSpace → Ambient, Q p = Q q → overPlane Q p = overPlane Q q :=
      fun Q e ↦ Prod.ext (congrArg Prod.fst hz :) (Prod.ext (congrArg Prod.snd hz :) e)
    rcases eq_or_ne (a (heightTime p)) 0 with h0 | h0
    · rw [h0] at hU
      exact i₀ hp hq (hpair _ (sub_eq_zero.1 (eq_zero_of_interpolate_zero hU)))
    rcases eq_zero_or_eq_zero_of_interpolate hU hc with h | h
    · exact i₀ hp hq (hpair _ (sub_eq_zero.1 h))
    · exact i₁ ⟨hp, h0⟩ ⟨hq, hz ▸ h0⟩ (hpair _ (sub_eq_zero.1 h))
  set g := Function.invFunOn f S.carrier
  have hgf : LeftInvOn g f S.carrier := hinj.leftInvOn_invFunOn
  have hgπ : ∀ q ∈ f '' S.carrier, g q ∈ S.carrier ∧ heightTime (g q) = heightTime q := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgf hp]
    exact ⟨hp, rfl⟩
  have hgc : ContinuousOn g (f '' S.carrier) := by
    refine continuousOn_of_leftInvOn_of_isCompact hfs.continuousOn hinj
      (fun q hq ↦ (hgπ q hq).1) ?_ fun q _ ↦ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [hgf hp]
    · refine ⟨S.carrier ∩ heightTime ⁻¹' Metric.closedBall (heightTime q) 1, inter_subset_left,
        hS _ (isCompact_closedBall _ _), ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_heightTime.continuousAt.preimage_mem_nhds
          (Metric.closedBall_mem_nhds (heightTime q) one_pos))] with y hy hyb
      exact ⟨(hgπ y hy).1, show heightTime (g y) ∈ Metric.closedBall (heightTime q) 1 by
        rw [(hgπ y hy).2]; exact hyb⟩
  have hdd : ∀ p ∈ S.carrier, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p),
      fderivWithin ℝ f S.carrier p w = 0 → w = 0 := by
    intro p hp w hw hD
    rw [hf, fderivWithin_overPlane
      ((contDiffOn_of_overPlane hfs p hp).differentiableWithinAt (by simp)) hw] at hD
    simp only [Prod.mk_eq_zero] at hD
    obtain ⟨h1, h2, h3⟩ := hD
    have hw0 : heightTime w = 0 := Prod.ext h1 h2
    rw [hP, fderivWithin_sweepPosition hα ha ((hd₀ p hp).differentiableWithinAt (by simp))
      ((hd₁ p hp).differentiableWithinAt (by simp)) hw hw0] at h3
    rcases eq_or_ne (a (heightTime p)) 0 with h0 | h0
    · rw [h0] at h3
      exact eq_zero_of_fderivWithin_position h₀ hp hw hw0 (eq_zero_of_interpolate_zero h3)
    rcases eq_zero_or_eq_zero_of_interpolate h3 ((hcase p hp).imp id (Or.imp id (Or.imp id
      fun h ↦ by rw [h.fderivWithin_eq (h.self_of_nhdsWithin hp)]))) with h | h
    · exact eq_zero_of_fderivWithin_position h₀ hp hw hw0 h
    · exact v₁ p hp h0 w hw hw0 h
  obtain ⟨T, hT, hfT, hgT⟩ := exists_image hfs hdd hgf hgc
  refine ⟨T, g, hT, hfT, hgT, ⟨hgf, ?_⟩, fun q hq ↦ (hgπ q (hT ▸ hq)).2, fun K hK ↦ ?_⟩
  · rw [hT]
    rintro _ ⟨p, hp, rfl⟩
    rw [hgf hp]
  · have : T.carrier ∩ heightTime ⁻¹' K = f '' (S.carrier ∩ heightTime ⁻¹' K) := by
      rw [hT]
      exact (image_inter_preimage f S.carrier _).symm
    rw [this]
    exact (hS K hK).image_of_continuousOn (hfs.continuousOn.mono inter_subset_left)

/-- Two framed embeddings of a surface which keep height and time are joined by the interpolation
to a framed surface, if at each point the interpolation is at an end, inside the fresh
coordinates, or between equal positions. -/
theorem exists_sweep {α a : ℝ × ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (ha : ContDiff ℝ ∞ a)
    (hS : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K))
    (h₀ : IsFramedMap (overPlane P₀) S T₀) (i₀ : InjOn (overPlane P₀) S.carrier)
    (h₁ : IsFramedMap (overPlane P₁) S T₁) (i₁ : InjOn (overPlane P₁) S.carrier)
    (hcase : ∀ p ∈ S.carrier, a (heightTime p) = 0 ∨ a (heightTime p) = 1 ∨
      α (heightTime p) = 1 ∨ P₁ =ᶠ[𝓝[S.carrier] p] P₀) :
    ∃ (T : FramedSurface) (g : SurfaceSpace → SurfaceSpace),
      T.carrier = overPlane (sweepPosition α a P₀ P₁) '' S.carrier ∧
        IsFramedMap (overPlane (sweepPosition α a P₀ P₁)) S T ∧ IsFramedMap g T S ∧
        InvOn g (overPlane (sweepPosition α a P₀ P₁)) S.carrier T.carrier ∧
        (∀ q ∈ T.carrier, heightTime (g q) = heightTime q) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (T.carrier ∩ heightTime ⁻¹' K) :=
  exists_sweep_of_injOn hα ha hS h₀ i₀ (contDiffOn_of_overPlane h₁.contDiffOn)
    (i₁.mono fun _ h ↦ h.1)
    (fun _ hp _ _ hw hw0 h ↦ eq_zero_of_fderivWithin_position h₁ hp hw hw0 h) hcase

end FramedSurface

end CobordismLow

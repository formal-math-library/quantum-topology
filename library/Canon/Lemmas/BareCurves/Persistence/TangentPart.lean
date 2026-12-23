/-
The linearised equation of a curve up to forms with values in its tangent lines.
-/
import Canon.Lemmas.BareCurves.Linear.NormalPlanes
import Canon.Lemmas.BareCurves.Linear.PointRange
import Canon.Lemmas.BareCurves.Linear.Rigid

/-!
# The linearised equation up to tangent forms

## Main results

* `BareCurves.exists_isSubbundle_tangent`: the tangent lines of a curve are a summand of the tangent
  spaces of the target, with the tangent vectors of the boundary.
* `BareCurves.exists_linearisedEquation_add_eq`: when the normal operator of the curve is onto, the
  linearised equation can be solved up to tangent forms with small support.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- **The tangent lines of a curve** are a bundle with projections that carry the tangent vectors of
the threefold to such vectors. -/
theorem exists_isSubbundle_tangent (hu : IsBorderedCurve J i u) : ∃ T : S → E →L[ℝ] E,
    IsSubbundle J i u T ∧ (∀ p e, T p e ∈ range (curveDeriv (E := E) u p)) ∧
      (∀ p v, T p (curveDeriv u p v) = curveDeriv u p v) ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v, ∃ w,
        T p (threefoldDeriv i m v) = threefoldDeriv i m w := by
  obtain ⟨N, hN⟩ := exists_isNormalProjection hu
  obtain ⟨n, s, a, b, ⟨hs, hsb, hb⟩, ha, -, hab, -, hr⟩ :=
    exists_isSummand_fields hu (hN.isSubbundle hu)
  have hJ (p e) := structureAt_structureAt hu.isAlmostComplexStructure (u p) e
  let l (p : S) : E →L[ℝ] E := ∑ k,
    (((Complex.reCLM.comp (.proj k)).comp (a p)).smulRight (s k p) +
      ((Complex.imCLM.comp (.proj k)).comp (a p)).smulRight (structureAt J (u p) (s k p)))
  have hl (p : S) (e : E) : l p e = ∑ k, ((a p e k).re • s k p +
      (a p e k).im • structureAt J (u p) (s k p)) := by
    simp [l]
  have hNl (p : S) (e : E) : N p (l p e) = N p e := by
    rw [hl, ← hb, (hab p e).1]
  have hal (p : S) (e : E) : a p (l p e) = a p e := by
    rw [← (hab p (l p e)).2.1, hNl, (hab p e).2.1]
  have hll (p : S) (e : E) : l p (l p e) = l p e := by
    rw [hl, hal, ← hl]
  have hlJ (p : S) (e : E) : l p (structureAt J (u p) e) = structureAt J (u p) (l p e) := by
    rw [hl, hl, (hab p e).2.2, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [hJ, add_comm]
  have hls (w : S → E) (hw : IsSmoothAlong u w) : IsSmoothAlong u fun p => l p (w p) := by
    have h1 := contMDiff_pi_space.1 (ha w hw)
    have h2 (k : Fin n) : IsSmoothAlong u fun p => (a p (w p) k).re • s k p +
        (a p (w p) k).im • structureAt J (u p) (s k p) :=
      contMDiff_field_add
        (isSmoothAlong_smul (Complex.reCLM.contDiff.contMDiff.comp (h1 k)) (hs k))
        (isSmoothAlong_smul (Complex.imCLM.contDiff.contMDiff.comp (h1 k))
          (isSmoothAlong_structureAt hu (hs k)))
    exact contMDiff_field_iff.2 fun p => ⟨hu.contMDiff p, (contMDiffAt_finsetSum fun k _ =>
      (contMDiff_field_iff.1 (h2 k) p).2).congr_of_eventuallyEq (.of_forall fun q =>
        (congrArg _ (hl q _)).trans (map_sum _ _ _))⟩
  have hT (p : S) (hp : p ∈ (𝓡∂ 2).boundary S) (m : M) (hm : i m = u p) (v) :
      ∃ w, threefoldDeriv i m v - l p (threefoldDeriv i m v) = threefoldDeriv i m w := by
    have h1 (k : Fin n) : ∃ v, s k p = threefoldDeriv i m v := by
      obtain ⟨m', hm', v', hv'⟩ := hsb k p hp
      obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
      exact ⟨v', hv'⟩
    choose v' hv' using h1
    refine ⟨v - ∑ k, (a p (threefoldDeriv i m v) k).re • v' k, ?_⟩
    simp only [hl, hv', (hr p hp m hm).1, zero_smul, add_zero, map_sub, map_sum, map_smul]
  refine ⟨fun p => .id ℝ E - l p, ⟨fun w hw => ?_, fun p e => ?_, fun p e => ?_,
    fun p hp m hm v w h => ?_⟩, fun p e => ?_, fun p v => ?_, hT⟩
  · have h1 := contMDiff_field_add hw (contMDiff_field_smul (-1) (hls w hw))
    simp only [neg_one_smul, ← sub_eq_add_neg] at h1
    exact h1
  · change (e - l p e) - l p (e - l p e) = e - l p e
    rw [map_sub, hll, sub_self, sub_zero]
  · change structureAt J (u p) e - l p (structureAt J (u p) e) = structureAt J (u p) (e - l p e)
    rw [hlJ, map_sub]
  · obtain ⟨v', hv'⟩ := hT p hp m hm v
    obtain ⟨w', hw'⟩ := hT p hp m hm w
    change threefoldDeriv i m v - l p (threefoldDeriv i m v) = structureAt J (u p)
      (threefoldDeriv i m w - l p (threefoldDeriv i m w)) at h
    change threefoldDeriv i m v - l p (threefoldDeriv i m v) = 0
    rw [hv', hw', ← hm] at h
    rw [hv', hu.isTotallyReal m v' w' h, map_zero]
  · refine (hN.eq_zero_iff p _).1 ?_
    change N p (e - l p e) = 0
    rw [map_sub, hNl, sub_self]
  · change curveDeriv u p v - l p (curveDeriv u p v) = curveDeriv u p v
    have h1 : a p (curveDeriv u p v) = 0 := by
      rw [← (hab p _).2.1, (hN.eq_zero_iff p _).2 ⟨v, rfl⟩, map_zero]
    rw [hl, h1]
    simp

end Tangent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

omit [FiniteDimensional ℝ E] [CompactSpace S] in
/-- The linearised equation along a field is an antilinear form. -/
theorem linearisedEquation_mem (hu : IsBorderedCurve J i u) {w : S → E} (hw : IsSmoothAlong u w) :
    linearisedEquation J u w ∈ bundleForms J u fun _ => .id ℝ E :=
  ⟨contMDiff_linearisedEquation hu.isAlmostComplexStructure hw hu.isHolomorphic, fun p _ =>
    ⟨rfl, linearisedEquation_turn hu.isAlmostComplexStructure (hu.isHolomorphic p) ..⟩⟩

/-- **The linearised equation** of a curve whose normal operator is onto.  It can be solved up to a
form with values in the tangent lines of the curve and with small support. -/
theorem exists_linearisedEquation_add_eq {I : S → E →L[ℝ] E} (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I)
    (hn : ∀ f ∈ normalForms J u I, ∃ w ∈ normalSections u i I, normalOperator J u I 0 w = f)
    {O : Set S} (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    {g : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hg : g ∈ bundleForms J u fun _ => .id ℝ E)
    (hg0 : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), g p = 0) :
    ∃ w ∈ bundleSections i u fun _ => .id ℝ E, ∃ h ∈ bundleForms J u fun _ => .id ℝ E,
      tsupport h ⊆ O ∧ (∀ p v, h p v ∈ range (curveDeriv (E := E) u p)) ∧
        ∀ p, linearisedEquation J u w p + h p = g p := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  obtain ⟨T, hT, hTr, hTd, hTb⟩ := exists_isSubbundle_tangent hu
  have h1 (p : S) (e : E) : e ∈ range (curveDeriv (E := E) u p) ↔ I p (I p e) = 0 := by
    rw [← (hI.2 p e).1]
    refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
    rw [← neg_eq_zero, ← (hI.2 p e).2.1, h, map_zero]
  have hf : (fun p => (-(I p).comp (I p)).comp (g p)) ∈ normalForms J u I := by
    refine ⟨contMDiff_field_apply hu.contMDiff hπ.isSmoothAlong (Bundle.contMDiff_proj _) hg.1,
      fun p v => ⟨?_, ?_⟩, hg0.mono fun p hp =>
        (congrArg _ hp).trans (ContinuousLinearMap.comp_zero _)⟩
    · simp [(hI.2 p _).2.1]
    · simp [(hg.2 p v).2, (hI.2 p _).2.2]
  obtain ⟨w, hw, hwf⟩ := hn _ hf
  obtain ⟨w', hw', hwp, hb⟩ := exists_tangent_lift hu hπ (hsec ▸ hw)
  have hd : IsSmoothAlong u (w' + (-1 : ℝ) • w) :=
    contMDiff_field_add hw' (contMDiff_field_smul _ hw.1)
  have hr : g - linearisedEquation J u w' ∈ bundleForms J u T := by
    have h2 := (formSpace hu fun _ => .id ℝ E).sub_mem hg (linearisedEquation_mem hu hw')
    refine ⟨h2.1, fun p v => ⟨?_, (h2.2 p v).2⟩⟩
    obtain ⟨x, hx⟩ : g p v - linearisedEquation J u w' p v ∈ range (curveDeriv (E := E) u p) := by
      have h3 := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic
        hu.injective hd (fun q => (h1 q _).2 ?_) p v
      · have h4 : I p (I p (linearisedEquation J u w p v)) = I p (I p (g p v)) := by
          simpa [normalOperator] using congrArg (fun f => f p v) hwf
        have h5 : w' = w + (w' + (-1 : ℝ) • w) := by module
        rw [h5, linearisedEquation_add hw.1 hd, h1, add_apply, map_sub, map_sub, map_add, map_add,
          h4, (h1 p _).1 h3, add_zero, sub_self]
      · have h3 : I q (I q (w' q)) = -w q := neg_eq_iff_eq_neg.1 (hwp q)
        simp [h3, hw.2.1 q]
    change T p (g p v - linearisedEquation J u w' p v) = g p v - linearisedEquation J u w' p v
    rw [← hx, hTd]
  have h0 : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ bundlePotentials J u T :=
    fun _ _ => (formSpace hu T).zero_mem
  obtain ⟨w'', hw'', h, hh, hhO, hwh⟩ := exists_bundleOperator_add_eq hu hT h0 hO hne hr
  have h2 (p : S) : bundleOperator J u T 0 w'' p = linearisedEquation J u w'' p := by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨x, hx⟩ := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic
      hu.injective hw''.1 (fun q => hw''.2.1 q ▸ hTr q _) p v
    change T p (linearisedEquation J u w'' p v) + 0 = linearisedEquation J u w'' p v
    rw [add_zero, ← hx, hTd]
  refine ⟨w' + w'', ⟨contMDiff_field_add hw' hw''.1, fun _ => rfl, fun p hp => ?_⟩, h,
    ⟨hh.1, fun p v => ⟨rfl, (hh.2 p v).2⟩⟩, hhO, fun p v => (hh.2 p v).1 ▸ hTr p _, fun p => ?_⟩
  · obtain ⟨m, hm, v, hv⟩ := hb p hp
    obtain ⟨m', hm', v', hv'⟩ := hw''.2.2 p hp
    obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm'.trans hm.symm)
    obtain ⟨v'', hv''⟩ := hTb p hp m' hm' v'
    exact ⟨m', hm', v + v'', by
      rw [Pi.add_apply, hv, hv', hv'', map_add]
      rfl⟩
  · rw [linearisedEquation_add hw' hw''.1, ← h2, add_assoc, hwh, Pi.sub_apply, add_sub_cancel]

end BareCurves

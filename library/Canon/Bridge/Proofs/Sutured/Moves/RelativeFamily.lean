/-
Splittings of a segment of relative fields without connections.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativeExistence
import Canon.Bridge.Proofs.Sutured.Moves.RelativePseudoGradient

/-!
# Splittings along a segment of relative fields

The cuts of one relative field with standard ends are moved into each other with compact support.
A cut keeps being a cut for the nearby fields of a segment, since outside a compact set all these
fields are the given one, so the cuts at the two ends of a segment without connections are moved
into each other as well.

## Main results

* `Sutured.Moves.IsRelField.isCompactlyMovable`: two cuts of one field.
* `Sutured.Moves.isCompactlyMovable_of_segment`: the two ends of a segment.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v w : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ} {h h' : P → ℝ}

/-- Two cuts with standard ends of one relative field are moved into each other with compact
support. -/
theorem IsRelField.isCompactlyMovable (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f)
    (hv : IsRelField ι v₀ f v) (hs : IsSplitting (f ∘ ι) (pullField ι v) h)
    (hend : HasStandardEnd ι g h) (hs' : IsSplitting (f ∘ ι) (pullField ι v) h')
    (hend' : HasStandardEnd ι g h') : IsCompactlyMovable {y | h y < 0} {y | h' y < 0} := by
  obtain ⟨hloc, hsig⟩ := locallyCompact_and_sigmaCompact (P := P) hB.isInteriorModel
  obtain ⟨Θ, φ, hF⟩ := hv.exists_isPairFlow hB
  refine (hv.hasEndLimits hB hf hF).isCompactlyMovable hs.pseudoGradient.contMDiff_field
    hF.isFlowOf hs.cut hs'.cut (fun p hp => ?_) ?_
    fun Y hY h0 => exists_flow_of_eventually_zero hB.isInteriorModel hY h0
  · have hc := hv.isPseudoGradient.eq_zero_iff.1 hp
    exact (hs.neg_iff p hc).trans (hs'.neg_iff p hc).symm
  · filter_upwards [hend, hend'] with y hy hy'
    exact ⟨hy.1.trans hy'.1.symm, hy.2.trans hy'.2.symm⟩

omit [T2Space P] [T2Space M] in
/-- A cut with standard end stays a cut for the nearby fields of a segment. -/
theorem eventually_isFlowCut_segment (hB : IsBoundaryPair ι v₀ g)
    (hv : IsRelField ι v₀ f v) (hw : IsRelField ι v₀ f w) {u : ℝ}
    (hh : IsFlowCut (pullField ι fun q => (1 - u) • v q + u • w q) h) :
    ∀ᶠ s in 𝓝 u, IsFlowCut (pullField ι fun q => (1 - s) • v q + s • w q) h := by
  have hι := hB.isInteriorModel
  obtain ⟨K, hK, hKe⟩ := mem_cocompact.1 (((hv.eventually_eq hι).and (hw.eventually_eq hι)))
  have hdv := continuous_differential_apply hv.isPseudoGradient.contMDiff_field hh.contMDiff
  have hdw := continuous_differential_apply hw.isPseudoGradient.contMDiff_field hh.contMDiff
  have hrate : ∀ (s : ℝ) (y : P),
      differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι (fun q => (1 - s) • v q + s • w q) y) =
        (1 - s) * differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι v y) +
          s * differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι w y) := fun s y => by
    rw [pullField_segment hι]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
  have hKc : IsCompact ({y | h y = 0} ∩ K) :=
    hK.inter_left (isClosed_eq hh.contMDiff.continuous continuous_const)
  have hpos : ∀ᶠ s in 𝓝 u, ∀ y ∈ {y | h y = 0} ∩ K,
      0 < (1 - s) * differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι v y) +
        s * differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι w y) :=
    hKc.eventually_forall_of_forall_eventually (P := fun s y =>
      0 < (1 - s) * differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι v y) +
        s * differential (𝓡 3) 𝓘(ℝ, ℝ) h y (pullField ι w y)) fun y hy => by
      refine ((((continuous_const.sub continuous_fst).mul (hdv.comp continuous_snd)).add
        (continuous_fst.mul (hdw.comp continuous_snd))).tendsto (u, y)).eventually
        (eventually_gt_nhds ?_)
      have := hh.pos y hy.1
      rw [hrate] at this
      exact this
  filter_upwards [hpos] with s hs
  refine ⟨hh.contMDiff, fun y hy => ?_⟩
  rw [hrate]
  by_cases hyK : y ∈ K
  · exact hs y ⟨hy, hyK⟩
  · have h1 := hh.pos y hy
    rw [hrate] at h1
    obtain ⟨e₁, e₂⟩ := hKe hyK
    rw [e₁, e₂] at h1 ⊢
    linarith

/-- The cuts with standard ends at the two ends of a segment of relative fields, none of which
connects into the critical points of index at most one, are moved into each other with compact
support. -/
theorem isCompactlyMovable_of_segment (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f)
    (hv : IsRelField ι v₀ f v) (hw : IsRelField ι v₀ f w)
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ → P → P,
      IsFlowOf φ (pullField ι fun q => (1 - u) • v q + u • w q) →
      HasNoConnection (pullField ι fun q => (1 - u) • v q + u • w q) φ
        {p | IsLowCritical (f ∘ ι) p})
    (hs : IsSplitting (f ∘ ι) (pullField ι v) h) (hend : HasStandardEnd ι g h)
    (hs' : IsSplitting (f ∘ ι) (pullField ι w) h') (hend' : HasStandardEnd ι g h') :
    IsCompactlyMovable {y | h y < 0} {y | h' y < 0} := by
  have hι := hB.isInteriorModel
  set V : ℝ → M → EuclideanSpace ℝ (Fin 3) := fun u q => (1 - u) • v q + u • w q
  have hV : ∀ u ∈ Icc (0 : ℝ) 1, IsRelField ι v₀ f (V u) := fun u hu =>
    hv.convexComb hι hw hu.1 hu.2
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : P → ℝ, HasStandardEnd ι g k ∧
      ∀ᶠ s in 𝓝[Icc 0 1] u, IsSplitting (f ∘ ι) (pullField ι (V s)) k := by
    intro u hu
    obtain ⟨Θ, φ, hF⟩ := (hV u hu).exists_isPairFlow hB
    obtain ⟨k, hk, hkz, -, -, hke⟩ := (hV u hu).exists_cut hB hf hF (hno u hu φ hF.isFlowOf)
    refine ⟨k, hke, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_isFlowCut_segment hB hv hw hk),
      self_mem_nhdsWithin] with s hcut hsI
    exact ⟨(hV s hsI).isPseudoGradient, hcut,
      fun p hp => hkz p ((hV u hu).isPseudoGradient.eq_zero p hp)⟩
  set Q : ℝ → Prop := fun u => ∀ k, IsSplitting (f ∘ ι) (pullField ι (V u)) k →
    HasStandardEnd ι g k → IsCompactlyMovable {y | h y < 0} {y | k y < 0}
  choose! k hke hk using hnear
  have hQ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] u, (Q u → Q s) ∧ (Q s → Q u) := by
    intro u hu
    have hku := (hk u hu).self_of_nhdsWithin hu
    filter_upwards [hk u hu, self_mem_nhdsWithin] with s hs hsI
    exact ⟨fun hQu l hl hle => (hQu _ hku (hke u hu)).trans
        ((hV s hsI).isCompactlyMovable hB hf hs (hke u hu) hl hle),
      fun hQs l hl hle => (hQs _ hs (hke u hu)).trans
        ((hV u hu).isCompactlyMovable hB hf hku (hke u hu) hl hle)⟩
  have hV0 : V 0 = v := funext fun q => by simp [V]
  have hV1 : V 1 = w := funext fun q => by simp [V]
  have h0 : Q 0 := fun l hl hle => hv.isCompactlyMovable hB hf hs hend (hV0 ▸ hl) hle
  exact (isPreconnected_Icc.induction₂' (fun u s => Q u → Q s)
    (fun u hu => hQ u hu) (fun u s t _ _ _ a b => b ∘ a) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)) h0 h' (hV1.symm ▸ hs') hend'

end Sutured.Moves
